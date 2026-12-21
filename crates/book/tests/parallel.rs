//! Exercise the same instrument and command stream under distinct worker counts.

use std::error::Error;

use help_book::{Book, Command, Fill, Order, Reject, Report, Side};
use rayon::ThreadPoolBuilder;

fn limit(id: u64, side: Side, price: u64, quantity: u64) -> Command {
    Command::Limit(Order {
        id,
        side,
        price,
        quantity,
    })
}

#[test]
fn one_price_sweep_after_cancelling_a_middle_page() -> Result<(), Box<dyn Error + Send + Sync>> {
    const COUNT: u64 = 65_536;
    let expected: Vec<_> = (0..COUNT - 1)
        .filter(|id| !(64..128).contains(id))
        .map(|maker| Fill {
            maker,
            taker: COUNT,
            price: 99,
            quantity: if maker == COUNT - 2 { 2 } else { 3 },
        })
        .collect();
    for workers in [1, 2, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build()?;
        pool.install(|| -> Result<(), Box<dyn Error + Send + Sync>> {
            let mut book = Book::default();
            for id in 0..COUNT {
                book.apply(limit(id, Side::Sell, 99, 3))?;
            }
            for id in 64..128 {
                book.apply(Command::Cancel(id))?;
            }
            let result = book.apply(limit(COUNT, Side::Buy, 100, 3 * (COUNT - 65) - 1))?;
            let Report::Placed { fills, resting } = result else {
                return Err("a limit order returned a cancellation".into());
            };
            assert_eq!(fills.len(), expected.len());
            for (index, (got, want)) in fills.iter().zip(&expected).enumerate() {
                assert_eq!(got, want, "workers={workers} index={index}");
            }
            assert_eq!(resting, 0);
            let first = Order {
                id: COUNT - 2,
                side: Side::Sell,
                quantity: 1,
                price: 99,
            };
            let last = Order {
                id: COUNT - 1,
                quantity: 3,
                ..first
            };
            assert_eq!(book.orders(Side::Sell), [first, last]);
            assert_eq!(book.best(Side::Sell), Some(first));
            assert_eq!(book.best(Side::Buy), None);
            for id in 0..COUNT - 2 {
                assert_eq!(book.apply(Command::Cancel(id)), Err(Reject::UnknownId));
            }
            assert_eq!(
                book.apply(Command::Cancel(first.id))?,
                Report::Cancelled(first)
            );
            assert_eq!(
                book.apply(Command::Cancel(last.id))?,
                Report::Cancelled(last)
            );
            assert_eq!(book.best(Side::Sell), None);
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn alternating_sweeps_and_cancels_match_across_worker_counts() -> Result<(), Box<dyn Error>> {
    let replay = || -> Result<_, Reject> {
        let mut book = Book::default();
        let mut reports = Vec::new();
        for round in 0..32_u64 {
            let (side, opposite) = if round % 2 == 0 {
                (Side::Buy, Side::Sell)
            } else {
                (Side::Sell, Side::Buy)
            };
            let offset = round * 1024;
            for k in 0..900 {
                book.apply(limit(offset + k, side, 80 + k % 5, 1 + k % 7))?;
            }
            for k in (3..900).step_by(13) {
                book.apply(Command::Cancel(offset + k))?;
            }
            let quantity = if round % 4 < 2 { 2000 } else { 1000 };
            let eligible: u64 = book
                .orders(side)
                .iter()
                .filter(|o| match side {
                    Side::Buy => o.price >= 82,
                    Side::Sell => o.price <= 82,
                })
                .map(|o| o.quantity)
                .sum();
            let first = book.apply(limit(offset + 900, opposite, 82, quantity))?;
            let middle = book.orders(side);
            if quantity > eligible {
                let remainder = Order {
                    id: offset + 900,
                    side: opposite,
                    price: 82,
                    quantity: quantity - eligible,
                };
                assert_eq!(
                    book.apply(Command::Cancel(remainder.id))?,
                    Report::Cancelled(remainder)
                );
            }
            let price = if side == Side::Buy { 1 } else { u64::MAX };
            let second = book.apply(limit(offset + 901, opposite, price, u64::MAX))?;
            reports.push((first, middle, second));
            book.apply(Command::Cancel(offset + 901))?;
            assert_eq!(book.orders(Side::Buy), []);
            assert_eq!(book.orders(Side::Sell), []);
        }
        Ok(reports)
    };
    let single = ThreadPoolBuilder::new()
        .num_threads(1)
        .build()?
        .install(replay)?;
    for size in [2, 3, 6] {
        let pool = ThreadPoolBuilder::new().num_threads(size).build()?;
        let results = pool.install(replay)?;
        assert_eq!(single, results, "workers={size}");
    }
    Ok(())
}

#[test]
fn only_fully_filled_ids_can_be_reused_after_a_large_sweep() -> Result<(), Reject> {
    for count in [1023, 1024, 1025, 4096_u64] {
        let id = |i: u64| i << 32;
        let mut book = Book::default();
        for i in 0..count + 2 {
            book.apply(limit(id(i), Side::Buy, 100 - i / 1024, 2))?;
        }
        let taker = u64::MAX;
        let result = book.apply(limit(taker, Side::Sell, 90, 2 * count + 1))?;
        let Report::Placed { fills, resting } = result else {
            unreachable!("limit order returned a cancellation")
        };
        assert_eq!(resting, 0);
        assert_eq!(fills.len() as u64, count + 1);
        for (i, fill) in (0..=count).zip(fills) {
            assert_eq!(fill.maker, id(i));
            assert_eq!(fill.quantity, if i == count { 1 } else { 2 });
        }
        for i in 0..count {
            book.apply(limit(id(i), Side::Sell, 110, 1))?;
        }
        for i in [count, count + 1] {
            assert_eq!(
                book.apply(limit(id(i), Side::Sell, 110, 1)),
                Err(Reject::DuplicateId)
            );
            assert_eq!(
                book.apply(Command::Cancel(id(i)))?,
                Report::Cancelled(Order {
                    id: id(i),
                    price: 100 - i / 1024,
                    side: Side::Buy,
                    quantity: if i == count { 1 } else { 2 },
                })
            );
        }
        assert_eq!(book.best(Side::Buy), None);
        assert_eq!(book.orders(Side::Sell).len() as u64, count);
    }
    Ok(())
}
