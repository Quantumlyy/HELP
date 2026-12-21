//! Regression test for exact ID release under extreme single-shard skew.

use std::error::Error;

use help_book::Command::{Cancel, Limit};
use help_book::{Book, Fill, Order, Reject, Report, Side};
use rayon::ThreadPoolBuilder;

const CLOSED: u64 = 1_150;

fn id(index: u64) -> u64 {
    const INVERSE_SHARD_MULTIPLIER: u64 = 0xf1de_83e1_9937_733d;
    index.wrapping_mul(INVERSE_SHARD_MULTIPLIER)
}

fn price_for(side: Side, index: u64) -> u64 {
    let step = if index == CLOSED + 2 { 5 } else { index / 256 };
    match side {
        Side::Sell => 100 + step,
        Side::Buy => 200 - step,
    }
}

fn placed(resting: u64) -> Report {
    Report::Placed {
        fills: Vec::new(),
        resting,
    }
}

fn check_direction(maker: Side) -> Result<(), Reject> {
    let (taker, resting_price) = match maker {
        Side::Sell => (Side::Buy, 99),
        Side::Buy => (Side::Sell, 201),
    };
    let mut book = Book::default();
    let order = |i, side, price, quantity| Order {
        id: id(i),
        side,
        price,
        quantity,
    };
    let maker_order = |i, quantity| order(i, maker, price_for(maker, i), quantity);

    for i in 0..=CLOSED + 2 {
        assert_eq!(book.apply(Limit(maker_order(i, 2)))?, placed(2));
    }

    let taker_id = id(CLOSED + 3);
    let fills = (0..=CLOSED)
        .map(|i| Fill {
            maker: id(i),
            taker: taker_id,
            price: price_for(maker, i),
            quantity: if i == CLOSED { 1 } else { 2 },
        })
        .collect();
    let sweep = order(CLOSED + 3, taker, price_for(maker, CLOSED), 2 * CLOSED + 1);
    assert_eq!(
        book.apply(Limit(sweep))?,
        Report::Placed { fills, resting: 0 }
    );

    let live = [
        maker_order(CLOSED, 1),
        maker_order(CLOSED + 1, 2),
        maker_order(CLOSED + 2, 2),
    ];
    assert_eq!(book.best(maker), Some(live[0]));
    assert_eq!(book.best(taker), None);
    assert_eq!(book.orders(maker), live);
    assert_eq!(book.orders(taker), []);

    let reused: Vec<_> = (0..CLOSED)
        .chain([CLOSED + 3])
        .map(|i| order(i, taker, resting_price, 1))
        .collect();
    for &item in &reused {
        assert_eq!(book.apply(Cancel(item.id)), Err(Reject::UnknownId));
    }
    for i in CLOSED..=CLOSED + 2 {
        let duplicate = order(i, taker, resting_price, 1);
        assert_eq!(book.apply(Limit(duplicate)), Err(Reject::DuplicateId));
    }
    for &item in &reused {
        assert_eq!(book.apply(Limit(item))?, placed(1));
    }
    assert_eq!(book.best(taker), Some(reused[0]));
    assert_eq!(book.orders(taker), reused);
    assert_eq!(book.orders(maker), live);

    for (k, order) in live.into_iter().enumerate() {
        assert_eq!(book.apply(Cancel(order.id))?, Report::Cancelled(order));
        assert_eq!(book.best(maker), live.get(k + 1).copied());
    }
    assert_eq!(book.orders(maker), []);
    assert_eq!(book.apply(Cancel(live[0].id)), Err(Reject::UnknownId));

    let reused_partial = maker_order(CLOSED, 1);
    assert_eq!(book.apply(Limit(reused_partial))?, placed(1));
    assert_eq!(
        book.apply(Cancel(reused_partial.id))?,
        Report::Cancelled(reused_partial)
    );
    assert_eq!(book.best(maker), None);
    let head = reused[0];
    assert_eq!(book.apply(Cancel(head.id))?, Report::Cancelled(head));
    assert_eq!(book.orders(taker), &reused[1..]);
    Ok(())
}

#[test]
fn skewed_multi_price_sweep_releases_only_closed_ids() -> Result<(), Box<dyn Error + Send + Sync>> {
    for workers in [1, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build()?;
        pool.install(|| -> Result<(), Reject> {
            check_direction(Side::Sell)?;
            check_direction(Side::Buy)
        })?;
    }
    Ok(())
}
