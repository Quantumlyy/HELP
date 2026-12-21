//! Time one sweep per fresh book. Check every execution outside the timer.

use std::{
    error::Error,
    time::{Duration, Instant},
};

use help_book::{Book, Command, Fill, Order, Reject, Report, Side};
use rayon::ThreadPoolBuilder;

const MAKERS: u64 = 65_536;
const PRICE: u64 = 99;
const SIZE: u64 = 3;

fn sample(lots: u64) -> Result<Duration, Reject> {
    let mut book = Book::default();
    let maker = |id| Order {
        id,
        side: Side::Sell,
        price: PRICE,
        quantity: SIZE,
    };
    for id in 0..MAKERS {
        book.apply(Command::Limit(maker(id)))?;
    }
    let take = Command::Limit(Order {
        id: MAKERS,
        side: Side::Buy,
        price: PRICE + 1,
        quantity: lots,
    });
    let start = Instant::now();
    let result = book.apply(take)?;
    let elapsed = start.elapsed();

    let Report::Placed { fills, resting } = result else {
        unreachable!("limit order returned a cancellation")
    };
    assert_eq!(resting, 0);
    assert_eq!(fills.len() as u64, lots.div_ceil(SIZE));
    for (id, fill) in (0..MAKERS).zip(fills) {
        assert_eq!(
            fill,
            Fill {
                maker: id,
                taker: MAKERS,
                price: PRICE,
                quantity: SIZE.min(lots - id * SIZE),
            }
        );
    }
    assert_eq!(book.best(Side::Buy), None);
    let next = lots / SIZE;
    let head = (next < MAKERS).then(|| Order {
        quantity: SIZE - lots % SIZE,
        ..maker(next)
    });
    assert_eq!(book.best(Side::Sell), head);
    Ok(elapsed)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut pools = [1, 2, 4]
        .map(|n| ThreadPoolBuilder::new().num_threads(n).build())
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    println!("round,workers,makers,lots,nanoseconds");
    for round in 1..=24 {
        for lots in [SIZE, MAKERS / 2 * SIZE + 1, MAKERS * SIZE] {
            for pool in &pools {
                let time = pool.install(|| sample(lots))?;
                if round > 3 {
                    let workers = pool.current_num_threads();
                    println!(
                        "{},{workers},{MAKERS},{lots},{}",
                        round - 3,
                        time.as_nanos()
                    );
                }
            }
        }
        pools.rotate_left(1);
    }
    Ok(())
}
