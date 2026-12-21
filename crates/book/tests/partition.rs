//! Cancelling temporary makers changes page boundaries without changing live liquidity.

use help_book::{Book, Command, Order, Reject, Side};
use proptest::prelude::*;
use proptest::test_runner::RngSeed;

fn sell(id: u64, quantity: u64) -> Command {
    Command::Limit(Order {
        id,
        price: 99,
        side: Side::Sell,
        quantity,
    })
}

fn populate(padding: u64, quantities: &[u64]) -> Result<Book, Reject> {
    let mut book = Book::default();
    for id in 0..padding {
        book.apply(sell(id, 1))?;
    }
    for (id, &size) in (100..).zip(quantities) {
        book.apply(sell(id, size))?;
    }
    for id in (0..padding).rev() {
        book.apply(Command::Cancel(id))?;
    }
    Ok(book)
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 512,
        rng_seed: RngSeed::Fixed(0x4845_4c50),
        ..ProptestConfig::default()
    })]

    #[test]
    fn cancelled_padding_cannot_change_a_sweep(
        padding in 1_u64..64,
        sizes in prop::collection::vec(1_u64..20, 65..=260),
        budget in 1_u64..=2800,
        cancel in 100_u64..360,
    ) {
        let mut a = populate(0, &sizes)?;
        let mut b = populate(padding, &sizes)?;
        let bid = |id, quantity| Command::Limit(Order { id, side: Side::Buy, price: 100, quantity });
        for command in [
            Command::Cancel(cancel),
            bid(500, budget),
            Command::Cancel(500),
            sell(600, u64::MAX),
            bid(501, u64::MAX),
            Command::Cancel(600),
        ] {
            prop_assert_eq!(a.apply(command), b.apply(command));
            for side in [Side::Buy, Side::Sell] {
                prop_assert_eq!(a.orders(side), b.orders(side));
            }
        }
    }
}
