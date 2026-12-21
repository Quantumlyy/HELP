//! A single-instrument limit order book with deterministic price-time priority.
//!
//! Calls to [`Book::apply`] define arrival order. Within a sweep, separate
//! groups of resting orders can match in parallel on the current Rayon pool.
//!
//! ```
//! use help_book::{Book, Command, Fill, Order, Report, Side};
//! let mut book = Book::default();
//! let ask = Order { id: 1, side: Side::Sell, price: 99, quantity: 5 };
//! let bid = Order { id: 2, side: Side::Buy, price: 101, quantity: 3 };
//! book.apply(Command::Limit(ask))?;
//! assert_eq!(book.apply(Command::Limit(bid))?, Report::Placed {
//!     fills: vec![Fill { maker: 1, taker: 2, price: 99, quantity: 3 }],
//!     resting: 0,
//! });
//! assert_eq!(book.best(Side::Sell), Some(Order { quantity: 2, ..ask }));
//! # Ok::<(), help_book::Reject>(())
//! ```

mod live;
mod matching;
mod types;

use std::collections::{BTreeMap, VecDeque};

use help_kernel::Maker;
use matching::Page;
pub use types::{Command, Fill, Order, Reject, Report, Side};

type Level = VecDeque<Page>;
type Ladder = BTreeMap<u64, Level>;

/// Live orders for one instrument. Prices are ticks and quantities are lots.
#[derive(Default)]
pub struct Book {
    bids: Ladder,
    asks: Ladder,
    live: live::LiveOrders,
}

impl Order {
    fn resting(side: Side, price: u64, maker: &Maker) -> Self {
        Self {
            id: maker.id,
            quantity: maker.quantity,
            side,
            price,
        }
    }
}

impl Book {
    /// Apply one command to completion. A limit remainder rests until filled or cancelled.
    ///
    /// # Errors
    ///
    /// Rejects invalid price, invalid size, then duplicate live ID, in that order.
    /// Cancelling a missing ID fails. Every rejection leaves the book unchanged.
    pub fn apply(&mut self, command: Command) -> Result<Report, Reject> {
        match command {
            Command::Limit(order) => self.place(order),
            Command::Cancel(id) => self.cancel(id),
        }
    }

    /// The oldest order at the best price on this side.
    #[must_use]
    pub fn best(&self, side: Side) -> Option<Order> {
        let (&price, level) = match side {
            Side::Buy => self.bids.last_key_value(),
            Side::Sell => self.asks.first_key_value(),
        }?;
        Some(Order::resting(side, price, level.front()?.makers.front()?))
    }

    /// A snapshot in matching order, with the remaining size of each maker.
    #[must_use]
    pub fn orders(&self, side: Side) -> Vec<Order> {
        fn snapshot<'a>(
            side: Side,
            levels: impl Iterator<Item = (&'a u64, &'a Level)>,
        ) -> Vec<Order> {
            let mut orders = Vec::new();
            for (&price, level) in levels {
                for page in level {
                    orders.extend(
                        page.makers
                            .iter()
                            .map(|maker| Order::resting(side, price, maker)),
                    );
                }
            }
            orders
        }
        match side {
            Side::Buy => snapshot(side, self.bids.iter().rev()),
            Side::Sell => snapshot(side, self.asks.iter()),
        }
    }

    fn ladder(&mut self, side: Side) -> &mut Ladder {
        match side {
            Side::Buy => &mut self.bids,
            Side::Sell => &mut self.asks,
        }
    }

    fn place(&mut self, mut order: Order) -> Result<Report, Reject> {
        if order.price == 0 {
            return Err(Reject::ZeroPrice);
        }
        if order.quantity == 0 {
            return Err(Reject::ZeroQuantity);
        }
        if self.live.get(order.id).is_some() {
            return Err(Reject::DuplicateId);
        }

        let opposite = match order.side {
            Side::Buy => &mut self.asks,
            Side::Sell => &mut self.bids,
        };
        let fills = matching::sweep(opposite, &mut order, &mut self.live);
        if order.quantity > 0 {
            let level = self.ladder(order.side).entry(order.price).or_default();
            if !level.back_mut().is_some_and(|page| page.try_append(order)) {
                level.push_back(Page::new(order));
            }
            self.live.insert(order.id, (order.side, order.price));
        }
        Ok(Report::Placed {
            fills,
            resting: order.quantity,
        })
    }

    fn cancel(&mut self, id: u64) -> Result<Report, Reject> {
        let (side, price) = self.live.get(id).ok_or(Reject::UnknownId)?;
        let ladder = self.ladder(side);
        let level = ladder.get_mut(&price).ok_or(Reject::UnknownId)?;
        let (index, maker) = level
            .iter_mut()
            .enumerate()
            .find_map(|(i, page)| page.remove(id).map(|maker| (i, maker)))
            .ok_or(Reject::UnknownId)?;
        if level[index].makers.is_empty() {
            level.remove(index);
        }
        if level.is_empty() {
            ladder.remove(&price);
        }
        self.live.remove(id);
        Ok(Report::Cancelled(Order::resting(side, price, &maker)))
    }
}
