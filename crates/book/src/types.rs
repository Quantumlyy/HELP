use std::fmt;

/// Which side of the book an order joins.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    /// Bids prefer lower execution prices.
    Buy,
    /// Offers prefer higher execution prices.
    Sell,
}

/// A limit order or its remaining resting quantity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Order {
    /// Unique among live orders in this book. Zero is valid.
    pub id: u64,
    /// Buy or sell.
    pub side: Side,
    /// Positive limit price in ticks.
    pub price: u64,
    /// Positive size in lots.
    pub quantity: u64,
}

/// One instruction in arrival order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Command {
    /// Trade up to the limit and rest any remainder.
    Limit(Order),
    /// Remove all remaining lots for this live ID.
    Cancel(u64),
}

/// A single trade, always at the resting order's price.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fill {
    /// Resting order ID.
    pub maker: u64,
    /// Incoming order ID.
    pub taker: u64,
    /// Execution price in ticks.
    pub price: u64,
    /// Lots exchanged.
    pub quantity: u64,
}

/// The complete effect of an accepted command.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Report {
    /// An accepted limit order.
    Placed {
        /// Trades in price-time order, independent of worker completion order.
        fills: Vec<Fill>,
        /// Lots added to the book, zero if fully filled.
        resting: u64,
    },
    /// Order removed with its remaining quantity.
    Cancelled(Order),
}

/// Invalid command. No trade or state change has occurred.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reject {
    /// Prices must be positive.
    ZeroPrice,
    /// Quantities must be positive.
    ZeroQuantity,
    /// The same ID is already resting on either side.
    DuplicateId,
    /// No resting order has this ID.
    UnknownId,
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ZeroPrice => "price must be positive",
            Self::ZeroQuantity => "quantity must be positive",
            Self::DuplicateId => "order ID is already live",
            Self::UnknownId => "order ID is not live",
        })
    }
}

impl std::error::Error for Reject {}
