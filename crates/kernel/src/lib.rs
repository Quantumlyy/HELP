//! Price eligibility and quantity allocation, extracted into Lean with Aeneas.

/// The quantities after matching one buyer or seller against available liquidity.
pub struct Allocation {
    /// Lots exchanged.
    pub filled: u64,
    /// Incoming lots still unfilled.
    pub remaining: u64,
    /// Available lots left resting.
    pub resting: u64,
}

/// A buy takes offers at or below its limit. A sell takes bids at or above it.
#[must_use]
pub fn crosses(buy: bool, limit: u64, maker: u64) -> bool {
    if buy { maker <= limit } else { limit <= maker }
}

/// Allocate lots to one maker or a contiguous group of makers.
#[must_use]
pub fn allocate(incoming: u64, available: u64) -> Allocation {
    if incoming <= available {
        Allocation {
            filled: incoming,
            remaining: 0,
            resting: available - incoming,
        }
    } else {
        Allocation {
            filled: available,
            remaining: incoming - available,
            resting: 0,
        }
    }
}

/// The part of a resting order specific to the maker. The level supplies price and side.
pub struct Maker {
    /// Live order ID.
    pub id: u64,
    /// Lots remaining.
    pub quantity: u64,
}

/// A FIFO prefix of fully filled orders and a possible partial fill of the next one.
pub struct Consumption {
    /// Number of makers to remove from the front.
    pub closed: usize,
    /// Lots to take from the next maker. Zero when no partial fill is needed.
    pub last_fill: u64,
}

/// Compute the exact cut in a page without changing the order queue.
#[must_use]
pub fn consume(mut budget: u64, makers: &[Maker]) -> Consumption {
    let mut closed = 0;
    while closed < makers.len() {
        let split = allocate(budget, makers[closed].quantity);
        if split.resting != 0 {
            return Consumption {
                closed,
                last_fill: split.filled,
            };
        }
        closed += 1;
        budget = split.remaining;
    }
    Consumption {
        closed,
        last_fill: 0,
    }
}

/// Return the exact new page total or request a fresh page for this maker.
#[must_use]
pub fn append_depth(count: usize, depth: u64, quantity: u64) -> Option<u64> {
    if count >= 64 {
        None
    } else {
        depth.checked_add(quantity)
    }
}
