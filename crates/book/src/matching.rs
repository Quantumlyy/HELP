use std::collections::VecDeque;

use help_kernel::{Maker, allocate, append_depth, consume, crosses};
use rayon::prelude::*;

use crate::{Fill, Ladder, Level, Order, Side};

pub(super) struct Page {
    pub(super) makers: VecDeque<Maker>,
    depth: u64,
}

impl Page {
    pub(super) fn new(order: Order) -> Self {
        Self {
            makers: VecDeque::from([Maker {
                id: order.id,
                quantity: order.quantity,
            }]),
            depth: order.quantity,
        }
    }

    pub(super) fn try_append(&mut self, order: Order) -> bool {
        let Some(depth) = append_depth(self.makers.len(), self.depth, order.quantity) else {
            return false;
        };
        self.makers.push_back(Maker {
            id: order.id,
            quantity: order.quantity,
        });
        self.depth = depth;
        true
    }

    pub(super) fn remove(&mut self, id: u64) -> Option<Maker> {
        let index = self.makers.iter().position(|o| o.id == id)?;
        let removed = self.makers.remove(index)?;
        self.depth -= removed.quantity;
        Some(removed)
    }
}

struct Job<'a> {
    page: &'a mut Page,
    price: u64,
    budget: u64,
    depth_after: u64,
}

struct Trades {
    fills: Vec<Fill>,
    closed: usize,
}

impl Job<'_> {
    fn execute(self, taker: u64) -> Trades {
        let makers = &mut self.page.makers;
        let cut = consume(self.budget, makers.make_contiguous());
        let fill = |maker, quantity| Fill {
            maker,
            taker,
            price: self.price,
            quantity,
        };
        let mut fills = Vec::with_capacity(cut.closed + usize::from(cut.last_fill > 0));
        fills.extend(makers.drain(..cut.closed).map(|m| fill(m.id, m.quantity)));
        if cut.last_fill > 0 {
            let maker = &mut makers[0];
            maker.quantity -= cut.last_fill;
            fills.push(fill(maker.id, cut.last_fill));
        }
        self.page.depth = self.depth_after;
        debug_assert_eq!(
            makers.iter().map(|m| m.quantity).sum::<u64>(),
            self.page.depth
        );
        Trades {
            fills,
            closed: cut.closed,
        }
    }
}

fn plan<'a>(
    levels: impl Iterator<Item = (&'a u64, &'a mut Level)>,
    taker: &mut Order,
) -> Vec<Job<'a>> {
    let mut jobs = Vec::new();
    for (&price, level) in levels {
        if !crosses(taker.side == Side::Buy, taker.price, price) {
            break;
        }
        for page in level {
            let split = allocate(taker.quantity, page.depth);
            taker.quantity = split.remaining;
            jobs.push(Job {
                page,
                price,
                budget: split.filled,
                depth_after: split.resting,
            });
            if taker.quantity == 0 {
                return jobs;
            }
        }
    }
    jobs
}

fn prune(ladder: &mut Ladder, incoming: Side) {
    loop {
        let Some(mut best) = (match incoming {
            Side::Buy => ladder.first_entry(),
            Side::Sell => ladder.last_entry(),
        }) else {
            return;
        };
        let pages = best.get_mut();
        while pages.front().is_some_and(|page| page.makers.is_empty()) {
            pages.pop_front();
        }
        if !pages.is_empty() {
            return;
        }
        best.remove();
    }
}

pub(super) fn sweep(
    ladder: &mut Ladder,
    taker: &mut Order,
    live: &mut crate::live::LiveOrders,
) -> Vec<Fill> {
    let jobs = match taker.side {
        Side::Buy => plan(ladder.iter_mut(), taker),
        Side::Sell => plan(ladder.iter_mut().rev(), taker),
    };
    if jobs.is_empty() {
        return Vec::new();
    }
    let execute = |job: Job<'_>| job.execute(taker.id);
    let groups: Vec<Trades> = if jobs.len() == 1 {
        jobs.into_iter().map(execute).collect()
    } else {
        jobs.into_par_iter().map(execute).collect()
    };
    prune(ladder, taker.side);
    let closed = groups.iter().map(|g| g.closed).sum();
    let mut fills = Vec::with_capacity(groups.iter().map(|g| g.fills.len()).sum());
    for group in groups {
        fills.extend(group.fills);
    }
    live.close(&fills[..closed]);
    fills
}
