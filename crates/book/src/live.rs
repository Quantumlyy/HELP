use std::collections::HashMap;

use rayon::prelude::*;

use crate::{Fill, Side};

const SHARDS: usize = 16;
const MIN_BATCH: usize = 64;

#[derive(Default)]
pub(super) struct LiveOrders {
    shards: [HashMap<u64, (Side, u64)>; SHARDS],
}

fn shard(id: u64) -> usize {
    const GOLDEN_RATIO: u64 = 0x9e37_79b9_7f4a_7c15;
    let mixed = id.wrapping_mul(GOLDEN_RATIO);
    usize::from(mixed.to_be_bytes()[0]) % SHARDS
}

impl LiveOrders {
    pub(super) fn get(&self, id: u64) -> Option<(Side, u64)> {
        self.shards[shard(id)].get(&id).copied()
    }

    pub(super) fn insert(&mut self, id: u64, position: (Side, u64)) {
        self.shards[shard(id)].insert(id, position);
    }

    pub(super) fn remove(&mut self, id: u64) {
        self.shards[shard(id)].remove(&id);
    }

    pub(super) fn close(&mut self, trades: &[Fill]) {
        if trades.len() <= SHARDS * MIN_BATCH {
            for trade in trades {
                self.remove(trade.maker);
            }
            return;
        }

        let mut batches: [Vec<u64>; SHARDS] =
            std::array::from_fn(|_| Vec::with_capacity(trades.len() / SHARDS));
        for trade in trades {
            batches[shard(trade.maker)].push(trade.maker);
        }
        self.shards
            .par_iter_mut()
            .zip_eq(batches)
            .for_each(|(index, ids)| {
                for id in ids {
                    index.remove(&id);
                }
            });
    }
}
