//! Differential tests. The reference book scans one arrival-ordered list.

use std::collections::BTreeSet;

use help_book::{Book, Command, Fill, Order, Reject, Report, Side};

fn limit(id: u64, side: Side, price: u64, quantity: u64) -> Command {
    Command::Limit(Order {
        id,
        side,
        price,
        quantity,
    })
}

const fn other_side(side: Side) -> Side {
    match side {
        Side::Buy => Side::Sell,
        Side::Sell => Side::Buy,
    }
}

const fn prices_cross(taker_side: Side, taker_price: u64, maker_price: u64) -> bool {
    match taker_side {
        Side::Buy => maker_price <= taker_price,
        Side::Sell => maker_price >= taker_price,
    }
}

const fn maker_better_than(taker_side: Side, candidate: u64, current_best: u64) -> bool {
    match taker_side {
        Side::Buy => candidate < current_best,
        Side::Sell => candidate > current_best,
    }
}

/// Independent sequential reference model.
///
/// Stores all live orders in strict arrival order (oldest first). Matching
/// scans linearly so priority and FIFO behavior follow directly from the spec
/// without sharing any data structures with production code.
#[derive(Default)]
struct RefBook {
    live: Vec<Order>,
}

impl RefBook {
    fn apply(&mut self, command: Command) -> Result<Report, Reject> {
        match command {
            Command::Limit(order) => self.apply_limit(order),
            Command::Cancel(id) => self.apply_cancel(id),
        }
    }

    fn apply_limit(&mut self, order: Order) -> Result<Report, Reject> {
        if order.price == 0 {
            return Err(Reject::ZeroPrice);
        }
        if order.quantity == 0 {
            return Err(Reject::ZeroQuantity);
        }
        if self.live.iter().any(|existing| existing.id == order.id) {
            return Err(Reject::DuplicateId);
        }

        let mut remaining = order.quantity;
        let mut fills = Vec::new();

        while remaining > 0 {
            let Some(best_idx) = self.find_best_crossing(order) else {
                break;
            };
            let maker = &mut self.live[best_idx];

            let matched = remaining.min(maker.quantity);
            fills.push(Fill {
                maker: maker.id,
                taker: order.id,
                price: maker.price,
                quantity: matched,
            });
            remaining -= matched;
            maker.quantity -= matched;

            if maker.quantity == 0 {
                self.live.remove(best_idx);
            }
        }

        if remaining > 0 {
            self.live.push(Order {
                quantity: remaining,
                ..order
            });
        }

        Ok(Report::Placed {
            fills,
            resting: remaining,
        })
    }

    fn apply_cancel(&mut self, id: u64) -> Result<Report, Reject> {
        let Some(pos) = self.live.iter().position(|existing| existing.id == id) else {
            return Err(Reject::UnknownId);
        };
        let removed = self.live.remove(pos);
        Ok(Report::Cancelled(removed))
    }

    fn find_best_crossing(&self, taker: Order) -> Option<usize> {
        let mut best: Option<(usize, u64)> = None;
        for (idx, candidate) in self.live.iter().enumerate() {
            if candidate.side == taker.side {
                continue;
            }
            if !prices_cross(taker.side, taker.price, candidate.price) {
                continue;
            }
            match best {
                None => best = Some((idx, candidate.price)),
                Some((_, best_price))
                    if maker_better_than(taker.side, candidate.price, best_price) =>
                {
                    best = Some((idx, candidate.price));
                }
                Some(_) => {}
            }
        }
        best.map(|(idx, _)| idx)
    }

    fn orders(&self, side: Side) -> Vec<Order> {
        let mut orders: Vec<_> = self
            .live
            .iter()
            .copied()
            .filter(|o| o.side == side)
            .collect();
        orders.sort_by(|a, b| match side {
            Side::Buy => b.price.cmp(&a.price),
            Side::Sell => a.price.cmp(&b.price),
        });
        orders
    }
}

/// Deterministic `SplitMix64` generator (zero external dependencies, no floats).
#[derive(Clone, Copy)]
struct Rng {
    state: u64,
}

impl Rng {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    const fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_range(&mut self, upper_exclusive: u64) -> u64 {
        if upper_exclusive <= 1 {
            return 0;
        }
        self.next_u64() % upper_exclusive
    }

    fn next_inclusive(&mut self, low: u64, high: u64) -> u64 {
        let span = high.saturating_sub(low).saturating_add(1);
        low.saturating_add(self.next_range(span))
    }

    fn next_index(&mut self, len: usize) -> usize {
        let bound = u64::try_from(len).unwrap_or(1);
        usize::try_from(self.next_range(bound)).unwrap_or(0)
    }

    fn next_side(&mut self) -> Side {
        if (self.next_u64() & 1) == 0 {
            Side::Buy
        } else {
            Side::Sell
        }
    }
}

#[track_caller]
fn verify_sequence(seed: Option<u64>, commands: &[Command]) {
    let mut book = Book::default();
    let mut model = RefBook::default();
    for (step, &cmd) in commands.iter().enumerate() {
        let got = book.apply(cmd);
        assert_eq!(
            got,
            model.apply(cmd),
            "seed={seed:?} step={step} cmd={cmd:?}"
        );
        if let (Command::Limit(order), Ok(Report::Placed { fills, resting })) = (cmd, got) {
            let mut lots = u128::from(resting);
            for fill in fills {
                assert!(fill.quantity > 0);
                assert_eq!(fill.taker, order.id);
                assert_ne!(fill.maker, order.id);
                assert!(prices_cross(order.side, order.price, fill.price));
                lots += u128::from(fill.quantity);
            }
            assert_eq!(
                lots,
                u128::from(order.quantity),
                "seed={seed:?} step={step}"
            );
        }

        let mut live = BTreeSet::new();
        for side in [Side::Buy, Side::Sell] {
            let orders = book.orders(side);
            assert_eq!(
                orders,
                model.orders(side),
                "seed={seed:?} step={step} cmd={cmd:?}"
            );
            assert_eq!(book.best(side), orders.first().copied());
            for o in orders {
                assert!(o.quantity > 0 && o.price > 0 && o.side == side);
                assert!(live.insert(o.id), "duplicate ID {}", o.id);
            }
        }
        if let (Some(bid), Some(ask)) = (book.best(Side::Buy), book.best(Side::Sell)) {
            assert!(bid.price < ask.price, "crossed after {cmd:?}");
        }
    }
}

#[test]
fn validation_precedence_without_mutation() -> Result<(), Reject> {
    let mut book = Book::default();
    let buy = Order {
        id: 7,
        side: Side::Buy,
        price: 10,
        quantity: 5,
    };
    let sell = Order {
        id: 9,
        side: Side::Sell,
        price: 20,
        quantity: 3,
    };
    book.apply(Command::Limit(buy))?;
    book.apply(Command::Limit(sell))?;
    for (cmd, why) in [
        (limit(7, Side::Buy, 0, 0), Reject::ZeroPrice),
        (limit(7, Side::Sell, 0, 4), Reject::ZeroPrice),
        (limit(9, Side::Buy, 25, 0), Reject::ZeroQuantity),
        (limit(42, Side::Buy, 15, 0), Reject::ZeroQuantity),
        (limit(7, Side::Buy, 11, 1), Reject::DuplicateId),
        (limit(7, Side::Sell, 5, 1), Reject::DuplicateId),
        (Command::Cancel(42), Reject::UnknownId),
    ] {
        assert_eq!(book.apply(cmd), Err(why));
        assert_eq!(book.orders(Side::Buy), [buy]);
        assert_eq!(book.orders(Side::Sell), [sell]);
    }
    assert_eq!(book.apply(Command::Cancel(7))?, Report::Cancelled(buy));
    assert_eq!(book.apply(Command::Cancel(9))?, Report::Cancelled(sell));
    Ok(())
}

#[test]
fn taker_remainder_precedes_later_same_price_orders() -> Result<(), Reject> {
    let mut book = Book::default();
    book.apply(limit(11, Side::Sell, 100, 4))?;
    book.apply(limit(12, Side::Buy, 100, 8))?;
    book.apply(limit(13, Side::Buy, 100, 3))?;
    assert_eq!(
        book.apply(limit(14, Side::Sell, 100, 9))?,
        Report::Placed {
            fills: vec![
                Fill {
                    maker: 12,
                    taker: 14,
                    price: 100,
                    quantity: 4
                },
                Fill {
                    maker: 13,
                    taker: 14,
                    price: 100,
                    quantity: 3
                },
            ],
            resting: 2,
        }
    );
    book.apply(limit(15, Side::Sell, 100, 2))?;
    assert_eq!(
        book.apply(limit(16, Side::Buy, 100, 1))?,
        Report::Placed {
            fills: vec![Fill {
                maker: 14,
                taker: 16,
                price: 100,
                quantity: 1
            }],
            resting: 0,
        }
    );
    Ok(())
}

#[test]
fn id_reuse_after_cancel_maker_fill_and_taker_fill() {
    verify_sequence(
        None,
        &[
            limit(1, Side::Buy, 10, 5),
            Command::Cancel(1),
            Command::Cancel(1),
            limit(1, Side::Sell, 12, 4),
            limit(2, Side::Buy, 15, 1),
            limit(1, Side::Buy, 15, 1),
            limit(2, Side::Buy, 12, 3),
            Command::Cancel(1),
            limit(3, Side::Sell, 20, 5),
            limit(4, Side::Sell, 20, 5),
            Command::Cancel(3),
            limit(3, Side::Sell, 20, 5),
            limit(5, Side::Buy, 20, 3),
        ],
    );
}

#[test]
fn empty_book_and_unknown_cancels() {
    let commands = [
        Command::Cancel(0),
        Command::Cancel(1),
        Command::Cancel(u64::MAX),
    ];
    verify_sequence(None, &commands);
}

#[test]
fn id_zero_and_u64_max_lifecycle() {
    let commands = [
        limit(0, Side::Sell, 50, 10),
        limit(u64::MAX, Side::Buy, 60, 4),
        Command::Cancel(u64::MAX),
        limit(u64::MAX, Side::Buy, 55, 6),
        Command::Cancel(0),
        Command::Cancel(u64::MAX),
        limit(0, Side::Buy, 1, 1),
        limit(u64::MAX, Side::Sell, 1, 1),
    ];
    verify_sequence(None, &commands);
}

#[test]
fn price_time_priority_partial_maker_retains_position_buy_and_sell() {
    for side in [Side::Sell, Side::Buy] {
        let taker_side = other_side(side);
        let maker_price = 100;
        let taker_price = match taker_side {
            Side::Buy => 120,
            Side::Sell => 80,
        };
        let commands = [
            limit(1, side, maker_price, 10),
            limit(2, side, maker_price, 10),
            limit(3, side, maker_price, 10),
            limit(10, taker_side, taker_price, 3),
            limit(11, taker_side, taker_price, 2),
            limit(12, taker_side, taker_price, 9),
            limit(13, taker_side, taker_price, 11),
            Command::Cancel(3),
        ];
        verify_sequence(None, &commands);
    }
}

#[test]
fn multi_level_sweep_and_maker_price_execution() {
    let commands = [
        limit(1, Side::Sell, 105, 4),
        limit(2, Side::Sell, 101, 3),
        limit(3, Side::Sell, 103, 2),
        limit(4, Side::Sell, 101, 5),
        limit(5, Side::Buy, 110, 11),
        limit(6, Side::Buy, 104, 2),
        limit(7, Side::Buy, 102, 4),
        limit(8, Side::Buy, 104, 3),
        limit(9, Side::Sell, 90, 6),
        limit(10, Side::Sell, 100, 5),
    ];
    verify_sequence(None, &commands);
}

#[test]
fn extreme_u64_prices_and_no_float_or_signed_ordering_bugs() {
    let f64_boundary = 1_u64 << 53;
    let i64_boundary = 1_u64 << 63;

    let commands = [
        limit(1, Side::Sell, f64_boundary + 1, 2),
        limit(2, Side::Sell, f64_boundary, 2),
        limit(3, Side::Sell, u64::MAX, 1),
        limit(4, Side::Sell, u64::MAX - 1, 1),
        limit(5, Side::Sell, i64_boundary, 1),
        limit(6, Side::Sell, i64_boundary - 1, 1),
        limit(7, Side::Buy, f64_boundary, 3),
        Command::Cancel(7),
        limit(8, Side::Buy, u64::MAX, 10),
    ];
    verify_sequence(None, &commands);
}

#[test]
fn extreme_u64_same_level_quantities_no_overflow() {
    let commands = [
        limit(1, Side::Sell, 10, u64::MAX),
        limit(2, Side::Sell, 10, u64::MAX),
        limit(3, Side::Sell, 10, 1),
        limit(4, Side::Buy, 10, u64::MAX),
        limit(5, Side::Buy, 10, 1),
        Command::Cancel(2),
        Command::Cancel(3),
        limit(6, Side::Buy, u64::MAX, u64::MAX - 2),
        limit(7, Side::Buy, u64::MAX, 5),
        limit(8, Side::Sell, u64::MAX, u64::MAX),
        Command::Cancel(7),
    ];
    verify_sequence(None, &commands);
}

#[test]
fn reopening_space_on_an_earlier_page_preserves_arrival_order() {
    for (maker, taker, worse) in [(Side::Sell, Side::Buy, 60), (Side::Buy, Side::Sell, 40)] {
        let commands = [
            limit(1, maker, 50, u64::MAX - 10),
            limit(2, maker, 50, 6),
            limit(3, maker, 50, 7),
            Command::Cancel(2),
            limit(4, taker, 50, 4),
            limit(2, maker, 50, 3),
            limit(5, maker, worse, 9),
            limit(6, taker, worse, u64::MAX),
            Command::Cancel(5),
        ];
        verify_sequence(None, &commands);
    }
}

#[test]
fn wide_multi_level_sweep_and_interleaved_cancels() {
    let mut commands = Vec::new();
    let mut next_id = 1_u64;

    for level in 0_u64..64 {
        for slot in 0_u64..8 {
            commands.push(limit(
                next_id,
                Side::Sell,
                100 + level,
                1 + ((level + slot) % 5),
            ));
            next_id += 1;
        }
    }

    for level in (0_u64..64).step_by(2) {
        let base = 1 + level * 8;
        commands.push(Command::Cancel(base));
        commands.push(Command::Cancel(base + 3));
        commands.push(Command::Cancel(base + 7));
    }

    commands.push(limit(next_id, Side::Buy, 140, 450));
    next_id += 1;

    for level in 0_u64..64 {
        for slot in 0_u64..6 {
            commands.push(limit(
                next_id,
                Side::Buy,
                1 + level,
                1 + ((level * 3 + slot) % 4),
            ));
            next_id += 1;
        }
    }

    commands.push(limit(next_id, Side::Sell, 1, 10_000));
    next_id += 1;

    commands.push(limit(next_id, Side::Buy, 200, 10_000));

    verify_sequence(None, &commands);
}

#[test]
fn fifo_chunk_boundary_sweeps() {
    let sizes = [
        1_u64, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 191, 192, 193,
    ];
    for &size in &sizes {
        let mut commands = Vec::new();
        for idx in 0..size {
            commands.push(limit(idx, Side::Sell, 50, 1 + (idx % 3)));
        }
        let partial_qty = size;
        commands.push(limit(1000, Side::Buy, 50, partial_qty));
        commands.push(Command::Cancel(size - 1));
        commands.push(limit(1001, Side::Buy, 50, size * 4));
        verify_sequence(Some(size), &commands);

        let mut dist_cmds = Vec::new();
        for idx in 0..size {
            dist_cmds.push(limit(idx, Side::Buy, 10 + idx, 2));
        }
        dist_cmds.push(limit(2000, Side::Sell, 10, size + 1));
        dist_cmds.push(limit(2001, Side::Sell, 1, size * 2));
        verify_sequence(Some(size), &dist_cmds);
    }
}

#[test]
fn exhaustive_two_step_with_invalid_commands() {
    let mut alphabet = vec![
        Command::Cancel(0),
        Command::Cancel(1),
        limit(0, Side::Buy, 0, 0),
        limit(0, Side::Buy, 0, 1),
        limit(0, Side::Buy, 1, 0),
        limit(1, Side::Sell, 0, 2),
        limit(1, Side::Sell, 2, 0),
    ];

    for id in [0_u64, 1] {
        for side in [Side::Buy, Side::Sell] {
            for price in [1_u64, 2] {
                for quantity in [1_u64, 2] {
                    alphabet.push(limit(id, side, price, quantity));
                }
            }
        }
    }

    for &first in &alphabet {
        for &second in &alphabet {
            verify_sequence(None, &[first, second]);
        }
    }
}

#[test]
fn exhaustive_three_step_all_valid_and_cancels() {
    let mut alphabet = vec![Command::Cancel(0), Command::Cancel(1)];
    for id in [0_u64, 1] {
        for side in [Side::Buy, Side::Sell] {
            for price in [1_u64, 2] {
                for quantity in [1_u64, 2] {
                    alphabet.push(limit(id, side, price, quantity));
                }
            }
        }
    }

    for &c0 in &alphabet {
        for &c1 in &alphabet {
            for &c2 in &alphabet {
                verify_sequence(None, &[c0, c1, c2]);
            }
        }
    }
}

#[test]
fn exhaustive_four_step_compact_domain() {
    let alphabet = [
        Command::Cancel(0),
        Command::Cancel(1),
        limit(0, Side::Buy, 1, 1),
        limit(0, Side::Buy, 2, 2),
        limit(0, Side::Sell, 1, 2),
        limit(0, Side::Sell, 2, 1),
        limit(1, Side::Buy, 1, 2),
        limit(1, Side::Buy, 2, 1),
        limit(1, Side::Sell, 1, 1),
        limit(1, Side::Sell, 2, 2),
    ];

    for &c0 in &alphabet {
        for &c1 in &alphabet {
            for &c2 in &alphabet {
                for &c3 in &alphabet {
                    verify_sequence(None, &[c0, c1, c2, c3]);
                }
            }
        }
    }
}

fn generate_tight_contention(seed: u64, steps: usize) -> Vec<Command> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(steps);
    for _ in 0..steps {
        let roll = rng.next_range(100);
        let cmd = if roll < 22 {
            Command::Cancel(rng.next_range(8))
        } else if roll < 28 {
            Command::Limit(Order {
                id: rng.next_range(8),
                side: rng.next_side(),
                price: if roll < 25 {
                    0
                } else {
                    rng.next_inclusive(1, 4)
                },
                quantity: if roll >= 25 {
                    0
                } else {
                    rng.next_inclusive(0, 4)
                },
            })
        } else {
            limit(
                rng.next_range(8),
                rng.next_side(),
                rng.next_inclusive(1, 4),
                rng.next_inclusive(1, 4),
            )
        };
        out.push(cmd);
    }
    out
}

fn generate_wide_sweeps(seed: u64, steps: usize) -> Vec<Command> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(steps);
    for _ in 0..steps {
        let roll = rng.next_range(100);
        let cmd = if roll < 18 {
            Command::Cancel(rng.next_range(64))
        } else if roll < 28 {
            let side = rng.next_side();
            let price = match side {
                Side::Buy => rng.next_inclusive(25, 40),
                Side::Sell => rng.next_inclusive(1, 16),
            };
            limit(rng.next_range(64), side, price, rng.next_inclusive(50, 400))
        } else {
            limit(
                rng.next_range(64),
                rng.next_side(),
                rng.next_inclusive(1, 40),
                rng.next_inclusive(1, 20),
            )
        };
        out.push(cmd);
    }
    out
}

fn generate_deep_fifo(seed: u64, steps: usize) -> Vec<Command> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(steps);
    for _ in 0..steps {
        let roll = rng.next_range(100);
        let cmd = if roll < 20 {
            Command::Cancel(rng.next_range(48))
        } else if roll < 32 {
            limit(
                rng.next_range(48),
                rng.next_side(),
                rng.next_inclusive(1, 3),
                rng.next_inclusive(8, 30),
            )
        } else {
            limit(
                rng.next_range(48),
                rng.next_side(),
                rng.next_inclusive(1, 3),
                rng.next_inclusive(1, 5),
            )
        };
        out.push(cmd);
    }
    out
}

fn generate_invalid_and_boundary(seed: u64, steps: usize) -> Vec<Command> {
    let prices = [
        0_u64,
        1,
        2,
        (1_u64 << 53),
        (1_u64 << 53) + 1,
        (1_u64 << 63) - 1,
        1_u64 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    let ids = [0_u64, 1, 2, 3, 4, u64::MAX - 1, u64::MAX];
    let qtys = [0_u64, 1, 2, 3, u64::MAX - 1, u64::MAX];

    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(steps);
    for _ in 0..steps {
        let id = ids.get(rng.next_index(ids.len())).copied().unwrap_or(0);
        if rng.next_range(100) < 25 {
            out.push(Command::Cancel(id));
            continue;
        }
        let price = prices
            .get(rng.next_index(prices.len()))
            .copied()
            .unwrap_or(1);
        let quantity = qtys.get(rng.next_index(qtys.len())).copied().unwrap_or(1);
        out.push(limit(id, rng.next_side(), price, quantity));
    }
    out
}

fn generate_burst_build_and_drain(seed: u64, steps: usize) -> Vec<Command> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(steps);
    let mut next_id = 0_u64;
    for step in 0..steps {
        let phase = (step / 40) % 4;
        let cmd = match phase {
            0 => {
                let id = next_id;
                next_id += 1;
                let side = rng.next_side();
                let price = match side {
                    Side::Buy => rng.next_inclusive(1, 20),
                    Side::Sell => rng.next_inclusive(25, 45),
                };
                limit(id, side, price, rng.next_inclusive(1, 6))
            }

            1 => {
                let id = next_id;
                next_id += 1;
                let side = rng.next_side();
                let price = match side {
                    Side::Buy => rng.next_inclusive(25, 50),
                    Side::Sell => rng.next_inclusive(1, 20),
                };
                limit(id, side, price, rng.next_inclusive(5, 30))
            }

            2 => {
                let span = next_id.max(1);
                Command::Cancel(rng.next_range(span))
            }

            _ => {
                let id = next_id;
                next_id += 1;
                let side = if step % 2 == 0 { Side::Buy } else { Side::Sell };
                let price = match side {
                    Side::Buy => 100,
                    Side::Sell => 1,
                };
                limit(id, side, price, 500)
            }
        };
        out.push(cmd);
    }
    out
}

#[test]
fn differential_tight_contention_seeds() {
    for seed_idx in 0_u64..20 {
        let seed = 0x51A7_0000_0000_0001_u64.wrapping_add(seed_idx * 17);
        let commands = generate_tight_contention(seed, 500);
        verify_sequence(Some(seed), &commands);
    }
}

#[test]
fn differential_wide_multi_level_sweeps() {
    for seed_idx in 0_u64..20 {
        let seed = 0x52B8_0000_0000_0002_u64.wrapping_add(seed_idx * 31);
        let commands = generate_wide_sweeps(seed, 500);
        verify_sequence(Some(seed), &commands);
    }
}

#[test]
fn differential_dense_fifo() {
    for seed_idx in 0_u64..20 {
        let seed = 0x53C9_0000_0000_0003_u64.wrapping_add(seed_idx * 43);
        let commands = generate_deep_fifo(seed, 500);
        verify_sequence(Some(seed), &commands);
    }
}

#[test]
fn differential_invalid_and_boundary_values() {
    for seed_idx in 0_u64..20 {
        let seed = 0x54DA_0000_0000_0004_u64.wrapping_add(seed_idx * 59);
        let commands = generate_invalid_and_boundary(seed, 500);
        verify_sequence(Some(seed), &commands);
    }
}

#[test]
fn differential_burst_build_and_drain() {
    for seed_idx in 0_u64..16 {
        let seed = 0x55EB_0000_0000_0005_u64.wrapping_add(seed_idx * 71);
        let commands = generate_burst_build_and_drain(seed, 640);
        verify_sequence(Some(seed), &commands);
    }
}
