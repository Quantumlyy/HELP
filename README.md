# HELP

Hyper Efficient Liquidity - Parallel.

HELP is an in-memory central limit order book for a single instrument. One call to `Book::apply` processes one command. A large incoming order can fill against many resting orders at the same price on multiple CPU cores. The caller sees the trades in price and arrival order.

## Try it

With rustup and a system linker installed, Cargo reads the pinned Rust toolchain from `rust-toolchain.toml`.

```sh
cargo test --locked --workspace
cargo test --locked --release --test parallel
```

The [executable example](crates/book/src/lib.rs) shows a buy limited to 101 taking three lots from a sell at 99. The execution price is 99. Two lots remain at the head of the sell queue.

- Prices and sizes are positive `u64` ticks and lots. There is no floating-point conversion.
- A limit order trades at the best eligible resting price first. Orders at one price fill oldest first. A partially filled maker keeps its position.
- An unfilled remainder joins the back of its own price level. Cancellation returns exactly what was left.
- IDs, including zero, are unique across both sides while live. They become reusable on fill or cancellation. Rejection leaves the book unchanged.

## How a sweep runs

1. **Plan in order.** Walk the opposite price ladder from best to worst. Each price holds a queue of pages. A page contains up to 64 makers and an exact total. If the next addition would overflow that total, it starts another page. Each eligible page gets the smaller of its depth and the incoming quantity still available.
2. **Match disjoint pages.** Each worker owns a separate mutable page. The [Rust kernel](crates/kernel/src/lib.rs) finds the fully filled prefix and at most one final partial fill. A single page runs inline. Multiple pages use the current Rayon pool.
3. **Report in order.** Indexed collection restores the plan order regardless of when workers finish. The book drops empty pages and levels. Only the last trade can leave a partly filled maker.
4. **Release filled IDs.** The [live order index](crates/book/src/live.rs) splits IDs across 16 independent maps. Each ID always goes to the same map. Up to 1,024 removals run inline. Larger batches go to workers, one mutable map per task. The partially filled ID stays live. Any unfilled incoming quantity then rests on the book.

For example, an order for 10 lots facing page totals of 4, 9 and 6 gives the first two pages budgets of 4 and 6. The third stays untouched. The second worker can finish first without changing the execution order.

The caller supplies the order of commands. Independent books can run concurrently. Within one book, planning, assembling the report and grouping IDs are serial. A cancellation finds the price through the ID index, then scans that level. The page size, map count and batching threshold are tuning choices. Uneven ID distribution can concentrate work on one map. More threads can add overhead on shallow sweeps.

## Test and lint

```sh
bash scripts/check.sh
```

The script checks stable rustfmt, Clippy including pedantic lints, documentation, Nextest in debug and release, and Rust documentation examples. Workspace code forbids unsafe Rust. Warnings fail the build and release arithmetic keeps overflow checks. Nextest disables retries and writes separate JUnit reports under `target/nextest/ci` and `target/nextest/ci-release`.

| Suite | What it checks |
| --- | --- |
| [Flat reference book](crates/book/tests/oracle.rs) | Compares every response, best order and both ordered snapshots after each command. Covers 16,361 exhaustive short histories, 96 reproducible generated streams and queue priority after a cancellation frees space on a page near `u64::MAX`. |
| [Parallel sweeps](crates/book/tests/parallel.rs) | Starts with 65,536 makers at one price, cancels an entire interior page, then checks every fill and both survivors with 1, 2 and 4 workers. Replays multi-price sweeps on 1, 2, 3 and 6 workers and checks which IDs can be reused on either side of the batching threshold. |
| [Concentrated IDs](crates/book/tests/skew.rs) | Sends 1,153 makers to one ID map. With one and four workers on both sides, the test reuses every released ID and checks that a partial fill and two untouched orders stay live. |
| [Partition properties](crates/book/tests/partition.rs) | Uses 512 generated cases with shrinking. Changing page boundaries by cancelling temporary orders must preserve reports and state. |
| [Kernel](crates/kernel/tests/allocations.rs) | Checks small splits exhaustively, every cut on a uniform page, full-width prices and sizes, and page overflow. |

## Measure one incoming order

```sh
cargo run --locked --release --example deep_sweep > sweep.csv
```

The [example](crates/book/examples/deep_sweep.rs) builds a fresh book with 65,536 sell orders of three lots at one price. It times a single buy that takes one maker, just over half the book or the entire book. Each case rotates through pools of 1, 2 and 4 workers. The CSV records 21 samples after three warmups per case.

Only `Book::apply` is timed, including report construction and ID removal. The example checks each fill and the best remaining order after the timer stops. A failed check stops the run. These are command latencies on a synthetic book. They exclude setup, transport and persistence.

## Lean verification

The workspace separates the [order book](crates/book) from a [dependency-free matching kernel](crates/kernel). Hax uses Charon and Aeneas to translate the actual kernel, including the Rust loop, into [Lean definitions](crates/kernel/proofs/lean/HelpKernel/Extraction). The handwritten proofs use those definitions directly.

- [Sweep](crates/kernel/proofs/lean/HelpKernel/Verification/Sweep.lean) proves conservation on both sides, the quantity available at every maker position and equivalence for any page partition. It proves that the fully filled orders form a prefix of the trades, followed by at most one partial fill.
- [Kernel proofs](crates/kernel/proofs/lean/HelpKernel/Verification/ProofObligations.lean) prove the machine arithmetic, exact page append or split, bounds for the FIFO loop, the partial fill cut and the remaining cached depth.
- [Price-time proof](crates/kernel/proofs/lean/HelpKernel/Verification/PriceTime.lean) proves that stopping at the first ineligible price skips no valid order. Given a sorted ladder, FIFO input and correct page totals, the planner can stop once the incoming quantity reaches zero. If each job completes exactly once and writes to its assigned slot, every completion order gives the same per-maker quantities and incoming remainder as the sequential specification. The model keeps zero fills to compare each position.

**Proof boundary.** Lean checks the extracted kernel and its composition in the model. The Rust containers, maintenance of the live ID index, wiring of cancellations and reports, and Rayon scheduling are tested separately. The proof assumes the translation and library models are faithful. It does not certify the entire engine or its behavior during process failure.

```sh
bash scripts/check-extraction.sh
bash scripts/check-lean.sh
```

The first command translates a temporary copy of the crates, including build scripts. It checks the Rust lockfile and compares the generated definitions, assumptions and toolchain files with the checked-in copies. To refresh the translation after editing the kernel, run `(cd crates/kernel && cargo hax into lean)`, review the diff, then rerun both checks.

The second command builds the Lean project and checks every file under `HelpKernel/Verification`, including nested files, with warnings treated as errors. [Contracts.lean](crates/kernel/proofs/lean/Contracts.lean) checks the statements of all 20 theorems and the definitions that connect price priority, page budgets and worker results to the extracted kernel. For example, limiting the price-time proof to one page would still leave a valid proof, but it would fail this check. [Audit.lean](crates/kernel/proofs/lean/Audit.lean) checks that the theorems depend only on the three listed standard Lean axioms.

Review changes to the contracts, audit, dependency pins and CI scripts independently of implementation changes. CI can catch a weaker proof against a fixed contract. Someone who edits both can change what CI accepts.

## Reproduce the CI tools

On Linux x86-64, use a dedicated directory, rustup, a C toolchain, Git, Bash, curl, GNU tar and zstd. The installer checks the downloaded release hashes. For only the Rust tests and lint checks, install just Nextest.

```sh
tools="$(mktemp -d)"
for tool in nextest hax lean; do
    bash scripts/install-linux-tool.sh "$tool" "$tools"
done
export PATH="$tools/bin:$PATH"
bash scripts/check.sh
bash scripts/check-extraction.sh
bash scripts/check-lean.sh
```

The first proof run downloads the pinned translation tools, a nightly Rust toolchain, Lean packages and the Mathlib cache. Allow about 16 GiB of free disk space for a full local setup. [CI](.github/workflows/check.yml) runs Rust, translation freshness and Lean in separate jobs. All three checks must pass to establish the connection between the Rust source and the proofs.

This workspace implements matching and cancellation only. It has no exchange connection, account balances, settlement, persistence or recovery layer.
