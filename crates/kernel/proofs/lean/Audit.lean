import HelpKernel
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let claims := [
    ``Help.limit_price, ``Help.allocate_spec, ``Help.append_spec,
    ``Help.cut_spec, ``Help.consume_spec, ``Help.depth_preserved,
    ``Help.sweep_append, ``Help.cap_budget, ``Help.pages_equal_serial,
    ``Help.maker_conservation, ``Help.taker_conservation, ``Help.priority,
    ``Help.no_overfill, ``Help.remaining_depth, ``Help.cancel_depth,
    ``Help.closed_prefix, ``Help.completion_order, ``Help.machine_equivalence,
    ``Help.prefix_spec, ``Help.price_time_equivalence]
  for claim in claims do
    for ax in ← collectAxioms claim do
      unless allowed.contains ax do
        throwError "{claim} depends on an unexpected axiom {ax}"
  logInfo m!"Axiom audit passed for {claims.length} theorems."
