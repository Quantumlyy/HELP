import HelpKernel.Verification.ProofObligations

open Aeneas Aeneas.Std RustM
open help_kernel

namespace Help

abbrev PricedPage := U64 × Page

def precedes (buy : Bool) (x y : PricedPage) : Prop :=
  if buy then x.1.val ≤ y.1.val else y.1.val ≤ x.1.val

def eligible (buy : Bool) (limit : U64) (p : PricedPage) : Bool :=
  if buy then decide (p.1.val ≤ limit.val) else decide (limit.val ≤ p.1.val)

noncomputable def crossingPrefix (buy : Bool) (limit : U64) :
    List PricedPage → RustM (List Page)
  | [] => ok []
  | p :: ps => do
    let eligiblePrice ← crosses buy limit p.1
    if eligiblePrice then
      let tail ← crossingPrefix buy limit ps
      ok (p.2 :: tail)
    else ok []

/-- Stopping at the first out-of-limit price skips no eligible maker. -/
theorem prefix_spec (buy : Bool) (limit : U64) (ps : List PricedPage)
    (sorted : ps.Pairwise (precedes buy)) :
    crossingPrefix buy limit ps = ok ((ps.filter (eligible buy limit)).map Prod.snd) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨best, ordered⟩ := List.pairwise_cons.mp sorted
    have test : crosses buy limit p.1 = ok (eligible buy limit p) := limit_price buy limit p.1
    cases e : eligible buy limit p with
    | true => simp [crossingPrefix, test, e, ih ordered]
    | false =>
      have skip : ps.filter (eligible buy limit) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have h := best x hx
        cases buy <;> simp [eligible, precedes] at e h ⊢ <;> omega
      simp [crossingPrefix, test, e, skip]

noncomputable def planPrices (buy : Bool) (limit q : U64) (ps : List PricedPage) :
    RustM Plan := do
  let pages ← crossingPrefix buy limit ps
  prepare q pages

/-- For a sorted ladder with exact totals, every completion order gives the same
per-maker quantities and incoming remainder as the price-time specification. -/
theorem price_time_equivalence (buy : Bool) (limit q : U64) (ps : List PricedPage)
    (sorted : ps.Pairwise (precedes buy))
    (depth : ∀ p ∈ ps, p.2.1.val = (lots p.2.2.val).sum) :
    let xs := flattenLots ((ps.filter (eligible buy limit)).map Prod.snd)
    ∃ plan : Plan, ∃ groups : List Result, planPrices buy limit q ps = ok plan ∧
      (∀ order, collect plan.jobs order = groups.map RustM.ok) ∧
      groups.flatten ++ sweep 0 (flattenLots plan.untouched) = sweep q.val xs ∧
      plan.left.val = q.val - xs.sum := by
  have exactDepth : ∀ p ∈ (ps.filter (eligible buy limit)).map Prod.snd,
      p.1.val = (lots p.2.val).sum := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact depth e (List.mem_filter.mp he).1
  simpa [planPrices, prefix_spec buy limit ps sorted] using machine_equivalence q _ exactDepth

end Help
