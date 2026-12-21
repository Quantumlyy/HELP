import HelpKernel

open Aeneas Aeneas.Std RustM
open help_kernel
open Help

example : Page = (U64 × Slice Maker) := rfl
example : PricedPage = (U64 × Page) := rfl
example : Result = List (Nat × Nat) := rfl
example : U64 → Slice Maker → Job := Job.mk
example : List Job → List Page → U64 → Plan := Plan.mk

example (buy : Bool) (x y : PricedPage) :
    precedes buy x y ↔ if buy then x.1.val ≤ y.1.val else y.1.val ≤ x.1.val := Iff.rfl

example (buy : Bool) (limit : U64) (p : PricedPage) :
    eligible buy limit p =
      (if buy then decide (p.1.val ≤ limit.val) else decide (limit.val ≤ p.1.val)) := rfl

example (ms : List Maker) : lots ms = ms.map (fun m => m.quantity.val) := rfl

example (ps : List Page) :
    flattenLots ps = (ps.map (fun p => lots p.2.val)).flatten := rfl

example (q : Nat) : sweep q [] = [] := rfl

example (q m : Nat) (ms : List Nat) :
    sweep q (m :: ms) = (min q m, m - q) :: sweep (q - m) ms := rfl

example (q : Nat) : byPage q [] = [] := rfl

example (q : Nat) (p : List Nat) (ps : List (List Nat)) :
    byPage q (p :: ps) = sweep (min q p.sum) p ++ byPage (q - p.sum) ps := rfl

example (q : Nat) : cut q [] = (0, 0) := rfl

example (q m : Nat) (ms : List Nat) :
    cut q (m :: ms) = (if q < m then (0, q)
      else let rest := cut (q - m) ms; (rest.1 + 1, rest.2)) := rfl

example (k f : Nat) : expand k f [] = [] := by cases k <;> rfl

example (f x : Nat) (xs : List Nat) :
    expand 0 f (x :: xs) = (f, x - f) :: sweep 0 xs := rfl

example (k f x : Nat) (xs : List Nat) :
    expand (k + 1) f (x :: xs) = (x, 0) :: expand k f xs := rfl

example (buy : Bool) (limit : U64) : crossingPrefix buy limit [] = ok [] := rfl

example (buy : Bool) (limit : U64) (p : PricedPage) (ps : List PricedPage) :
    crossingPrefix buy limit (p :: ps) = (do
      let withinLimit ← crosses buy limit p.1
      if withinLimit then
        let tail ← crossingPrefix buy limit ps
        ok (p.2 :: tail)
      else ok []) := rfl

example (q : U64) : prepare q [] = ok ⟨[], [], q⟩ := rfl

example (q : U64) (p : Page) (ps : List Page) :
    prepare q (p :: ps) = (if q.val = 0 then ok ⟨[], p :: ps, q⟩
      else do
        let a ← allocate q p.1
        let tail ← prepare a.remaining ps
        ok { tail with jobs := ⟨a.filled, p.2⟩ :: tail.jobs }) := rfl

example (buy : Bool) (limit q : U64) (ps : List PricedPage) :
    planPrices buy limit q ps = (do
      let pages ← crossingPrefix buy limit ps
      prepare q pages) := rfl

example (job : Job) :
    execute job = (do
      let c ← consume job.budget job.makers
      ok (expand c.closed.val c.last_fill.val (lots job.makers.val))) := rfl

example (jobs : List Job) (order : Equiv.Perm (Fin jobs.length)) :
    collect jobs order =
      List.ofFn (fun slot => execute (jobs.get (order (order.symm slot)))) := rfl

example : ∀ (buy : Bool) (limit maker : U64),
    crosses buy limit maker = ok (if buy then decide (maker.val ≤ limit.val)
      else decide (limit.val ≤ maker.val)) :=
  @limit_price

example : ∀ (x y : U64),
    ∃ a : Allocation, allocate x y = ok a ∧
      a.filled.val = min x.val y.val ∧
      a.remaining.val = x.val - y.val ∧
      a.resting.val = y.val - x.val :=
  @allocate_spec

example : ∀ (n : Usize) (d x : U64),
    if n.val < 64 ∧ d.val + x.val < 2 ^ 64 then
      ∃ z : U64, append_depth n d x = ok (CoreModels.core.option.Option.Some z) ∧
        z.val = d.val + x.val
    else append_depth n d x = ok CoreModels.core.option.Option.None :=
  @append_spec

example : ∀ (q : Nat) (xs : List Nat),
    let k := (cut q xs).1
    let f := (cut q xs).2
    expand k f xs = sweep q xs ∧ k ≤ xs.length ∧
      (match xs[k]? with | none => f = 0 | some x => f < x) :=
  @cut_spec

example : ∀ (q : U64) (ms : Slice Maker),
    ∃ c : Consumption, consume q ms = ok c ∧
      expand c.closed.val c.last_fill.val (lots ms.val) = sweep q.val (lots ms.val) ∧
      c.closed.val ≤ ms.val.length ∧
      (match (lots ms.val)[c.closed.val]? with
       | none => c.last_fill.val = 0
       | some x => c.last_fill.val < x) :=
  @consume_spec

example : ∀ (q d : U64) (ms : Slice Maker),
    d.val = (lots ms.val).sum →
    ∃ a : Allocation, ∃ c : Consumption,
      allocate q d = ok a ∧ consume a.filled ms = ok c ∧
      (expand c.closed.val c.last_fill.val (lots ms.val) |>.map Prod.snd).sum = a.resting.val :=
  @depth_preserved

example : ∀ (q : Nat) (xs ys : List Nat),
    sweep q (xs ++ ys) = sweep q xs ++ sweep (q - xs.sum) ys :=
  @sweep_append

example : ∀ (q : Nat) (xs : List Nat),
    sweep (min q xs.sum) xs = sweep q xs :=
  @cap_budget

example : ∀ (q : Nat) (ps : List (List Nat)),
    byPage q ps = sweep q ps.flatten :=
  @pages_equal_serial

example : ∀ (q : Nat) (xs : List Nat),
    (sweep q xs).map (fun r => r.1 + r.2) = xs :=
  @maker_conservation

example : ∀ (q : Nat) (xs : List Nat),
    ((sweep q xs).map Prod.fst).sum + (q - xs.sum) = q :=
  @taker_conservation

example : ∀ (q : Nat) (before after : List Nat) (m : Nat),
    (sweep q (before ++ m :: after))[before.length]? =
      some (min (q - before.sum) m, m - (q - before.sum)) :=
  @priority

example : ∀ (q : Nat) (xs : List Nat),
    ((sweep q xs).map Prod.fst).sum = min q xs.sum :=
  @no_overfill

example : ∀ (q : Nat) (xs : List Nat),
    ((sweep q xs).map Prod.snd).sum = xs.sum - q :=
  @remaining_depth

example : ∀ (before after : List Nat) (m : Nat),
    (before ++ m :: after).sum - m = (before ++ after).sum :=
  @cancel_depth

example : ∀ (q : Nat) (xs : List Nat),
    let fills := (sweep q xs).filter (fun r => 0 < r.1)
    let closed := fills.filter (fun r => r.2 == 0)
    fills.take closed.length = closed ∧ fills.length ≤ closed.length + 1 :=
  @closed_prefix

example : ∀ (jobs : List Job) (order : Equiv.Perm (Fin jobs.length)),
    collect jobs order = jobs.map execute :=
  @completion_order

example : ∀ (q : U64) (ps : List Page),
    (∀ p ∈ ps, p.1.val = (lots p.2.val).sum) →
    ∃ plan : Plan, ∃ groups : List Result, prepare q ps = ok plan ∧
      (∀ order : Equiv.Perm (Fin plan.jobs.length),
        collect plan.jobs order = groups.map RustM.ok) ∧
      groups.flatten ++ sweep 0 (flattenLots plan.untouched) = sweep q.val (flattenLots ps) ∧
      plan.left.val = q.val - (flattenLots ps).sum :=
  @machine_equivalence

example : ∀ (buy : Bool) (limit : U64) (ps : List PricedPage),
    ps.Pairwise (precedes buy) →
    crossingPrefix buy limit ps = ok ((ps.filter (eligible buy limit)).map Prod.snd) :=
  @prefix_spec

example : ∀ (buy : Bool) (limit q : U64) (ps : List PricedPage),
    ps.Pairwise (precedes buy) →
    (∀ p ∈ ps, p.2.1.val = (lots p.2.2.val).sum) →
    let xs := flattenLots ((ps.filter (eligible buy limit)).map Prod.snd)
    ∃ plan : Plan, ∃ groups : List Result, planPrices buy limit q ps = ok plan ∧
      (∀ order : Equiv.Perm (Fin plan.jobs.length),
        collect plan.jobs order = groups.map RustM.ok) ∧
      groups.flatten ++ sweep 0 (flattenLots plan.untouched) = sweep q.val xs ∧
      plan.left.val = q.val - xs.sum :=
  @price_time_equivalence
