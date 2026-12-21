import HelpKernel.Extraction
import HelpKernel.Verification.Sweep

open Aeneas Aeneas.Std RustM
open help_kernel

namespace Help

theorem limit_price (buy : Bool) (limit maker : U64) :
    crosses buy limit maker = ok (if buy then decide (maker.val ≤ limit.val)
      else decide (limit.val ≤ maker.val)) := by
  cases buy <;> simp [crosses]

private theorem sub_ok (x y : U64) (h : y.val ≤ x.val) :
    ∃ z : U64, x - y = ok z ∧ z.val = x.val - y.val := by
  rw [show x - y = UScalar.sub x y by rfl, UScalar.sub, ite_eq_right (Nat.not_lt.mpr h)]
  refine ⟨_, rfl, ?_⟩
  have bound := x.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound

theorem allocate_spec (x y : U64) :
    ∃ a : Allocation, allocate x y = ok a ∧
      a.filled.val = min x.val y.val ∧
      a.remaining.val = x.val - y.val ∧
      a.resting.val = y.val - x.val := by
  unfold allocate
  simp only [UScalar.le_equiv]
  split
  · rename_i h
    obtain ⟨z, hz, hv⟩ := sub_ok y x h
    rw [hz]
    refine ⟨⟨x, 0#u64, z⟩, by simp, ?_⟩
    simp [hv, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
  · rename_i h
    have le := Nat.le_of_not_ge h
    obtain ⟨z, hz, hv⟩ := sub_ok x y le
    rw [hz]
    refine ⟨⟨y, z, 0#u64⟩, by simp, ?_⟩
    simp [hv, Nat.min_eq_right le, Nat.sub_eq_zero_of_le le]

def cut : Nat → List Nat → Nat × Nat
  | _, [] => (0, 0)
  | q, m :: ms =>
    if q < m then (0, q)
    else let rest := cut (q - m) ms; (rest.1 + 1, rest.2)

def expand : Nat → Nat → List Nat → Result
  | _, _, [] => []
  | 0, f, x :: xs => (f, x - f) :: sweep 0 xs
  | k + 1, f, x :: xs => (x, 0) :: expand k f xs

theorem cut_spec (q : Nat) (xs : List Nat) :
    let k := (cut q xs).1
    let f := (cut q xs).2
    expand k f xs = sweep q xs ∧ k ≤ xs.length ∧
      (match xs[k]? with | none => f = 0 | some x => f < x) := by
  induction xs generalizing q with
  | nil => simp [cut, expand, sweep]
  | cons x xs ih =>
    rw [cut]
    split
    · rename_i h
      simp [expand, sweep, h, Nat.min_eq_left (Nat.le_of_lt h), Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    · rename_i h
      have le := Nat.le_of_not_gt h
      have spec := ih (q - x)
      simp only [expand, sweep, Nat.min_eq_right le, Nat.sub_eq_zero_of_le le,
        List.length_cons, List.getElem?_cons_succ, Nat.succ_le_succ_iff]
      exact ⟨by rw [spec.1], spec.2⟩

private theorem next_index (i : Usize) (h : i.val < Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have b : UScalar.check_bounds .Usize (i.val + (1#usize).val) := by
    rw [UScalar.check_bounds_eq_inBounds]
    simp [UScalar.inBounds]
    simp [Usize.max, Usize.numBits] at h
    omega
  rw [show i + 1#usize = UScalar.add i 1#usize by rfl, UScalar.add,
    UScalar.tryMk, UScalar.tryMkOpt, dite_eq_left b]
  refine ⟨_, rfl, ?_⟩
  simp

def lots (ms : List Maker) := ms.map (fun x => x.quantity.val)

private theorem loop_spec (s : Slice Maker) (q : U64) (i : Usize) (xs : List Maker)
    (tail : s.val.drop i.val = xs) (hi : i.val ≤ s.val.length) :
    ∃ n : Usize, ∃ f : U64, consume_loop q s i = ok (n, f) ∧
      n.val = i.val + (cut q.val (lots xs)).1 ∧ f.val = (cut q.val (lots xs)).2 := by
  induction xs generalizing i q with
  | nil =>
    have h : ¬ i.val < s.val.length := by simpa using tail
    rw [consume_loop, loop]
    simp [consume_loop.body, CoreModels.core.slice.Slice.len,
      CoreModels.rust_primitives.slice.slice_length, h, lots, cut]
  | cons m ms ih =>
    have h : i.val < s.val.length := by
      have ht := congrArg List.length tail
      simp only [List.length_drop, List.length_cons] at ht
      omega
    have idx : s.val[i.val]? = some m := by
      have := congrArg List.head? tail
      simpa using this
    have ix : s.index_usize i = ok m := by simp [Slice.index_usize, idx]
    obtain ⟨a, ha, hf, hr, hm⟩ := allocate_spec q m.quantity
    rw [consume_loop, loop]
    by_cases small : q.val < m.quantity.val
    · have nonzero : a.resting.val ≠ 0 := by omega
      refine ⟨i, a.filled, ?_⟩
      simp [consume_loop.body, CoreModels.core.slice.Slice.len,
        CoreModels.rust_primitives.slice.slice_length, h, ix, ha, nonzero,
        lots, cut, small, hf, Nat.min_eq_left (Nat.le_of_lt small)]
    · have full : a.resting.val = 0 := by omega
      obtain ⟨j, hj, hjv⟩ := next_index i (Nat.lt_of_lt_of_le h s.property)
      have rest : s.val.drop j.val = ms := by
        rw [hjv, ← List.drop_drop, tail]
        rfl
      obtain ⟨n, f, loop_eq, hn, hfv⟩ := ih a.remaining j rest (by omega)
      refine ⟨n, f, ?_, ?_, ?_⟩
      · simp [consume_loop.body, CoreModels.core.slice.Slice.len,
          CoreModels.rust_primitives.slice.slice_length, h, ix, ha, full, hj,
          consume_loop] at loop_eq ⊢
        exact loop_eq
      · simp [lots, cut, small, hn, hr, hjv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · simp [lots, cut, small, hfv, hr]

theorem consume_spec (q : U64) (ms : Slice Maker) :
    ∃ c : Consumption, consume q ms = ok c ∧
      expand c.closed.val c.last_fill.val (lots ms.val) = sweep q.val (lots ms.val) ∧
      c.closed.val ≤ ms.val.length ∧
      (match (lots ms.val)[c.closed.val]? with
       | none => c.last_fill.val = 0
       | some x => c.last_fill.val < x) := by
  obtain ⟨n, f, hx, hn, hf⟩ := loop_spec ms q 0#usize ms.val (by simp) (by simp)
  refine ⟨⟨n, f⟩, by simp [consume, hx], ?_⟩
  have spec := cut_spec q.val (lots ms.val)
  simpa only [hn, hf, show (0#usize).val = 0 by rfl, Nat.zero_add, lots,
    List.length_map] using spec

theorem append_spec (n : Usize) (d x : U64) :
    if n.val < 64 ∧ d.val + x.val < 2 ^ 64 then
      ∃ z : U64, append_depth n d x = ok (CoreModels.core.option.Option.Some z) ∧
        z.val = d.val + x.val
    else append_depth n d x = ok CoreModels.core.option.Option.None := by
  have add := UScalar.overflowing_add_eq d x
  have bound : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  simp only [bound] at add
  generalize he : UScalar.overflowing_add d x = z at add
  obtain ⟨v, overflow⟩ := z
  by_cases count : n.val < 64
  · have fits := Nat.not_le.mpr count
    by_cases small : d.val + x.val < 2 ^ 64
    · have h : ¬ d.val + x.val > 2 ^ 64 - 1 := by omega
      simp only [ite_eq_right h] at add
      rw [ite_eq_left ⟨count, small⟩]
      refine ⟨v, ?_, add.1⟩
      simp [append_depth, fits, CoreModels.core.num.U64.checked_add,
        CoreModels.core.num.U64.overflowing_add,
        CoreModels.rust_primitives.arithmetic.overflowing_add_u64, he, show overflow = _ from add.2]
    · have h : d.val + x.val > 2 ^ 64 - 1 := by omega
      simp only [ite_eq_left h] at add
      rw [ite_eq_right (fun hs => small hs.2)]
      simp [append_depth, fits, CoreModels.core.num.U64.checked_add,
        CoreModels.core.num.U64.overflowing_add,
        CoreModels.rust_primitives.arithmetic.overflowing_add_u64, he, show overflow = _ from add.2]
  · simp [append_depth, count, Nat.le_of_not_gt count]

abbrev Page := U64 × Slice Maker

def flattenLots (ps : List Page) := (ps.map (fun p => lots p.2.val)).flatten

structure Job where
  budget : U64
  makers : Slice Maker

structure Plan where
  jobs : List Job
  untouched : List Page
  left : U64

noncomputable def prepare : U64 → List Page → RustM Plan
  | q, [] => ok ⟨[], [], q⟩
  | q, p :: ps =>
    if q.val = 0 then ok ⟨[], p :: ps, q⟩
    else do
      let a ← allocate q p.1
      let tail ← prepare a.remaining ps
      ok { tail with jobs := ⟨a.filled, p.2⟩ :: tail.jobs }

noncomputable def execute (job : Job) : RustM Result := do
  let c ← consume job.budget job.makers
  ok (expand c.closed.val c.last_fill.val (lots job.makers.val))

/-- Each job finishes once. Rank k finishes job order(k), whose result belongs
in its original slot. An index lookup models the ordered collector. -/
noncomputable def collect (jobs : List Job) (order : Equiv.Perm (Fin jobs.length)) :
    List (RustM Result) :=
  let completed := fun k => execute (jobs.get (order k))
  List.ofFn fun slot => completed (order.symm slot)

theorem completion_order (jobs : List Job) (order : Equiv.Perm (Fin jobs.length)) :
    collect jobs order = jobs.map execute := by
  conv => rhs; rw [← List.ofFn_get jobs, List.map_ofFn]
  simp [collect, Function.comp_def]

/-- The budget planner stops at exhaustion. Reassembling the worker results
and the untouched suffix recovers the sequential answer at every position. -/
theorem machine_equivalence (q : U64) (ps : List Page)
    (depth : ∀ p ∈ ps, p.1.val = (lots p.2.val).sum) :
    ∃ plan : Plan, ∃ groups : List Result, prepare q ps = ok plan ∧
      (∀ order, collect plan.jobs order = groups.map RustM.ok) ∧
      groups.flatten ++ sweep 0 (flattenLots plan.untouched) = sweep q.val (flattenLots ps) ∧
      plan.left.val = q.val - (flattenLots ps).sum := by
  induction ps generalizing q with
  | nil => exact ⟨⟨[], [], q⟩, [], rfl, fun order => completion_order [] order,
      by simp [flattenLots, sweep], by simp [flattenLots]⟩
  | cons p ps ih =>
    by_cases empty : q.val = 0
    · exact ⟨⟨[], p :: ps, q⟩, [], by simp [prepare, empty],
        fun order => completion_order [] order, by simp [empty], by simp [empty]⟩
    obtain ⟨a, ha, hf, hr, _⟩ := allocate_spec q p.1
    obtain ⟨c, hc, hspec, _⟩ := consume_spec a.filled p.2
    have d := depth p (by simp)
    obtain ⟨tail, groups, hp, hg, ht, hl⟩ :=
      ih a.remaining (fun x hx => depth x (List.mem_cons_of_mem p hx))
    refine ⟨{ tail with jobs := ⟨a.filled, p.2⟩ :: tail.jobs },
      sweep a.filled.val (lots p.2.val) :: groups, ?_, ?_, ?_, ?_⟩
    · simp [prepare, empty, ha, hp]
    · intro order
      have prior := hg (Equiv.refl _)
      rw [completion_order] at prior ⊢
      simp only [List.map_cons, prior]
      simp [execute, hc, hspec]
    · rw [List.flatten_cons, List.append_assoc, ht]
      simp [hf, hr, d, cap_budget, flattenLots, sweep_append]
    · simp [flattenLots, hl, hr, d, Nat.sub_sub]

/-- The depth saved by the planner equals what the page worker leaves. -/
theorem depth_preserved (q d : U64) (ms : Slice Maker)
    (depth : d.val = (lots ms.val).sum) :
    ∃ a : Allocation, ∃ c : Consumption,
      allocate q d = ok a ∧ consume a.filled ms = ok c ∧
      (expand c.closed.val c.last_fill.val (lots ms.val) |>.map Prod.snd).sum = a.resting.val := by
  obtain ⟨a, ha, hf, _, hm⟩ := allocate_spec q d
  obtain ⟨c, hc, hspec, _⟩ := consume_spec a.filled ms
  refine ⟨a, c, ha, hc, ?_⟩
  rw [hspec, hf, depth, cap_budget, remaining_depth, hm, depth]

end Help
