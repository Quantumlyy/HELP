import Std

/-! The input is the crossing prefix in price-time order, in lots.
Each output pair gives the fill and remaining quantity of the maker
at that position. Zero fills are retained so positions never shift. -/

namespace Help

abbrev Result := List (Nat × Nat)

def sweep : Nat → List Nat → Result
  | _, [] => []
  | q, m :: ms => (min q m, m - q) :: sweep (q - m) ms

def byPage : Nat → List (List Nat) → Result
  | _, [] => []
  | q, p :: ps => sweep (min q p.sum) p ++ byPage (q - p.sum) ps

theorem sweep_append (q : Nat) (xs ys : List Nat) :
    sweep q (xs ++ ys) = sweep q xs ++ sweep (q - xs.sum) ys := by
  induction xs generalizing q with
  | nil => simp [sweep]
  | cons x xs ih => simp [sweep, ih, Nat.sub_sub]

theorem cap_budget (q : Nat) (xs : List Nat) :
    sweep (min q xs.sum) xs = sweep q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons, sweep]
    rw [show min q (x + xs.sum) - x = min (q - x) xs.sum by omega, ih]
    congr 2 <;> omega

/-- Every partition gives the same fills and residual quantities in the same order. -/
theorem pages_equal_serial (q : Nat) (ps : List (List Nat)) :
    byPage q ps = sweep q ps.flatten := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
    rw [byPage, cap_budget, ih, List.flatten_cons, sweep_append]

theorem maker_conservation (q : Nat) (xs : List Nat) :
    (sweep q xs).map (fun r => r.1 + r.2) = xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [sweep, List.map_cons, ih]
    congr 1
    omega

theorem taker_conservation (q : Nat) (xs : List Nat) :
    ((sweep q xs).map Prod.fst).sum + (q - xs.sum) = q := by
  induction xs generalizing q with
  | nil => simp [sweep]
  | cons x xs ih =>
    simp only [sweep, List.map_cons, List.sum_cons]
    have := ih (q - x)
    omega

/-- The order immediately after a prefix gets only what that prefix leaves. -/
theorem priority (q : Nat) (before after : List Nat) (m : Nat) :
    (sweep q (before ++ m :: after))[before.length]? =
      some (min (q - before.sum) m, m - (q - before.sum)) := by
  induction before generalizing q with
  | nil => simp [sweep]
  | cons x xs ih => simp [sweep, ih, Nat.sub_sub]

theorem no_overfill (q : Nat) (xs : List Nat) :
    ((sweep q xs).map Prod.fst).sum = min q xs.sum := by
  have := taker_conservation q xs
  omega

theorem remaining_depth (q : Nat) (xs : List Nat) :
    ((sweep q xs).map Prod.snd).sum = xs.sum - q := by
  induction xs generalizing q with
  | nil => simp [sweep]
  | cons x xs ih =>
    simp only [sweep, List.map_cons, List.sum_cons, ih]
    omega

theorem cancel_depth (before after : List Nat) (m : Nat) :
    (before ++ m :: after).sum - m = (before ++ after).sum := by
  simp only [List.sum_cons, List.sum_append]
  omega

/-- A maker that remains open can occur only in the final emitted fill.
Thus taking the first n fills releases exactly the n fully filled IDs. -/
theorem closed_prefix (q : Nat) (xs : List Nat) :
    let fills := (sweep q xs).filter (fun r => 0 < r.1)
    let closed := fills.filter (fun r => r.2 == 0)
    fills.take closed.length = closed ∧ fills.length ≤ closed.length + 1 := by
  induction xs generalizing q with
  | nil => simp [sweep]
  | cons x xs ih =>
    by_cases zero : x = 0 ∨ q = 0
    · rcases zero with h|h
      · simpa [sweep, h] using ih q
      · simpa [sweep, h] using ih 0
    have pos : 0 < min q x := by omega
    by_cases done : x ≤ q
    · have h := ih (q - x)
      simp [sweep, pos, Nat.sub_eq_zero_of_le done, List.take_succ_cons] at h ⊢
      exact h
    · have tail : (sweep 0 xs).filter (fun r => 0 < r.1) = [] := by
        clear ih
        induction xs with
        | nil => rfl
        | cons m ms ht => simp [sweep, ht]
      have left : x - q ≠ 0 := by omega
      simp [sweep, pos, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge done), tail, left]

end Help
