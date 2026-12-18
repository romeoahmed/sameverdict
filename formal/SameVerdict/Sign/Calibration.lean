module

public import SameVerdict.Sign.Test

/-!
# One-pass calibration of the finite sign test

At row `h`, `a` is the last failing win count. Store the numbers of
balanced-urn subsets with more than `a` wins, exactly `a` wins and any
number of wins. At row `h + 1` the first passing count is either `a + 1`
or `a + 2`, so it suffices to test `a + 1`. For a positive unsampled
population the updates from a valid row use exact integer divisions.
-/

@[expose] public section

namespace SameVerdict.Urn

variable {r h a x y : ℕ}

/-- Extend an h-subset by any unused ID above the boundary or a win on it. -/
theorem above_same (fit : h ≤ r + r) (le : a ≤ r) :
    ((2 * r - h) * tail r r h (a + 1) + (r - a) * mass r r h a) / (h + 1) =
      tail r r (h + 1) (a + 1) := by
  apply Nat.div_eq_of_eq_mul_right (by omega)
  have ex := extend r r h (a + 1)
  have win := extend_win r r h a
  have n := congrArg (· * tail r r h (a + 1)) (Nat.sub_add_cancel (by omega : h ≤ 2 * r))
  have b := congrArg (· * mass r r h a) (Nat.sub_add_cancel le)
  ring_nf at ex win n b ⊢
  omega

/-- If both new IDs are drawn, count old subsets by deleting a marked item. -/
theorem both (fit : h ≤ r + r) :
    (h * tail r r h (a + 1) + (h - a) * mass r r h a) / (2 * r + 1 - h) =
      if h = 0 then 0 else tail r r (h - 1) a := by
  cases h with
  | zero => simp
  | succ h =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right, Nat.add_sub_cancel]
    apply Nat.div_eq_of_eq_mul_right (by omega)
    have ex := delete r r h a
    have n := congrArg (· * tail r r h a) (Nat.sub_add_cancel (by omega : h ≤ 2 * r))
    ring_nf at ex n ⊢
    omega

theorem above_grow (fit : h ≤ r + r) :
    tail r r (h + 1) (a + 1) + (2 * tail r r h (a + 1) + mass r r h a) +
      (h * tail r r h (a + 1) + (h - a) * mass r r h a) / (2 * r + 1 - h) =
      tail (r + 1) (r + 1) (h + 1) (a + 1) := by
  rw [both fit, add_loss, add_win, tail_split r r h a]
  cases h with
  | zero =>
    simp only [tail_empty (Nat.zero_lt_succ a), ↓reduceIte]
    have := tail_split r r 0 a
    simp only [tail_empty (Nat.zero_lt_succ a)] at this
    omega
  | succ h =>
    rw [add_win (h := h)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    omega

theorem total_same (r h : ℕ) :
    ((2 * r).choose h * (2 * r - h)) / (h + 1) = (2 * r).choose (h + 1) :=
  Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq _ _).symm

theorem total_grow (fit : h ≤ 2 * r) :
    ((2 * r).choose h * (2 * r + 2) * (2 * r + 1)) / ((h + 1) * (2 * r + 1 - h)) =
      (2 * (r + 1)).choose (h + 1) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (by omega))
  rw [show 2 * (r + 1) = 2 * r + 2 by omega]
  calc
    _ = (2 * r + 2) * ((2 * r).choose h * (2 * r + 1)) := by ring
    _ = _ := by
      rw [Nat.choose_mul_succ_eq, ← Nat.mul_assoc, Nat.add_one_mul_choose_eq]
      ring

theorem boundary_same (r x y : ℕ) :
    (r.choose x * r.choose y * (r - x)) / (x + 1) =
      r.choose (x + 1) * r.choose y := by
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [Nat.mul_right_comm (r.choose x), ← Nat.choose_succ_right_eq]
  ring

theorem boundary_grow (le : y ≤ r) :
    (r.choose x * r.choose y * (r + 1)^2) / ((x + 1) * (r + 1 - y)) =
      (r + 1).choose (x + 1) * (r + 1).choose y := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (by omega))
  calc
    _ = ((r + 1) * r.choose x) * (r.choose y * (r + 1)) := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq, Nat.choose_mul_succ_eq]; ring

end SameVerdict.Urn

namespace SameVerdict.Level

open Urn

/-- Last failing win count, subsets above it, at it, and in total. -/
structure Row where
  /-- Largest win count that still fails the test. -/
  a : ℕ
  /-- Subsets with strictly more than a wins in the balanced urn. -/
  above : ℕ
  /-- Subsets with exactly a wins in the same urn. -/
  boundary : ℕ
  /-- All subsets of the current sample size in that urn. -/
  total : ℕ

variable (α : Level) {u h a r : ℕ}

/-- The counts of the mathematical reference test. -/
def row (u h : ℕ) : Row :=
  let r := (h + u) / 2
  let a := α.critical u h - 1
  ⟨a, tail r r h (a + 1), mass r r h a, (2 * r).choose h⟩

/-- Count subsets of size `h + 1` with at least `v.a + 1` wins, and all
subsets of that size. The next balanced urn grows exactly when `h + u` is odd. -/
def Row.candidate (v : Row) (u h : ℕ) : ℕ × ℕ :=
  let r := (h + u) / 2
  let d := ((2 * r - h) * v.above + (r - v.a) * v.boundary) / (h + 1)
  if (h + u) % 2 = 1 then
    let both := (h * v.above + (h - v.a) * v.boundary) / u
    (d + (2 * v.above + v.boundary) + both,
      v.total * (2 * r + 2) * (2 * r + 1) / ((h + 1) * u))
  else (d, v.total * (2 * r - h) / (h + 1))

/-- New boundary mass after increasing one of the two sign counts by one. -/
def Row.move (v : Row) (u h x y : ℕ) : ℕ :=
  let r := (h + u) / 2
  if (h + u) % 2 = 1 then
    v.boundary * (r + 1)^2 / ((x + 1) * (r + 1 - y))
  else v.boundary * (r - x) / (x + 1)

/-- One update of the Python calibration recurrence, using integer arithmetic. -/
def advance (u h : ℕ) (v : Row) : Row :=
  let (above, total) := v.candidate u h
  let a := v.a
  let b := h - a
  if b ≤ a ∧ α.den * above ≤ α.num * total then
    ⟨a, above, v.move u h b a, total⟩
  else
    let boundary := v.move u h a b
    ⟨a + 1, above - boundary, boundary, total⟩

/-- An executable reference with one update per row. -/
def calibrate (u : ℕ) : ℕ → Row
  | 0 => ⟨0, 0, 1, 1⟩
  | h + 1 => α.advance u h (calibrate u h)

theorem boundary_bounds (pos : 0 < u) :
    let a := α.critical u h - 1
    let r := (h + u) / 2
    a ≤ h ∧ a ≤ r ∧ h - a ≤ r := by
  have lower := α.strict_majority (α.critical_valid u h)
  have upper := α.critical_bound u h
  have fit : α.critical u h ≤ (h + u) / 2 + 1 := by
    rw [critical_le_iff, valid_iff]
    exact ⟨by omega, α.no_wins (by omega)⟩
  dsimp only
  omega

theorem candidate_eq (pos : 0 < u) (h : ℕ) :
    let R := (h + 1 + u) / 2
    (α.row u h).candidate u h =
      (tail R R (h + 1) (α.critical u h - 1 + 1), (2 * R).choose (h + 1)) := by
  let r := (h + u) / 2
  have bounds := α.boundary_bounds (h := h) pos
  have fit : h ≤ r + r := by omega
  dsimp only [Row.candidate, row]
  rw [above_same fit bounds.2.1]
  split
  · have size : u = 2 * r + 1 - h := by omega
    rw [show (h + 1 + u) / 2 = r + 1 by omega]
    have bothEq : ∀ z : ℕ, z / u = z / (2 * r + 1 - h) := fun z => congrArg (z / ·) size
    have denEq : ∀ z : ℕ, z / ((h + 1) * u) = z / ((h + 1) * (2 * r + 1 - h)) :=
      fun z => congrArg (fun d => z / ((h + 1) * d)) size
    rw [bothEq, denEq]
    exact Prod.ext (above_grow fit) (total_grow (by omega))
  · rw [show (h + 1 + u) / 2 = r by omega]
    exact Prod.ext rfl (total_same _ _)

theorem move_eq {x y : ℕ} (v : Row) (base : v.boundary = r.choose x * r.choose y)
    (hr : r = (h + u) / 2) (le : y ≤ r) :
    let R := (h + 1 + u) / 2
    v.move u h x y = R.choose (x + 1) * R.choose y := by
  simp only [Row.move, ← hr, base]
  split
  · rw [show (h + 1 + u) / 2 = r + 1 by omega]
    exact boundary_grow le
  · rw [show (h + 1 + u) / 2 = r by omega]
    exact boundary_same _ _ _

/-- The one comparison selects exactly the first passing win count. -/
theorem advance_row (pos : 0 < u) (h : ℕ) :
    α.advance u h (α.row u h) = α.row u (h + 1) := by
  let a := α.critical u h - 1
  let b := h - a
  let r := (h + u) / 2
  let R := (h + 1 + u) / 2
  have old : α.critical u h = a + 1 := by
    have := α.strict_majority (α.critical_valid u h)
    omega
  obtain ⟨fit, ha, hb⟩ := α.boundary_bounds (h := h) pos
  have base : (α.row u h).boundary = r.choose a * r.choose b :=
    ite_eq_left fit
  have slope : a + 1 ≤ α.critical u (h + 1) ∧ α.critical u (h + 1) ≤ a + 2 := by
    have step := (α.rule u).slope h
    change α.critical u h ≤ α.critical u (h + 1) ∧
      α.critical u (h + 1) ≤ α.critical u h + 1 at step
    omega
  have test : α.critical u (h + 1) ≤ a + 1 ↔
      b ≤ a ∧ α.den * tail R R (h + 1) (a + 1) ≤ α.num * (2 * R).choose (h + 1) := by
    rw [critical_le_iff, valid_iff, Pass, two_mul R]
    exact and_congr (by omega) Iff.rfl
  unfold advance
  rw [α.candidate_eq pos h]
  dsimp only
  rw [show (α.row u h).a = a from rfl]
  split
  · rename_i good
    have eq := Nat.le_antisymm (test.mpr good) slope.1
    have next := move_eq _ (base.trans (Nat.mul_comm _ _)) rfl ha
    simp only [row, eq, Nat.add_sub_cancel, mass, ite_eq_left (show a ≤ h + 1 by omega)]
    rw [show h + 1 - a = b + 1 by omega, Nat.mul_comm (R.choose a)]
    exact congrArg (fun z => Row.mk a _ z _) next
  · rename_i bad
    have eq : α.critical u (h + 1) = a + 2 := by
      have := mt test.mp bad
      omega
    have next := move_eq _ base rfl hb
    have eqB : (α.row u h).move u h a b = mass R R (h + 1) (a + 1) := by
      rw [next, mass, ite_eq_left (show a + 1 ≤ h + 1 by omega), Nat.add_sub_add_right]
    change Row.mk (a + 1) (_ - (α.row u h).move u h a b) ((α.row u h).move u h a b) _ = _
    rw [eqB, tail_split]
    rw [Nat.add_sub_cancel_left]
    simp only [row, eq, show a + 2 - 1 = a + 1 by omega]
    rfl

theorem calibrate_eq (pos : 0 < u) (h : ℕ) : α.calibrate u h = α.row u h := by
  induction h with
  | zero =>
    simp [calibrate, row, critical_zero, mass, tail_empty (by decide : 0 < 1)]
  | succ h ih => rw [calibrate, ih, advance_row α pos]

/-- Every output of the integer recurrence is the least valid cutoff. -/
theorem calibrated_cutoff (pos : 0 < u) (h : ℕ) :
    (α.calibrate u h).a + 1 = α.critical u h := by
  have := α.strict_majority (α.critical_valid u h)
  simp only [calibrate_eq α pos, row]
  omega

end SameVerdict.Level
