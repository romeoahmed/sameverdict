module

public import SameVerdict.Sign.Shift
public import SameVerdict.Sign.Test

/-!
# How far above half can the first passing count lie?

In a balanced urn the two sides of the second moment are equal. Counting
one marked win and one marked loss gives the finite population correction.
-/

@[expose] public section

namespace SameVerdict.Urn

open Finset

/-- Total number of ways to mark one selected win and one selected loss. -/
private def pairs (r h : ℕ) :=
  ∑ i ∈ range (h + 1), i * (h - i) * mass r r h i

private theorem pairs_eq (r h : ℕ) :
    pairs (r + 1) (h + 2) = (r + 1) ^ 2 * (r + r).choose h := by
  rw [pairs, sum_range_succ', sum_range_succ, ← tail_zero, tail, Nat.Ico_zero_eq_range, mul_sum]
  simp only [Nat.sub_self, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  have le := mem_range_succ_iff.mp hi
  simp only [mass, ite_eq_left le, ite_eq_left (by omega : i + 1 ≤ h + 2),
    show h + 2 - (i + 1) = h - i + 1 by omega]
  calc
    _ = ((r + 1).choose (i + 1) * (i + 1)) *
        ((r + 1).choose (h - i + 1) * (h - i + 1)) := by ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq]; ring

/-- Unnormalized second moment above the center, with doubled deviations. -/
def halfMoment (r h : ℕ) :=
  ∑ i ∈ range (h + 1), (2 * i - h) ^ 2 * mass r r h i

private theorem decompose (r h : ℕ) :
    2 * halfMoment r h + 4 * pairs r h = h ^ 2 * (r + r).choose h := by
  let f i := (2 * i - h) ^ 2 * mass r r h i
  have flip := sum_range_reflect f (h + 1)
  change ∑ i ∈ range (h + 1), f (h - i) = _ at flip
  rw [halfMoment, two_mul]
  nth_rw 1 [← flip]
  rw [pairs, ← tail_zero, tail, Nat.Ico_zero_eq_range,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := mem_range_succ_iff.mp hi
  have symm : mass r r h (h - i) = mass r r h i := by
    simp [mass, le, Nat.sub_sub_self le, mul_comm]
  have id : (2 * (h - i) - h) ^ 2 + (2 * i - h) ^ 2 + 4 * (i * (h - i)) = h ^ 2 := by
    rcases le_total h (2 * i) with large | small
    · rw [Nat.sub_eq_zero_of_le (show 2 * (h - i) ≤ h by omega)]
      zify [le, large]
      ring
    · rw [Nat.sub_eq_zero_of_le small]
      zify [le, show h ≤ 2 * (h - i) by omega]
      ring
  unfold f
  rw [symm, ← add_mul, ← mul_assoc, ← add_mul, id]

/-- Exact second moment, with the finite population correction on the left. -/
theorem moment (r h : ℕ) :
    2 * halfMoment (r + 1) (h + 2) + (r + r + 2) * (r + r).choose h =
      (h + 2) * (r + 1 + (r + 1)).choose (h + 2) := by
  have eq := decompose (r + 1) (h + 2)
  rw [pairs_eq] at eq
  linarith only [eq, shift_total r r h]

/-- One-sided second-moment bound, with denominators cleared. -/
theorem spread (r h a : ℕ) :
    2 * (2 * a - h) ^ 2 * tail r r h a ≤ h * (r + r).choose h := by
  by_cases fit : h ≤ r + r
  case neg =>
    have zero := tail_le r r h a
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fit)] at zero
    simp [Nat.eq_zero_of_le_zero zero]
  have bound : 2 * halfMoment r h ≤ h * (r + r).choose h := by
    match r, h with
    | _, 0 | _, 1 => simp [halfMoment, sum_range_succ, mass, two_mul]
    | 0, h + 2 => omega
    | r + 1, h + 2 => exact (Nat.le_add_right _ _).trans_eq (moment r h)
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_left 2 ?_) bound
  rw [tail, mul_sum]
  have sub : Ico a (h + 1) ⊆ range (h + 1) := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro i hi
  have := (mem_Ico.mp hi).1
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)

end SameVerdict.Urn

namespace SameVerdict.Level

open Urn

variable (α : Level) {a u h : ℕ}

/-- Above half, a failing count lies in a central band. -/
private theorem central (fails : ¬α.Valid u h a) :
    2 * α.num * (2 * a - h) ^ 2 ≤ α.den * h := by
  by_cases high : h < 2 * a
  · let r := (h + u) / 2
    have fail : α.num * (r + r).choose h < α.den * tail r r h a :=
      Nat.lt_of_not_ge fun pass => fails (α.valid_iff.mpr ⟨high, pass⟩)
    have count : 0 < (r + r).choose h :=
      Nat.lt_of_not_ge fun no => by
        have zero := Nat.eq_zero_of_le_zero ((tail_le r r h a).trans no)
        simp [zero] at fail
    apply Nat.le_of_mul_le_mul_right _ count
    calc
      _ = 2 * (2 * a - h) ^ 2 * (α.num * (r + r).choose h) := by ring
      _ ≤ 2 * (2 * a - h) ^ 2 * (α.den * tail r r h a) := Nat.mul_le_mul_left _ fail.le
      _ = α.den * (2 * (2 * a - h) ^ 2 * tail r r h a) := by ring
      _ ≤ α.den * (h * (r + r).choose h) := Nat.mul_le_mul_left _ (spread _ _ _)
      _ = _ := by ring
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt high)]

/-- A strict integer upper bound on √(4 + 1/(2α)). -/
def widthFactor : ℕ := ((α.den + 8 * α.num) / (2 * α.num)).sqrt + 1

/-- A global square-root bound uniform in the number of unsampled items. -/
theorem width (pos : 0 < α.num) (u h : ℕ) :
    (2 * α.critical u h - h) ^ 2 ≤ α.widthFactor ^ 2 * (h + 1) := by
  have scale : α.den + 8 * α.num < α.widthFactor ^ 2 * (2 * α.num) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_sqrt' _)
  by_cases zero : h = 0
  · subst h
    simp only [critical_zero, mul_one, Nat.sub_zero, Nat.zero_add]
    exact Nat.le_of_mul_le_mul_right (by linarith) (show 0 < 2 * α.num by omega)
  let a := α.critical u h - 1
  let y := 2 * a - h
  have high := α.strict_majority (α.critical_valid u h)
  have near : 2 * α.num * y ^ 2 ≤ α.den * h := α.central (u := u) (h := h) (a := a) (by
    rw [← critical_le_iff]
    unfold a
    omega)
  refine le_trans (Nat.pow_le_pow_left (show 2 * α.critical u h - h ≤ y + 2 by
    unfold y a; omega) 2) ?_
  have sq : h * (y + 2) ^ 2 ≤ (h + 1) * (y ^ 2 + 4 * h) := by
    zify
    linarith only [sq_nonneg ((y : ℤ) - 2 * h)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 2 * α.num by omega)
    (Nat.pos_of_ne_zero zero))
  linarith only [Nat.mul_le_mul_left (2 * α.num) sq, Nat.mul_le_mul_left (h + 1) near,
    Nat.mul_le_mul_left (h * (h + 1)) scale.le]

/-- For `h ≥ k`, the distance above the shifted center has scale
`√(h - k + 1)`. The margin does not enter the constant. -/
theorem margin_width (pos : 0 < α.num) (u : ℕ) {k : ℕ} (le : k ≤ h) :
    (2 * α.critical u h k - h - k) ^ 2 ≤ α.widthFactor ^ 2 * (h - k + 1) := by
  have bound := α.critical_add_margin u (h - k) k
  rw [Nat.sub_add_cancel le] at bound
  exact le_trans (Nat.pow_le_pow_left (by omega) 2) (α.width pos u (h - k))

end SameVerdict.Level
