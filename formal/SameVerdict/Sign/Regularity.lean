module

public import SameVerdict.Rounds.Gaps
public import SameVerdict.Sign.Drift
public import SameVerdict.Sign.Spread

/-!
# A uniform square-root bound on tie credit

On rows at or above the margin, the centered threshold is nondecreasing
on each parity. When the starting row is far from the margin, split the
interval into short blocks. Near the margin, the global width suffices.
The resulting constant depends only on the level.
-/

@[expose] public section

namespace SameVerdict.Level

open Real

variable (α : Level) {h k u j B n : ℕ}

/-- A block of `2j` additional draws raises the centered threshold by
at most one win if it is short relative to the first row. -/
private theorem one_block (pos : 0 < α.num) (le : k ≤ h)
    (small : j ≤ 1 ∨ (10 * α.widthFactor * j) ^ 2 ≤ h - k + 1) :
    α.critical u (h + 2 * j) k ≤ α.critical u h k + j + 1 := by
  rcases small with unit | fit
  · have := (α.rule u k).bounds (show h ≤ h + 2 * j by omega)
    simp only [rule] at this
    omega
  apply α.critical_short le
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  calc
    _ ≤ (10 * j) ^ 2 * (α.widthFactor ^ 2 * (h - k + 1)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (α.margin_width pos u le)
    _ = (10 * α.widthFactor * j) ^ 2 * (h - k + 1) := by ring
    _ ≤ _ := by rw [sq (h - k + 1)]; exact Nat.mul_le_mul_right _ fit

private theorem blocks (pos : 0 < α.num) (le : k ≤ h)
    (small : B = 1 ∨ (10 * α.widthFactor * B) ^ 2 ≤ h - k + 1) (cover : j ≤ n * B) :
    α.critical u (h + 2 * j) k ≤ α.critical u h k + j + n := by
  induction n generalizing h j with
  | zero => simp only [zero_mul] at cover; simp [Nat.eq_zero_of_le_zero cover]
  | succ n ih =>
    let i := min B j
    have len : i ≤ B := min_le_left _ _
    have step : α.critical u (h + 2 * i) k ≤ α.critical u h k + i + 1 :=
      α.one_block pos le (small.imp (by omega) (fun fit =>
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ len) _).trans fit))
    have sub := ih (h := h + 2 * i) (j := j - i) (by omega) (small.imp_right (by omega)) (by
      rw [Nat.succ_mul] at cover
      unfold i
      omega)
    rw [show h + 2 * i + 2 * (j - i) = h + 2 * j by unfold i; omega] at sub
    unfold i at *
    omega

private theorem even_upper (pos : 0 < α.num) (le : k ≤ h) (u j : ℕ) :
    α.critical u (h + 2 * j) k ≤ α.critical u h k + j + 4 * α.widthFactor * (j.sqrt + 1) := by
  by_cases short : (5 * (j.sqrt + 1)) ^ 2 ≤ h - k + 1
  · let B := j.sqrt / (4 * α.widthFactor) + 1
    have size : j.sqrt + 1 ≤ 4 * α.widthFactor * B :=
      Nat.lt_mul_div_succ _ (by unfold widthFactor; omega)
    have len : 4 * α.widthFactor * (B - 1) ≤ j.sqrt := Nat.mul_div_le _ _
    apply α.blocks (B := B) pos le
    · by_cases one : B = 1
      · exact Or.inl one
      have two : 10 * α.widthFactor * B ≤ 5 * (j.sqrt + 1) := calc
        _ ≤ 10 * α.widthFactor * (2 * (B - 1)) := Nat.mul_le_mul_left _ (by unfold B at *; omega)
        _ = 5 * (4 * α.widthFactor * (B - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      exact Or.inr ((Nat.pow_le_pow_left two 2).trans short)
    · calc
        _ ≤ (j.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' j).le
        _ ≤ 4 * α.widthFactor * B * (j.sqrt + 1) := by rw [sq]; exact Nat.mul_le_mul_right _ size
        _ = _ := by ring
  have wide : 2 * α.critical u (h + 2 * j) k - (h + 2 * j) - k ≤
      6 * α.widthFactor * (j.sqrt + 1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    refine (α.margin_width pos u (show k ≤ h + 2 * j by omega)).trans ?_
    calc
      _ ≤ α.widthFactor ^ 2 * (36 * (j.sqrt + 1) ^ 2) := by
        apply Nat.mul_le_mul_left
        rw [mul_pow] at short
        have : j < (j.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' j
        omega
      _ = _ := by ring
  have := α.exceeds_margin (α.critical_valid u h k)
  rw [mul_assoc] at wide
  rw [mul_assoc 4]
  omega

private theorem even_lower (u h k j : ℕ) :
    α.critical u h k + j ≤ α.critical u (h + 2 * j) k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show h + 2 * (j + 1) = h + 2 * j + 2 by omega]
    exact (Nat.add_le_add_right ih 1).trans (α.critical_shift u _ k)

/-- Uniform over margins, panel sizes and unsampled populations. -/
def modulus : ℕ := 6 * α.widthFactor + 1

/-- On every interval above the margin, tie credit differs from half
the number of ties by at most a level-dependent multiple of its square root. -/
theorem local_bound (pos : 0 < α.num) (u j : ℕ) (le : k ≤ h) :
    |(α.critical u (h + j) k : ℝ) - α.critical u h k - j / 2| ≤ α.modulus * √j := by
  by_cases zero : j = 0
  · simp [zero]
  let i := j / 2
  have high := α.even_upper pos le u i
  have low := α.even_lower u h k i
  have near : h + 2 * i ≤ h + j ∧ h + j ≤ h + 2 * i + 1 := by unfold i; omega
  have gap := (α.rule u k).bounds near.1
  simp only [rule] at gap
  have bottom : j ≤ 2 * (α.critical u (h + j) k - α.critical u h k) + 1 := by omega
  have top : 2 * (α.critical u (h + j) k - α.critical u h k) ≤
      j + 2 * (4 * α.widthFactor * (i.sqrt + 1) + 1) := by omega
  have base : 1 ≤ √(j : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Nat.pos_of_ne_zero zero
  have sq : 2 * ((i.sqrt : ℝ) + 1) ≤ 3 * √(j : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow 3, sq_sqrt (by positivity)]
    suffices (2 * (i.sqrt + 1)) ^ 2 ≤ 3 ^ 2 * j by exact_mod_cast this
    have := Nat.sqrt_le' i
    nlinarith only [this, near.1, Nat.pos_of_ne_zero zero, Nat.sqrt_le_self i]
  have lift := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) α.widthFactor)
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) α.widthFactor) (Real.sqrt_nonneg (j : ℝ))
  have mono : α.critical u h k ≤ α.critical u (h + j) k := by omega
  have lhs := Nat.cast_le (α := ℝ) |>.mpr bottom
  have rhs := Nat.cast_le (α := ℝ) |>.mpr top
  rw [modulus, abs_le]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub mono]
    at lhs rhs ⊢
  constructor <;> linarith only [lhs, rhs, base, lift, nn]

/-- Rows with `h ≤ k` would require more wins than non-ties. As soon as
such a row is reached, retention is forced and interpolation stops. -/
theorem regular (pos : 0 < α.num) (u k : ℕ) {m : ℕ} (x : Panel m) :
    (α.rule u k).Regular x (1 / 2) α.modulus := by
  intro i j le fit possible
  have jm : j ≤ m := by simpa [x.property] using fit.trans List.count_le_length
  have := α.exceeds_margin (α.critical_valid u (m - j) k)
  simp only [rule] at possible
  have localBound := α.local_bound pos u (j - i) (show k ≤ m - j by omega)
  rw [show m - j + (j - i) = m - i by omega, Nat.cast_sub le] at localBound
  simp only [Cutoff.offset, rule]
  rw [← abs_neg, Nat.cast_sub le]
  convert localBound using 2
  ring

end SameVerdict.Level
