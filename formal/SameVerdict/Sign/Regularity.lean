module

public import SameVerdict.Sign.Spread
public import SameVerdict.Rounds.Gaps

/-!
# A square-root modulus for the exact finite sign test

On each parity the centered cutoff is nondecreasing. A block of order
√h consecutive shifts moves it by at most one atom. Cover a short interval
by such blocks, and use the global bound directly for a long interval.
-/

@[expose] public section

namespace SameVerdict.Level

open Real

variable (α : Level) {h k u j B n : ℕ}

private theorem one_block (pos : 0 < α.num)
    (small : k ≤ 1 ∨ (2 * α.widthFactor * k) ^ 2 ≤ h + 1) :
    α.critical u (h + 2 * k) ≤ α.critical u h + k + 1 := by
  rcases small with unit | fit
  · have := (α.rule u).bounds (show h ≤ h + 2 * k by omega)
    simp only [rule] at this
    omega
  apply α.critical_short
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  calc
    _ ≤ (2 * k) ^ 2 * (α.widthFactor ^ 2 * (h + 1)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (α.width pos u h)
    _ = (2 * α.widthFactor * k) ^ 2 * (h + 1) := by ring
    _ ≤ _ := by rw [sq (h + 1)]; exact Nat.mul_le_mul_right _ fit

private theorem blocks (pos : 0 < α.num)
    (small : B = 1 ∨ (2 * α.widthFactor * B) ^ 2 ≤ h + 1) (cover : k ≤ n * B) :
    α.critical u (h + 2 * k) ≤ α.critical u h + k + n := by
  induction n generalizing h k with
  | zero => simp only [zero_mul] at cover; simp [Nat.eq_zero_of_le_zero cover]
  | succ n ih =>
    let i := min B k
    have le : i ≤ B := min_le_left _ _
    have step : α.critical u (h + 2 * i) ≤ α.critical u h + i + 1 :=
      α.one_block pos (small.imp (by omega) (fun fit =>
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) _).trans fit))
    have sub := ih (h := h + 2 * i) (k := k - i) (small.imp_right (by omega)) (by
      rw [Nat.succ_mul] at cover
      unfold i
      omega)
    dsimp only [i] at *
    rw [show h + 2 * min B k + 2 * (k - min B k) = h + 2 * k by omega] at sub
    omega

private theorem even_upper (pos : 0 < α.num) (u h k : ℕ) :
    α.critical u (h + 2 * k) ≤ α.critical u h + k + 4 * α.widthFactor * (k.sqrt + 1) := by
  by_cases short : k ≤ h
  · let B := k.sqrt / (4 * α.widthFactor) + 1
    have size : k.sqrt + 1 ≤ 4 * α.widthFactor * B :=
      Nat.lt_mul_div_succ _ (by unfold widthFactor; omega)
    have le : 4 * α.widthFactor * (B - 1) ≤ k.sqrt := Nat.mul_div_le _ _
    apply α.blocks (B := B) pos
    · by_cases one : B = 1
      · exact Or.inl one
      have two : 2 * α.widthFactor * B ≤ k.sqrt := calc
        _ ≤ 2 * α.widthFactor * (2 * (B - 1)) := Nat.mul_le_mul_left _ (by unfold B at *; omega)
        _ = 4 * α.widthFactor * (B - 1) := by ring
        _ ≤ _ := le
      exact Or.inr ((Nat.pow_le_pow_left two 2).trans ((Nat.sqrt_le' k).trans (by omega)))
    · calc
        _ ≤ (k.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' k).le
        _ ≤ 4 * α.widthFactor * B * (k.sqrt + 1) := by rw [sq]; exact Nat.mul_le_mul_right _ size
        _ = _ := by ring
  have wide : 2 * α.critical u (h + 2 * k) - (h + 2 * k) ≤ 2 * α.widthFactor * (k.sqrt + 1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    refine (α.width pos u (h + 2 * k)).trans ?_
    calc
      _ ≤ α.widthFactor ^ 2 * (4 * (k.sqrt + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (by have hlt : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' k; omega)
      _ = _ := by ring
  have := α.strict_majority (α.critical_valid u h)
  rw [mul_assoc] at wide
  rw [mul_assoc 4]
  omega

private theorem even_lower (u h k : ℕ) :
    α.critical u h + k ≤ α.critical u (h + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show h + 2 * (k + 1) = h + 2 * k + 2 by omega]
    exact (Nat.add_le_add_right ih 1).trans (α.critical_shift u _)

/-- One constant works at every panel and population size. Its purpose is
uniformity in the logarithmic theorem, not numerical calibration. -/
def modulus : ℕ := 8 * α.widthFactor + 1

theorem local_bound (pos : 0 < α.num) (u h j : ℕ) :
    |(α.critical u (h + j) : ℝ) - α.critical u h - j / 2| ≤ α.modulus * √j := by
  by_cases zero : j = 0
  · simp [zero]
  let k := j / 2
  have high := α.even_upper pos u h k
  have low := α.even_lower u h k
  have near : h + 2 * k ≤ h + j ∧ h + j ≤ h + 2 * k + 1 := by unfold k; omega
  have gap := (α.rule u).bounds near.1
  simp only [rule] at gap
  have bottom : j ≤ 2 * (α.critical u (h + j) - α.critical u h) + 1 := by omega
  have top : 2 * (α.critical u (h + j) - α.critical u h) ≤
      j + 2 * (4 * α.widthFactor * (k.sqrt + 1) + 1) := by omega
  have base : 1 ≤ √(j : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Nat.pos_of_ne_zero zero
  have sq : (k.sqrt : ℝ) ≤ √(j : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (Nat.sqrt_le' k).trans (Nat.div_le_self j 2)
  have lift := mul_le_mul_of_nonneg_left (add_le_add sq base)
    (Nat.cast_nonneg (α := ℝ) α.widthFactor)
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) α.widthFactor) (Real.sqrt_nonneg (j : ℝ))
  have le : α.critical u h ≤ α.critical u (h + j) := by omega
  have lhs := Nat.cast_le (α := ℝ) |>.mpr bottom
  have rhs := Nat.cast_le (α := ℝ) |>.mpr top
  rw [modulus, abs_le]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub le] at lhs rhs ⊢
  constructor <;> linarith only [lhs, rhs, base, lift, nn]

/-- This discharges the tie hypothesis in the logarithmic round theorem
for the actual sign-test cutoff, at any fixed positive level. -/
theorem regular (pos : 0 < α.num) (u : ℕ) {m : ℕ} (x : Panel m) :
    (α.rule u).Regular x (1 / 2) α.modulus := by
  intro i j le fit
  have jm : j ≤ m := by
    simpa [x.property] using fit.trans List.count_le_length
  have localBound := α.local_bound pos u (m - j) (j - i)
  rw [show m - j + (j - i) = m - i by omega, Nat.cast_sub le] at localBound
  simp only [Cutoff.offset, rule]
  rw [← abs_neg, Nat.cast_sub le]
  convert localBound using 2
  ring

end SameVerdict.Level
