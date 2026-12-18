module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hoeffding's lemma for a finite sum

A centered row of width one has moment bound `exp (t² / 8)`. The usual
second derivative of the log moment is a tilted variance. Here a finite
difference does the same job. On a mesh of width `h` the exponential
weights change by factors in `[a, a exp h]`. A single secant inequality
bounds the second difference uniformly, even far from the origin.
-/

public section

noncomputable section

namespace SameVerdict

open Finset Filter Real Topology

variable {ι : Type} {I : Finset ι} {X : ι → ℝ} {h t l : ℝ}

private def moment (I : Finset ι) (X : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ I, exp (t * X i)

private theorem moment_pos (ne : I.Nonempty) (X : ι → ℝ) (t : ℝ) :
    0 < moment I X t := sum_pos (fun _ _ => exp_pos _) ne

/-- For successive moments `A,B,C` the secant gives
`C + a² exp(h) A ≤ a (1 + exp h) B`. Complete the square to remove `a`. -/
private theorem moment_step (width : ∀ i ∈ I, X i ∈ Set.Icc l (l + 1)) (hh : 0 ≤ h) (t : ℝ) :
    4 * exp h * (moment I X (t + h + h) * moment I X t) ≤
      (1 + exp h) ^ 2 * moment I X (t + h) ^ 2 := by
  let a := exp (h * l)
  have bound : moment I X (t + h + h) + a ^ 2 * exp h * moment I X t ≤
      a * (1 + exp h) * moment I X (t + h) := by
    unfold moment
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo, up⟩ := width i hi
    have low : a ≤ exp (h * X i) := exp_monotone (by gcongr)
    have high : exp (h * X i) ≤ a * exp h := by
      rw [← exp_add]
      exact exp_monotone (by nlinarith)
    rw [add_mul, exp_add, add_mul, exp_add]
    linarith only [mul_nonneg (exp_pos (t * X i)).le
      (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high))]
  have nn : 0 ≤ moment I X t := sum_nonneg fun _ _ => (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 4 * exp h * moment I X t),
    sq_nonneg (2 * a * exp h * moment I X t - (1 + exp h) * moment I X (t + h))]

private theorem log_step (ne : I.Nonempty) (width : ∀ i ∈ I, X i ∈ Set.Icc l (l + 1))
    (hh : 0 ≤ h) (small : h ≤ 1) (t : ℝ) :
    log (moment I X (t + h + h)) - log (moment I X (t + h)) ≤
      log (moment I X (t + h)) - log (moment I X t) + (h * (1 + h)) ^ 2 / 4 := by
  have le : (exp h - 1) ^ 2 ≤ (h * (1 + h)) ^ 2 := by
    have rem := (abs_le.mp (abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hh]))).2
    exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hh)) (by linarith) _
  have factor : (1 + exp h) ^ 2 ≤ 4 * exp h * exp ((h * (1 + h)) ^ 2 / 4) := by
    have step := add_one_le_exp ((h * (1 + h)) ^ 2 / 4)
    linarith only [le, mul_le_mul_of_nonneg_left step (exp_pos h).le,
      mul_le_mul_of_nonneg_right (one_le_exp hh) (sq_nonneg (h * (1 + h)))]
  have cmp := (moment_step width hh t).trans
    (mul_le_mul_of_nonneg_right factor (sq_nonneg _))
  rw [mul_assoc (4 * exp h)] at cmp
  have pos := moment_pos ne X
  have logCmp := log_le_log (mul_pos (pos _) (pos _))
    (le_of_mul_le_mul_left cmp (by positivity))
  rw [log_mul (pos _).ne' (pos _).ne', log_mul (exp_pos _).ne' (pow_ne_zero _ (pos _).ne'),
    log_exp, log_pow] at logCmp
  push_cast at logCmp
  linarith

/-- Centering any row of width one puts all values in the unit ball. -/
theorem abs_le_one_of_centered (center : ∑ i ∈ I, X i = 0)
    (width : ∀ i ∈ I, X i ∈ Set.Icc l (l + 1)) {i : ι} (hi : i ∈ I) :
    |X i| ≤ 1 := by
  have pos : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  have lo := sum_le_sum (s := I) fun j hj => (width j hj).1
  have up := sum_le_sum (s := I) fun j hj => (width j hj).2
  rw [center, sum_const, nsmul_eq_mul] at lo up
  obtain ⟨left, right⟩ := width i hi
  rw [abs_le]
  constructor <;> nlinarith

private theorem on_mesh (ne : I.Nonempty) (center : ∑ i ∈ I, X i = 0)
    (width : ∀ i ∈ I, X i ∈ Set.Icc l (l + 1))
    (hh : 0 ≤ h) (small : h ≤ 1) (n : ℕ) :
    log (moment I X (n * h)) ≤ log I.card + n * h ^ 2 + (n * h * (1 + h)) ^ 2 / 8 := by
  let L := fun t => log (moment I X t)
  have start : L h - L 0 ≤ h ^ 2 := by
    have cmp : moment I X h ≤ exp (h ^ 2) * moment I X 0 := by
      unfold moment
      have zero : ∑ i ∈ I, h * X i = 0 := by rw [← mul_sum, center, mul_zero]
      rw [mul_sum, ← add_zero (∑ i ∈ I, exp (h ^ 2) * exp (0 * X i)), ← zero, ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have le : |h * X i| ≤ h := by
        rw [abs_mul, abs_of_nonneg hh]
        exact mul_le_of_le_one_right hh (abs_le_one_of_centered center width hi)
      have rem := (abs_le.mp (abs_exp_sub_one_sub_id_le (le.trans small))).2
      rw [zero, zero_mul, exp_zero, mul_one]
      linarith [sq_le_sq' (abs_le.mp le).1 (abs_le.mp le).2, add_one_le_exp (h ^ 2)]
    have logCmp := log_le_log (moment_pos ne _ _) cmp
    rw [log_mul (exp_pos _).ne' (moment_pos ne _ _).ne', log_exp] at logCmp
    unfold L
    linarith
  have inc (i : ℕ) : L (i * h + h) - L (i * h) ≤ h ^ 2 + i * (h * (1 + h)) ^ 2 / 4 := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [Nat.cast_add_one, add_mul, one_mul]
      unfold L at *
      linarith only [ih, log_step ne width hh small (i * h)]
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    have diff := inc n
    unfold L at diff
    rw [Nat.cast_add_one, add_mul, one_mul]
    linarith only [ih, diff, sq_nonneg (h * (1 + h))]

/-- Finite Hoeffding lemma for any centered list of scores spanning at
most one unit. An empty row is allowed. -/
theorem hoeffding (center : ∑ i ∈ I, X i = 0)
    (width : ∀ i ∈ I, X i ∈ Set.Icc l (l + 1)) (ht : 0 ≤ t) :
    ∑ i ∈ I, exp (t * X i) ≤ I.card * exp (t ^ 2 / 8) := by
  rcases I.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  have pos : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr ne
  change moment I X t ≤ _
  rw [← log_le_log_iff (moment_pos ne X t) (by positivity), log_mul pos.ne' (exp_pos _).ne',
    log_exp]
  have lim : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have continuous : Continuous (fun h : ℝ => log I.card + t * h + (t * (1 + h)) ^ 2 / 8) := by
    fun_prop
  have limit := (continuous.tendsto 0).comp lim
  simp only [Function.comp_def, mul_zero, add_zero, mul_one] at limit
  apply ge_of_tendsto limit
  filter_upwards [eventually_gt_atTop 0, lim.eventually_lt_const zero_lt_one] with n hn small
  have H := on_mesh ne center width (by positivity : 0 ≤ t / n) small.le n
  rw [show (n : ℝ) * (t / n) = t by field_simp, sq, ← mul_assoc (n : ℝ),
    show (n : ℝ) * (t / n) = t by field_simp] at H
  exact H

end SameVerdict
