module

public import SameVerdict.Sign.Regularity
public import SameVerdict.Rounds.Mean

/-!
# Why the sign test has a base-two leading term

The only parameter fixed across populations is the positive test level.
The bound on the centered cutoff controls the change of logarithm base.
-/

@[expose] public section

noncomputable section

namespace SameVerdict.Level

open Real Finset

variable (α : Level) {m e u : ℕ}

theorem rate_gap (pos : 0 < α.num) (m u : ℕ) :
    (1 - 2 * (α.rule u).rate m) * √(m + (1 : ℝ)) ≤ α.widthFactor := by
  let d := (α.rule u).minimum m
  have hi := α.strict_majority (α.critical_valid u m)
  have fit := α.critical_bound u m
  have bound : (m + 1 - 2 * d) ^ 2 ≤ α.widthFactor ^ 2 * (m + 1) := by
    refine (Nat.pow_le_pow_left ?_ 2).trans (α.width pos u m)
    simp only [d, Cutoff.minimum_eq, rule]
    omega
  have nonneg : 2 * d ≤ m + 1 := by
    rw [show 2 * d = d * 2 by omega]
    simp only [d, Cutoff.minimum_eq]
    omega
  have realBound := (Nat.cast_le (α := ℝ)).mpr bound
  simp only [Nat.cast_pow, Nat.cast_sub nonneg, Nat.cast_mul, Nat.cast_add_one,
    Nat.cast_zero] at realBound
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow, sq_sqrt (by positivity), Cutoff.rate]
  change (1 - 2 * ((d : ℝ) / (m + 1))) ^ 2 * _ ≤ _
  field_simp
  linarith only [realBound]

/-- In particular the initial rate stays bounded away from zero for all
sufficiently large m, uniformly over the outside population u. -/
theorem rate_quarter (pos : 0 < α.num) (u : ℕ)
    (large : 4 * α.widthFactor ^ 2 ≤ m + 1) : 1 / 4 ≤ (α.rule u).rate m := by
  have le : 2 * (α.widthFactor : ℝ) ≤ √(m + (1 : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast large
  apply le_of_mul_le_mul_right _ (show 0 < √(m + (1 : ℝ)) by positivity)
  linarith only [α.rate_gap pos m u, le]

/-- The exact real center differs from log₂(m/(e+1)) by a bounded amount.
No limit interchange or Gaussian approximation is used. -/
theorem base_two (pos : 0 < α.num) (u : ℕ) (budget : e < m)
    (large : 4 * α.widthFactor ^ 2 ≤ m + 1) :
    let center := log ((m : ℝ) / (e + 1 : ℕ)) / log 2
    center ≤ (α.rule u).logRounds m e ∧
      (α.rule u).logRounds m e ≤ center + 16 * α.widthFactor := by
  let x := (m : ℝ) / (e + 1 : ℕ)
  let q := 1 - (α.rule u).rate m
  have qhalf : 1 / 2 ≤ q := by unfold q; linarith [(α.rule u).rate_le m]
  have hq : 0 < q := by linarith
  have time : 1 / 4 ≤ -log q :=
    (α.rule u).log_positive (by norm_num) (α.rate_quarter pos u large)
  have gap : log 2 + log q ≤ 2 * q - 1 := by
    rw [← log_mul (by norm_num) hq.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have grow : 0 ≤ log 2 + log q := by
    rw [← log_mul (by norm_num) hq.ne']
    exact log_nonneg (by linarith)
  have two : 1 / 2 ≤ log 2 := by
    have bound := one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at bound
    exact bound
  have paid : (1 : ℝ) ≤ (e + 1 : ℕ) := by simp
  have hx : 1 ≤ x := (one_le_div (by positivity)).mpr (by exact_mod_cast budget)
  have small : log x ≤ 2 * √(m + (1 : ℝ)) := by
    have le : x ≤ m + (1 : ℝ) := (div_le_self (Nat.cast_nonneg _) paid).trans (by linarith)
    have h := log_le_sub_one_of_pos (by positivity : 0 < √(m + (1 : ℝ)))
    rw [log_sqrt (by positivity)] at h
    linarith [log_le_log (zero_lt_one.trans_le hx) le]
  change log x / log 2 ≤ log x / -log q ∧ log x / -log q ≤ log x / log 2 + 16 * α.widthFactor
  refine ⟨div_le_div_of_nonneg_left (log_nonneg hx) (by linarith) (by linarith), ?_⟩
  have err := mul_le_mul small gap grow (by positivity)
  have total : (2 * q - 1) * √(m + (1 : ℝ)) ≤ α.widthFactor := by
    unfold q
    linarith only [α.rate_gap pos m u]
  have lower := mul_le_mul_of_nonneg_left
    (mul_le_mul two time (by norm_num) (by linarith)) (Nat.cast_nonneg (α := ℝ) α.widthFactor)
  have a : 0 < -log q := by linarith
  have b : 0 < log 2 := by linarith
  rw [div_le_iff₀ a]
  apply le_of_mul_le_mul_right _ b
  rw [mul_right_comm, add_mul, div_mul_cancel₀ _ b.ne']
  linarith only [err, total, lower]

/-- End-to-end mean upper bound on a permutation-closed set of words.
Averaging the bound also covers mixtures of histograms. -/
theorem sign_mean (pos : 0 < α.num) (u : ℕ) (budget : e < m)
    (large : 4 * α.widthFactor ^ 2 ≤ m + 1)
    {s : Finset (Panel m)} (closed : PermutationClosed s) :
    ∑ x ∈ s, ((α.rule u).rounds x e : ℝ) ≤
      s.card * (log ((m : ℝ) / (e + 1 : ℕ)) / log 2 + 16 * α.widthFactor + 2 +
        Cutoff.factor (1 / 4) α.modulus * (1 + 3 / (e + 1 : ℕ))) := by
  refine ((α.rule u).upper_mean (by norm_num) (α.rate_quarter pos u large) budget closed
    (by constructor <;> norm_num : 1 / 2 ∈ Set.Icc (0 : ℝ) 1)
    (Nat.cast_nonneg _) (fun x _ => α.regular pos u x)).trans ?_
  have := (α.base_two pos u budget large).2
  gcongr

end SameVerdict.Level
