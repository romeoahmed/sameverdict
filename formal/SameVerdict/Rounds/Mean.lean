module

public import SameVerdict.Rounds.Optimality
public import SameVerdict.Rounds.Tails

/-!
# Uniform logarithmic tails and mean rounds

The finite deadline bounds imply two uniform exponential tails. The upper threshold
is affine in its exponent. A tangent to the logarithm gives an affine
upper bound on early completion at the critical tally.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

/-- Area under the common clipped exponential tail. -/
def meanExponent := 1 + log envelopeFactor

private theorem meanExponent_nonneg : 0 ≤ meanExponent :=
  add_nonneg zero_le_one (log_nonneg envelopeFactor_bounds.1)

namespace Cutoff

variable (c : Cutoff) {m e r : ℕ} {s : Finset (Panel m)} {θ A δ z : ℝ}

/-! ## Uniform logarithmic bounds -/

/-- The leading round count with unit prices. -/
def logRounds (m e : ℕ) := log ((m : ℝ) / (e + 1 : ℕ)) / -log (1 - c.rate m)

/-- Extra positions in the regular upper tail, affine in the exponent. -/
def roundOverhead (δ A z : ℝ) := 3 * (8 * A ^ 2 + 2 / δ + z - 1) / δ ^ 2

/-- Critical suffix length in units of `e + 1`, affine in the exponent. -/
def criticalFactor (δ : ℝ) (e : ℕ) (z : ℝ) :=
  2 / δ + (7 * z + 12 / δ) / (δ ^ 2 * (e + 1 : ℕ))

private theorem criticalFactor_ge (hd : 0 < δ) (rate : δ ≤ c.rate m) (e : ℕ) (hz : 0 ≤ z) :
    1 ≤ criticalFactor δ e z := by
  unfold criticalFactor
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [le_div_iff₀ hd]
  linarith [c.rate_le m]

private theorem ratio_bound (rate : δ ≤ c.rate m) : δ ≤ 2 * (1 - c.ratio m) := by
  linarith only [rate, c.ratio_sq m, sq_nonneg (1 - c.ratio m)]

private theorem positive (hd : 0 < δ) (rate : δ ≤ c.rate m) : 0 < c.minimum m := by
  have h := hd.trans_le rate
  rw [Cutoff.rate] at h
  rw [lt_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

private theorem noise_bound (hd : 0 < δ) (rate : δ ≤ c.rate m) (hz : 0 ≤ z) :
    2 * √((z + c.ratio m / (1 - c.ratio m)) / 2) ^ 2 ≤ z + 2 / δ - 1 := by
  have pos := sub_pos.mpr (c.ratio_lt (c.positive hd rate))
  have a := c.ratio_pos m
  have le : 1 / (1 - c.ratio m) ≤ 2 / δ :=
    (div_le_div_iff₀ pos hd).mpr (by simpa using c.ratio_bound rate)
  rw [sq_sqrt (by positivity)]
  have shift : 1 + c.ratio m / (1 - c.ratio m) = 1 / (1 - c.ratio m) := by field_simp; ring
  linarith only [shift, le]

/-- Both errors use the same gain. Since `a² ≥ 1/2`,
`δ² / (a(1-a))² ≤ (1+a)²/a² ≤ 6`. -/
private theorem error_sq (hd : 0 < δ) (rate : δ ≤ c.rate m) (B z : ℝ) :
    (contractionRadius (c.ratio m) B z / c.ratio m) ^ 2 ≤
      6 * (B + √((z + c.ratio m / (1 - c.ratio m)) / 2)) ^ 2 / δ ^ 2 := by
  let a := c.ratio m
  have pos : 0 < a := c.ratio_pos m
  have den : 0 < 1 - a := sub_pos.mpr (c.ratio_lt (c.positive hd rate))
  have le : δ ≤ (1 + a) * (1 - a) := by linarith only [rate, c.ratio_sq m]
  have sq : (1 + a) ^ 2 ≤ 6 * a ^ 2 := by
    linarith only [c.ratio_sq m, c.rate_le m, sq_nonneg (2 * a - 1)]
  have gain : δ ^ 2 ≤ 6 * ((1 - a) * a) ^ 2 := by
    rw [mul_pow, mul_comm ((1 - a) ^ 2), ← mul_assoc]
    exact (pow_le_pow_left₀ hd.le le 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right sq (sq_nonneg _))
  rw [contractionRadius, div_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left gain (sq_nonneg _)).trans_eq (by unfold a; ring)

theorem log_positive (hd : 0 < δ) (rate : δ ≤ c.rate m) :
    δ ≤ -log (1 - c.rate m) := by
  linarith [log_le_sub_one_of_pos (by linarith [c.rate_le m] : 0 < 1 - c.rate m)]

/-- Invert the deterministic center once, for both tails. -/
private theorem center_le_iff (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (r : ℕ) {F : ℝ} (hF : 0 < F) :
    c.residualCenter m r 0 ^ 2 ≤ F * (e + 1 : ℕ) ↔
      c.logRounds m e ≤ r + log F / -log (1 - c.rate m) := by
  have pos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le e).trans_lt budget
  have left : (0 : ℝ) < (e + 1 : ℕ) := by positivity
  have q : 0 < 1 - c.rate m := by linarith [c.rate_le m]
  have loss := hd.trans_le (c.log_positive hd rate)
  rw [residualCenter_sq _ _ _ le_rfl, add_zero, ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) pos.ne', log_pow, log_mul hF.ne' left.ne', logRounds,
    div_le_iff₀ loss, add_mul, div_mul_cancel₀ _ loss.ne', log_div pos.ne' left.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem upper_sq (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (A : ℝ) (hz : 0 ≤ z) :
    (c.residualCenter m ⌈c.logRounds m e⌉₊ 0 + c.upperError m A z) ^ 2 ≤
      2 * (e + 1 : ℕ) + roundOverhead δ A z := by
  let B := √((z + c.ratio m / (1 - c.ratio m)) / 2)
  let C := c.residualCenter m ⌈c.logRounds m e⌉₊ 0
  have base : C ^ 2 ≤ ((e + 1 : ℕ) : ℝ) := by
    have h := c.center_le_iff hd rate budget ⌈c.logRounds m e⌉₊ zero_lt_one
    rw [one_mul, log_one, zero_div, add_zero] at h
    exact h.mpr (Nat.le_ceil _)
  have top : 2 * c.upperError m A z ^ 2 ≤ roundOverhead δ A z := by
    have le := c.error_sq hd rate (2 * A) z
    have b : 2 * B ^ 2 ≤ z + 2 / δ - 1 := c.noise_bound hd rate hz
    rw [upperError, mul_comm 2 (c.ratio m), ← div_div, div_pow, roundOverhead]
    have sq : 6 * (2 * A + B) ^ 2 ≤ 6 * (8 * A ^ 2 + 2 / δ + z - 1) := by
      linarith only [sq_nonneg (2 * A - B), b]
    have bound := le.trans (div_le_div_of_nonneg_right sq (sq_nonneg _))
    simp only [div_eq_mul_inv] at bound ⊢
    linarith only [bound]
  linarith only [base, top, sq_nonneg (C - c.upperError m A z)]

/-- Uniform upper tail. Any binary histogram qualifies with θ = A = 0. -/
theorem upper_tail (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A) (hz : 0 ≤ z) :
    (#{x ∈ s | c.logRounds m e + 4 + roundOverhead δ A z / (e + 1 : ℕ) <
      c.rounds x e} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  let E : ℝ := (e + 1 : ℕ)
  let r := ⌈c.logRounds m e⌉₊
  let B := roundOverhead δ A z / E
  let j : ℕ := 2 + (⌊B⌋₊ + 1)
  have cost : 0 < E := by unfold E; positivity
  have enough : 2 * E + roundOverhead δ A z < j * E := by
    unfold j
    push_cast
    rw [add_mul, add_lt_add_iff_left, ← div_lt_iff₀ cost]
    exact Nat.lt_floor_add_one _
  have bound := c.deadline_tail (c.positive hd rate) closed hθ ha reg
    hz le_rfl (by simp : c.rate m * 0 ≤ (e : ℝ)) (r := r) (j := j)
    (by rw [zero_add]; exact (c.upper_sq hd rate budget A hz).trans_lt enough)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) bound
  intro x hx
  obtain ⟨mem, lt⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem, Nat.cast_lt.mp (lt_of_le_of_lt ?_ lt)⟩
  have nonnegLog : 0 ≤ c.logRounds m e := by
    apply div_nonneg _ (hd.trans_le (c.log_positive hd rate)).le
    exact log_nonneg ((one_le_div cost).mpr (by unfold E; exact_mod_cast budget))
  have step : (r : ℝ) < c.logRounds m e + 1 := Nat.ceil_lt_add_one nonnegLog
  have noise : 0 ≤ z + 2 / δ - 1 := le_trans (by positivity) (c.noise_bound hd rate hz)
  have nn : 0 ≤ 8 * A ^ 2 + 2 / δ + z - 1 := by linarith [sq_nonneg A]
  have floor : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by unfold B roundOverhead; positivity)
  change ((r + j : ℕ) : ℝ) ≤ c.logRounds m e + 4 + B
  unfold j
  push_cast
  linarith only [step, floor]

private theorem lower_sq (hd : 0 < δ) (rate : δ ≤ c.rate m) (hz : 0 ≤ z) (e : ℕ) :
    c.pendingThreshold m e z ^ 2 ≤ criticalFactor δ e z * (e + 1 : ℕ) := by
  let E : ℝ := (e + 1 : ℕ)
  let H := c.shift m (e + 1)
  let x := √(z / 2) / c.rate m
  let y := c.lowerError m (z + 1)
  have hh := c.shift_nonneg (c.positive hd rate) (e + 1)
  have h : H ≤ E / δ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd rate
  have base : 2 * x ^ 2 ≤ z / δ ^ 2 := by
    unfold x
    rw [div_pow, sq_sqrt (by positivity), ← mul_div_assoc, mul_div_cancel₀ _ (by norm_num)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hd.le rate _)
  have err : 2 * y ^ 2 ≤ 6 * (z + 2 / δ) / δ ^ 2 := by
    have le := c.error_sq hd rate 0 (z + 1)
    rw [zero_add] at le
    refine (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc, mul_left_comm]
    have noise := c.noise_bound hd rate (by positivity : 0 ≤ z + 1)
    rw [show z + 1 + 2 / δ - 1 = z + 2 / δ by ring] at noise
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left noise (by norm_num)) (sq_nonneg _)
  have eq : criticalFactor δ e z * E =
      2 * (E / δ) + z / δ ^ 2 + 6 * (z + 2 / δ) / δ ^ 2 := by
    unfold criticalFactor E
    field_simp
    ring
  have root := sq_sqrt (add_nonneg hh (sq_nonneg x))
  change (√(H + x ^ 2) + y) ^ 2 ≤ criticalFactor δ e z * E
  rw [eq]
  linarith only [root, base, err, h, sq_nonneg (√(H + x ^ 2) - y)]

private theorem lower_log (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m) (hz : 0 ≤ z)
    (small : c.residualCenter m r (c.shift m (e + 1)) ≤ c.pendingThreshold m e z) :
    c.logRounds m e - log (criticalFactor δ e z) / δ ≤ r := by
  have large := c.criticalFactor_ge hd rate e hz
  have a := c.ratio_pos m
  have le : c.residualCenter m r 0 ≤ c.residualCenter m r (c.shift m (e + 1)) :=
    mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (add_le_add_right (c.shift_nonneg (c.positive hd rate) _) _)) (by positivity)
  have bound := (c.center_le_iff hd rate budget r (zero_lt_one.trans_le large)).mp
    ((pow_le_pow_left₀ (by unfold residualCenter; positivity) (le.trans small) 2).trans
      (c.lower_sq hd rate hz e))
  exact sub_le_iff_le_add.mpr (bound.trans (add_le_add_right
    (div_le_div_of_nonneg_left (log_nonneg large) hd (c.log_positive hd rate)) _))

/-- Matching critical lower tail. The largest failing round is deterministic
on the full support, so the terminal bound is needed only once. -/
theorem lower_tail (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (crit : ∀ x ∈ s, c.Critical x) (hz : 0 ≤ z) :
    (#{x ∈ s | (c.rounds x e : ℝ) <
      c.logRounds m e - log (criticalFactor δ e z) / δ} : ℝ) ≤
      s.card * (envelopeFactor * exp (-z)) := by
  let bad := {x ∈ s | (c.rounds x e : ℝ) <
    c.logRounds m e - log (criticalFactor δ e z) / δ}
  change (bad.card : ℝ) ≤ _
  rcases bad.eq_empty_or_nonempty with eq | nonempty
  · rw [eq, card_empty, Nat.cast_zero]
    have := zero_lt_one.trans_le envelopeFactor_bounds.1
    positivity
  obtain ⟨x, hx, largest⟩ := exists_max_image bad (fun x => c.rounds x e) nonempty
  have lt := (mem_filter.mp hx).2
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (c.early_finish (c.positive hd rate) closed crit hz
      (lt_of_not_ge fun h => lt.not_ge (c.lower_log hd rate budget hz h)))
  exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, largest y hy⟩

/-! ## Integrating the tails -/

/-- Sum form of the mean upper bound, valid also for an empty support. -/
theorem upper_mean (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A) :
    ∑ x ∈ s, (c.rounds x e : ℝ) ≤
      s.card * (c.logRounds m e + 4 + roundOverhead δ A meanExponent / (e + 1 : ℕ)) := by
  let D := 3 / (δ ^ 2 * (e + 1 : ℕ))
  apply mean_of_exponential _ _ _ (by unfold D; positivity : 0 < D) envelopeFactor_bounds.1
  intro z hz
  have affine : roundOverhead δ A meanExponent / (e + 1 : ℕ) +
      D * (z - meanExponent) = roundOverhead δ A z / (e + 1 : ℕ) := by
    unfold D roundOverhead
    ring
  rw [add_assoc, ← meanExponent, affine]
  exact c.upper_tail hd rate budget closed hθ ha reg hz

/-- A tangent to `log` at the mean exponent bounds the expected early finish. -/
private theorem log_tangent (hd : 0 < δ) (rate : δ ≤ c.rate m) {z : ℝ} (hz : 0 ≤ z) (e : ℕ) :
    log (criticalFactor δ e z) ≤ log (criticalFactor δ e meanExponent) +
      (7 / (δ ^ 2 * (e + 1 : ℕ)) / criticalFactor δ e meanExponent) * (z - meanExponent) := by
  have pos := zero_lt_one.trans_le (c.criticalFactor_ge hd rate e hz)
  have base := zero_lt_one.trans_le (c.criticalFactor_ge hd rate e meanExponent_nonneg)
  have bound := log_le_sub_one_of_pos (div_pos pos base)
  rw [log_div pos.ne' base.ne', div_sub_one base.ne'] at bound
  rw [add_comm, ← sub_le_iff_le_add]
  refine bound.trans_eq ?_
  rw [div_mul_eq_mul_div]
  congr 1
  unfold criticalFactor
  ring

/-- The same leading term is necessary at the critical histogram. -/
theorem lower_mean (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (crit : ∀ x ∈ s, c.Critical x) :
    s.card * (c.logRounds m e - log (criticalFactor δ e meanExponent) / δ) ≤
      ∑ x ∈ s, (c.rounds x e : ℝ) := by
  let F := criticalFactor δ e meanExponent
  let D := 7 / (δ ^ 2 * (e + 1 : ℕ)) / F / δ
  have pos : 0 < F := zero_lt_one.trans_le (c.criticalFactor_ge hd rate e meanExponent_nonneg)
  have bound := mean_of_exponential s (fun x => -(c.rounds x e : ℝ))
    (log F / δ - c.logRounds m e) (by unfold D; positivity : 0 < D) envelopeFactor_bounds.1 (by
      intro z hz
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
        (c.lower_tail hd rate budget closed crit hz)
      intro x hx
      obtain ⟨mem, lt⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem, ?_⟩
      have le := div_le_div_of_nonneg_right (c.log_tangent hd rate hz e) hd.le
      change log F / δ - c.logRounds m e + D * (z - meanExponent) < _ at lt
      unfold D F at lt
      simp only [div_eq_mul_inv] at lt le ⊢
      linarith only [lt, le])
  rw [sum_neg_distrib] at bound
  linarith only [bound]

/-- The worst mean over any family of regular histograms containing
the critical one. `Order.minimax` shows this is the optimal value even
when competitors can buy arbitrary fresh IDs. -/
theorem worstMean_bounds (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    {x : Panel m} (mem : x ∈ s) (crit : c.Critical x) :
    worstMean s ⟨x, mem⟩ (fun y => (c.rounds y e : ℝ)) ∈
      Set.Icc (c.logRounds m e - log (criticalFactor δ e meanExponent) / δ)
        (c.logRounds m e + 4 + roundOverhead δ A meanExponent / (e + 1 : ℕ)) := by
  constructor
  · have low := c.lower_mean hd rate budget x.orbit_closed fun y hy => by
      simpa only [Critical, (Word.mem_orbit.mp hy).count_eq] using crit
    have pos : (0 : ℝ) < #x.orbit := by exact_mod_cast card_pos.mpr x.orbit_nonempty
    exact (mul_le_mul_iff_right₀ pos).mp (low.trans (worstMean_le_iff.mp le_rfl x mem))
  refine worstMean_le_iff.mpr fun y hy => c.upper_mean hd rate budget y.orbit_closed hθ ha ?_
  intro z hz
  simpa only [Regular, (Word.mem_orbit.mp hz).count_eq] using reg y hy

end Cutoff

end SameVerdict
