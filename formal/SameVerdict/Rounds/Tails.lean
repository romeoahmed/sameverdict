module

public import SameVerdict.Rounds.Trajectory

/-!
# Finite logarithmic round bounds

All probabilities are counts divided by the size of a permutation-invariant
set of words. Constants depend on the minimum initial fraction δ and the
tie regularity A, never on the population, allowance or panel size.
-/

@[expose] public section

noncomputable section

namespace SameVerdict.Cutoff

open Finset Real

variable (c : Cutoff) {m e : ℕ} {s : Finset (Panel m)} {x : Panel m} {θ A δ b : ℝ}

/-- The leading round count with unit prices. -/
def logRounds (m e : ℕ) := log ((m : ℝ) / (e + 1 : ℕ)) / -log (1 - c.rate m)

/-- Conservative constant for the tail proofs. Use exact counts for planning. -/
def factor (δ A : ℝ) := 8 * ((16 + 4 * A) * 4 / δ) ^ 4

private theorem ratio_bound (rate : δ ≤ c.rate m) :
    δ ≤ 4 * (1 - c.ratio m) := by
  have nn : 0 ≤ c.ratio m := root_nonneg _
  have pow : c.ratio m ^ 4 = 1 - c.rate m := root_four (by linarith [c.rate_le m])
  have nonneg : 0 ≤ (c.ratio m - 1) ^ 2 * (c.ratio m ^ 2 + 2 * c.ratio m + 3) :=
    by positivity
  linarith

theorem factor_ge (hd : 0 < δ) (rate : δ ≤ c.rate m) (ha : 0 ≤ A) :
    1 ≤ factor δ A := by
  have h : 1 ≤ (16 + 4 * A) * 4 / δ := by
    rw [le_div_iff₀ hd]
    linarith [c.rate_le m]
  unfold factor
  linarith [one_le_pow₀ h (n := 4)]

private theorem positive (hd : 0 < δ) (rate : δ ≤ c.rate m) : 0 < c.minimum m := by
  have h := hd.trans_le rate
  rw [Cutoff.rate] at h
  rw [lt_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

private theorem amplify {v : ℝ} (hd : 0 < δ) (rate : δ ≤ c.rate m) (ha : 0 ≤ A)
    (hb : 1 ≤ b) (hv : 0 ≤ v) (e : ℕ)
    (bound : (1 - c.ratio m) * v ≤ (16 + 4 * A) * (root (e + 1 : ℕ) + b)) :
    v ^ 4 ≤ factor δ A * ((e + 1 : ℕ) + b ^ 4 : ℝ) := by
  have nn := root_nonneg ((e + 1 : ℕ) : ℝ)
  have pos := zero_lt_one.trans_le hb
  have scale : v ≤ (16 + 4 * A) * 4 / δ * (root (e + 1 : ℕ) + b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [bound, mul_le_mul_of_nonneg_right (c.ratio_bound rate) hv]
  refine (pow_le_pow_left₀ hv scale 4).trans ?_
  rw [mul_pow, factor, mul_comm 8, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [root_four (Nat.cast_nonneg _), show (2 : ℝ) ^ (4 - 1 : ℕ) = 8 by norm_num] using
    add_pow_le nn pos.le 4

theorem log_positive (hd : 0 < δ) (rate : δ ≤ c.rate m) :
    δ ≤ -log (1 - c.rate m) := by
  linarith [log_le_sub_one_of_pos (by linarith [c.rate_le m] : 0 < 1 - c.rate m)]

private theorem start (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m) :
    c.ratio m ^ ⌈c.logRounds m e⌉₊ * root m ≤ root (e + 1 : ℕ) := by
  let r := ⌈c.logRounds m e⌉₊
  have pos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le e).trans_lt budget
  have left : (0 : ℝ) < (e + 1 : ℕ) := by positivity
  have q : 0 < 1 - c.rate m := by linarith [c.rate_le m]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (root_nonneg _)
  rw [ratio_pow, root_four left.le, ← log_le_log_iff (by positivity) left,
    log_mul (by positivity) pos.ne', log_pow]
  have le : c.logRounds m e ≤ r := Nat.le_ceil _
  rw [logRounds, div_le_iff₀ (hd.trans_le (c.log_positive hd rate)), log_div pos.ne' left.ne'] at le
  change (r : ℝ) * _ + _ ≤ _
  linarith only [le]

private theorem upper_log (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (ha : 0 ≤ A) (reg : c.Regular x θ A) (hb : 1 ≤ b)
    (track : x.Tracks (weight θ) (c.stop x - 1) b) :
    (c.rounds x e : ℝ) ≤ c.logRounds m e + 2 + factor δ A * (1 + b ^ 4 / (e + 1 : ℕ)) := by
  let E : ℝ := (e + 1 : ℕ)
  let z := factor δ A * (1 + b ^ 4 / E)
  let r := ⌈c.logRounds m e⌉₊
  have pos := c.positive hd rate
  have den := sub_pos.mpr (c.ratio_lt pos)
  have ratio : 0 ≤ c.ratio m := root_nonneg _
  have cost : 0 < E := by unfold E; positivity
  have nonneg := root_nonneg (m : ℝ)
  have start := c.start hd rate budget
  have nn : 0 ≤ b := by linarith
  have pow := c.amplify hd rate ha hb (by positivity :
    0 ≤ c.ratio m ^ r * root m + 2 * (5 * b + 2 * A) / (1 - c.ratio m)) e (by
      rw [mul_add, mul_div_cancel₀ _ den.ne']
      have first := mul_le_of_le_one_left (by positivity : 0 ≤ c.ratio m ^ r * root m)
        (sub_le_self 1 ratio)
      have second : 0 ≤ root E := root_nonneg _
      change c.ratio m ^ r * root m ≤ root E at start
      change _ ≤ (16 + 4 * A) * (root E + b)
      nlinarith only [first, start, second, nn, mul_nonneg ha second,
        mul_le_mul_of_nonneg_left hb ha])
  have j : factor δ A * (E + b ^ 4) < ((⌊z⌋₊ + 1 : ℕ) : ℝ) * E := by
    rw [Nat.cast_add_one, ← div_lt_iff₀ cost, mul_div_assoc, add_div, div_self cost.ne']
    exact Nat.lt_floor_add_one _
  have le := (Nat.cast_le (α := ℝ)).mpr (c.upper_rounds pos ha reg hb track (pow.trans_lt j))
  have nonnegLog : 0 ≤ c.logRounds m e := by
    apply div_nonneg _ (hd.trans_le (c.log_positive hd rate)).le
    exact log_nonneg ((one_le_div cost).mpr (by unfold E; exact_mod_cast budget))
  have step : (r : ℝ) < c.logRounds m e + 1 := Nat.ceil_lt_add_one nonnegLog
  have floor : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by unfold z factor; positivity)
  rw [Nat.cast_add, Nat.cast_add_one] at le
  change _ ≤ c.logRounds m e + 2 + z
  linarith only [le, step, floor]

private theorem lower_log (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (crit : c.Critical x) (hb : 1 ≤ b) (track : x.Tracks (c.marked m) m b) :
    c.logRounds m e - log (factor δ 0 * (1 + b ^ 4 / (e + 1 : ℕ))) / δ ≤ c.rounds x e := by
  let r := c.rounds x e
  let E : ℝ := (e + 1 : ℕ)
  let z := factor δ 0 * (1 + b ^ 4 / E)
  have pos := c.positive hd rate
  have den := sub_pos.mpr (c.ratio_lt pos)
  have cost : 0 < E := by unfold E; positivity
  have q : 0 < 1 - c.rate m := by linarith [c.rate_le m]
  have ratio : 0 ≤ c.ratio m := root_nonneg _
  have nonneg := root_nonneg (m : ℝ)
  have near := c.lower_rounds pos crit hb track (show c.rounds x e ≤ r from le_rfl)
  have pow := c.amplify hd rate le_rfl hb
    (by positivity : 0 ≤ c.ratio m ^ r * root m) e (by
      rw [le_div_iff₀ den] at near
      linarith only [near, root_nonneg ((e + 1 : ℕ) : ℝ)])
  rw [ratio_pow] at pow
  have h : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le e).trans_lt budget
  have eq : factor δ 0 * (E + b ^ 4) = z * E := by unfold z; field_simp
  have large : 1 ≤ z := one_le_mul_of_one_le_of_one_le (c.factor_ge hd rate le_rfl)
    (le_add_of_nonneg_right (by positivity))
  have bound := log_le_log (by positivity) (pow.trans_eq eq)
  rw [log_mul (by positivity) h.ne', log_pow,
    log_mul (zero_lt_one.trans_le large).ne' cost.ne'] at bound
  have loss := c.log_positive hd rate
  change log ((m : ℝ) / E) / -log (1 - c.rate m) - log z / δ ≤ r
  rw [sub_le_iff_le_add, div_le_iff₀ (hd.trans_le loss), log_div h.ne' cost.ne']
  have big := mul_le_mul_of_nonneg_left loss (div_nonneg (log_nonneg large) hd.le)
  rw [div_mul_cancel₀ _ hd.ne'] at big
  linarith only [bound, big]

/-- Uniform upper tail. Any binary histogram qualifies with θ = A = 0. -/
theorem upper_tail (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A) {z : ℝ} (hz : 1 ≤ z) :
    (#{x ∈ s | c.logRounds m e + 2 + factor δ A * (1 + z / (e + 1 : ℕ)) <
      c.rounds x e} : ℝ) ≤ s.card * (2 * exp (-z)) := by
  have hb : 1 ≤ root z := root_one ▸ root_mono hz
  have eq := root_four (zero_le_one.trans hz)
  conv_rhs => rw [← eq]
  apply Panel.stopped_deviations c closed (weight_bound hθ) hb (filter_subset _ _)
  intro x hx track
  obtain ⟨mem, lt⟩ := mem_filter.mp hx
  have le := c.upper_log hd rate budget ha (reg x mem) hb track
  rw [eq] at le
  exact lt.not_ge le

/-- Matching lower tail on a critical histogram. The deviation here is
logarithmic in the tail parameter. -/
theorem lower_tail (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (crit : ∀ x ∈ s, c.Critical x) {z : ℝ} (hz : 1 ≤ z) :
    (#{x ∈ s | (c.rounds x e : ℝ) <
      c.logRounds m e - log (factor δ 0 * (1 + z / (e + 1 : ℕ))) / δ} : ℝ) ≤
      s.card * (2 * exp (-z)) := by
  have hb : 1 ≤ root z := root_one ▸ root_mono hz
  have eq := root_four (zero_le_one.trans hz)
  conv_rhs => rw [← eq]
  apply Panel.full_deviations closed (c.marked_bound m) hb (filter_subset _ _)
  intro x hx track
  obtain ⟨mem, lt⟩ := mem_filter.mp hx
  have le := c.lower_log hd rate budget (crit x mem) hb track
  rw [eq] at le
  exact lt.not_ge le

end SameVerdict.Cutoff
