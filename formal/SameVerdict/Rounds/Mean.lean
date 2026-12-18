module

public import SameVerdict.Rounds.Optimality
public import SameVerdict.Rounds.Tails

import SameVerdict.Rounds.Layers

/-!
# Mean rounds under a uniform shuffle

A finite sum of integer tail bounds suffices. The constants below are
uniform in the population, panel size and allowance.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

private theorem layers {Ω : Type} (s : Finset Ω) (f : Ω → ℝ) (L : ℝ) {D : ℝ} (hd : 0 < D)
    (tail : ∀ z : ℝ, 1 ≤ z →
      (#{x ∈ s | L + D * z < f x} : ℝ) ≤ s.card * (2 * exp (-z))) :
    ∑ x ∈ s, f x ≤ s.card * (L + 3 * D) := by
  rw [show L + 3 * D = L + D + 2 * 1 * D by ring]
  apply mean_of_geometric _ _ _ hd zero_le_one
  intro i
  rw [show L + D + D * i = L + D * (i + 1 : ℝ) by ring]
  apply (tail (i + 1) (by simp)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [neg_add, exp_add, show -(i : ℝ) = i * (-1 : ℝ) by ring, exp_natCast_mul]
  have le := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_le_half i
  linarith only [mul_le_mul_of_nonneg_left exp_neg_one_le_half
    (pow_nonneg (exp_pos (-1)).le i), le]

namespace Cutoff

variable (c : Cutoff) {m e : ℕ} {s : Finset (Panel m)} {θ A δ : ℝ}

/-- Sum form of the mean upper bound, valid also for an empty support. -/
theorem upper_mean (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A) :
    ∑ x ∈ s, (c.rounds x e : ℝ) ≤
      s.card * (c.logRounds m e + 10 + factor δ (2 + 4 * A) * 3 / (e + 1 : ℕ)) := by
  have pos := zero_lt_one.trans_le (c.factor_ge hd rate (by linarith : 1 ≤ 2 + 4 * A))
  have tail (z : ℝ) (hz : 1 ≤ z) := c.upper_tail hd rate budget closed hθ ha reg hz
  rw [show c.logRounds m e + 10 + factor δ (2 + 4 * A) * 3 / (e + 1 : ℕ) =
      c.logRounds m e + 10 + 3 * (factor δ (2 + 4 * A) / (e + 1 : ℕ)) by ring]
  apply layers _ _ _ (by positivity)
  intro z hz
  convert tail z hz using 5
  ring

/-- The same leading term is necessary at the critical histogram. -/
theorem lower_mean (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (crit : ∀ x ∈ s, c.Critical x) :
    s.card * (c.logRounds m e - (log (factor δ 16) + 3 / (e + 1 : ℕ)) / δ) ≤
      ∑ x ∈ s, (c.rounds x e : ℝ) := by
  have pos := zero_lt_one.trans_le (c.factor_ge hd rate (by norm_num : (1 : ℝ) ≤ 16))
  let E : ℝ := (e + 1 : ℕ)
  have cost : 0 < E := by unfold E; positivity
  have bound := layers s (fun x => -(c.rounds x e : ℝ))
    (log (factor δ 16) / δ - c.logRounds m e) (by positivity : 0 < 1 / E / δ) (by
      intro z hz
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
        (c.lower_tail hd rate budget closed crit hz)
      intro x hx
      obtain ⟨mem, lt⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem, ?_⟩
      have : 0 < z := by linarith
      have h : 0 < 1 + z / E := by positivity
      rw [log_mul pos.ne' h.ne']
      have log := div_le_div_of_nonneg_right (log_le_sub_one_of_pos h) hd.le
      change (c.rounds x e : ℝ) < c.logRounds m e - (Real.log (factor δ 16) +
        Real.log (1 + z / E)) / δ
      simp only [div_eq_mul_inv] at lt log ⊢
      linarith only [lt, log])
  rw [sum_neg_distrib] at bound
  change _ * (c.logRounds m e - (log (factor δ 16) + 3 / E) / δ) ≤ _
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

/-- The worst mean over any family of regular histograms containing
the critical one. `Order.minimax` shows this is the optimal value even
when competitors can buy arbitrary fresh IDs. -/
theorem worstMean_bounds (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    {x : Panel m} (mem : x ∈ s) (crit : c.Critical x) :
    worstMean s ⟨x, mem⟩ (fun y => (c.rounds y e : ℝ)) ∈
      Set.Icc (c.logRounds m e - (log (factor δ 16) + 3 / (e + 1 : ℕ)) / δ)
        (c.logRounds m e + 10 + factor δ (2 + 4 * A) * 3 / (e + 1 : ℕ)) := by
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
