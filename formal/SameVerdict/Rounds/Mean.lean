module

public import SameVerdict.Rounds.Tails

/-!
# Mean rounds under a uniform shuffle

A finite sum of integer tail bounds suffices. The constants below are
uniform in the population, panel size and allowance.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

private theorem geometric (n : ℕ) :
    ∑ i ∈ range n, 2 * exp (-(i + 1 : ℝ)) ≤ 2 := by
  have half : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  calc
    _ ≤ ∑ i ∈ range n, (1 / 2 : ℝ) ^ i := by
      apply sum_le_sum
      intro i _
      rw [neg_add, exp_add, show -(i : ℝ) = i * (-1 : ℝ) by ring, exp_natCast_mul]
      have le := pow_le_pow_left₀ (exp_pos _).le half i
      linarith only [mul_le_mul_of_nonneg_left half (pow_nonneg (exp_pos (-1)).le i), le]
    _ ≤ _ := by
      linarith [geom_sum_mul_neg (1 / 2 : ℝ) n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

/-- Sum the layers of the positive part above L. -/
private theorem layers {Ω : Type} (s : Finset Ω) (f : Ω → ℝ) (L : ℝ) {D : ℝ} (hd : 0 < D)
    (tail : ∀ z : ℝ, 1 ≤ z →
      (#{x ∈ s | L + D * z < f x} : ℝ) ≤ s.card * (2 * exp (-z))) :
    ∑ x ∈ s, f x ≤ s.card * (L + 3 * D) := by
  let n := s.sup fun x => ⌈(f x - L) / D⌉₊
  let over (x : Ω) (i : ℕ) : ℝ := if L + D * (i + 1 : ℝ) < f x then 1 else 0
  have point (x : Ω) (hx : x ∈ s) : f x ≤ L + D + D * ∑ i ∈ range n, over x i := by
    let k := ⌈(f x - L) / D⌉₊
    have kn : k ≤ n := le_sup (f := fun y => ⌈(f y - L) / D⌉₊) hx
    have hits : ((k - 1 : ℕ) : ℝ) ≤ ∑ i ∈ range n, over x i := by
      calc
        _ = ∑ i ∈ range (k - 1), over x i := by
          have eq (i : ℕ) (hi : i ∈ range (k - 1)) : over x i = 1 := by
            have lt : i + 1 < k := by rw [mem_range] at hi; omega
            rw [Nat.lt_ceil, Nat.cast_add_one, lt_div_iff₀ hd] at lt
            exact ite_eq_left (by linarith)
          rw [sum_congr rfl eq]
          simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => by unfold over; split <;> norm_num)
    have cap := (div_le_iff₀ hd).mp (Nat.le_ceil ((f x - L) / D))
    have le : (k : ℝ) ≤ (k - 1 : ℕ) + (1 : ℝ) := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    change f x - L ≤ k * D at cap
    linarith only [cap, mul_le_mul_of_nonneg_left (le.trans (add_le_add_left hits 1)) hd.le]
  have count : ∑ i ∈ range n, ∑ x ∈ s, over x i ≤ s.card * (2 : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric n) (Nat.cast_nonneg s.card))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [over, sum_boole]
    exact tail _ (by simp)
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
  linarith only [mul_le_mul_of_nonneg_left count hd.le]

namespace Cutoff

variable (c : Cutoff) {m e : ℕ} {s : Finset (Panel m)} {θ A δ : ℝ}

/-- Sum form of the mean upper bound, valid also for an empty support. -/
theorem upper_mean (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A) :
    ∑ x ∈ s, (c.rounds x e : ℝ) ≤
      s.card * (c.logRounds m e + 2 + factor δ A * (1 + 3 / (e + 1 : ℕ))) := by
  have pos := zero_lt_one.trans_le (c.factor_ge hd rate ha)
  have tail (z : ℝ) (hz : 1 ≤ z) := c.upper_tail hd rate budget closed hθ ha reg hz
  rw [show c.logRounds m e + 2 + factor δ A * (1 + 3 / (e + 1 : ℕ)) =
      c.logRounds m e + 2 + factor δ A + 3 * (factor δ A / (e + 1 : ℕ)) by ring]
  apply layers _ _ _ (by positivity)
  intro z hz
  convert tail z hz using 5
  ring

/-- The same leading term is necessary at the critical histogram. -/
theorem lower_mean (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (closed : PermutationClosed s) (crit : ∀ x ∈ s, c.Critical x) :
    s.card * (c.logRounds m e - (log (factor δ 0) + 3 / (e + 1 : ℕ)) / δ) ≤
      ∑ x ∈ s, (c.rounds x e : ℝ) := by
  have pos := zero_lt_one.trans_le (c.factor_ge hd rate le_rfl)
  let E : ℝ := (e + 1 : ℕ)
  have cost : 0 < E := by unfold E; positivity
  have bound := layers s (fun x => -(c.rounds x e : ℝ))
    (log (factor δ 0) / δ - c.logRounds m e) (by positivity : 0 < 1 / E / δ) (by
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
      change (c.rounds x e : ℝ) < c.logRounds m e - (Real.log (factor δ 0) +
        Real.log (1 + z / E)) / δ
      simp only [div_eq_mul_inv] at lt log ⊢
      linarith only [lt, log])
  rw [sum_neg_distrib] at bound
  change _ * (c.logRounds m e - (log (factor δ 0) + 3 / E) / δ) ≤ _
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

end Cutoff

end SameVerdict
