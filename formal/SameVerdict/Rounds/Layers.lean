module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From geometric tails to a mean

Use the same layer sum for logarithmic round bounds and for overruns
relative to the rounds needed on a fixed suffix. The score may be signed.
-/

public section

namespace SameVerdict

open Finset Real

theorem exp_neg_one_le_half : exp (-1) ≤ 1 / 2 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

/-- On a finite sample space, charge `D` for each crossed layer.
A geometric upper bound on the layer counts sums to at most `2 * B`. -/
theorem mean_of_geometric {Ω : Type} (s : Finset Ω) (f : Ω → ℝ) (L : ℝ)
    {D B : ℝ} (hd : 0 < D) (hb : 0 ≤ B)
    (tail : ∀ i : ℕ, (#{x ∈ s | L + D * i < f x} : ℝ) ≤ s.card * (B * (1 / 2) ^ i)) :
    ∑ x ∈ s, f x ≤ s.card * (L + 2 * B * D) := by
  let n := s.sup fun x => ⌈(f x - L) / D⌉₊
  let over (x : Ω) (i : ℕ) : ℝ := if L + D * i < f x then 1 else 0
  have point (x : Ω) (hx : x ∈ s) : f x ≤ L + D * ∑ i ∈ range n, over x i := by
    let k := ⌈(f x - L) / D⌉₊
    have kn : k ≤ n := le_sup (f := fun y => ⌈(f y - L) / D⌉₊) hx
    have hits : (k : ℝ) ≤ ∑ i ∈ range n, over x i := by
      calc
        _ = ∑ i ∈ range k, over x i := by
          have eq (i : ℕ) (hi : i ∈ range k) : over x i = 1 := by
            have lt := mem_range.mp hi
            rw [Nat.lt_ceil, lt_div_iff₀ hd] at lt
            exact ite_eq_left (by linarith)
          rw [sum_congr rfl eq]
          simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono kn)
          (fun _ _ _ => by unfold over; split <;> norm_num)
    have cap : f x - L ≤ k * D := (div_le_iff₀ hd).mp (Nat.le_ceil _)
    linarith only [cap, mul_le_mul_of_nonneg_left hits hd.le]
  have count : ∑ i ∈ range n, ∑ x ∈ s, over x i ≤ s.card * B * (2 : ℝ) := by
    have series : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
      linarith [geom_sum_mul_neg (1 / 2 : ℝ) n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left series (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [over, sum_boole, mul_assoc]
    exact tail i
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
  linarith only [mul_le_mul_of_nonneg_left count hd.le]

end SameVerdict
