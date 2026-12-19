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
A geometric bound on the layer counts sums to at most `B / (1 - q)`. -/
theorem mean_of_geometric {Ω : Type} (s : Finset Ω) (f : Ω → ℝ) (L : ℝ)
    {D B q : ℝ} (hd : 0 < D) (hb : 0 ≤ B) (hq : 0 ≤ q) (lt : q < 1)
    (tail : ∀ i : ℕ, (#{x ∈ s | L + D * i < f x} : ℝ) ≤ s.card * (B * q ^ i)) :
    ∑ x ∈ s, f x ≤ s.card * (L + B * (1 / (1 - q)) * D) := by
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
  have count : ∑ i ∈ range n, ∑ x ∈ s, over x i ≤ s.card * B * (1 / (1 - q)) := by
    have series : ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
      rw [le_div_iff₀ (sub_pos.mpr lt), geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hq _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left series (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [over, sum_boole, mul_assoc]
    exact tail i
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
  linarith only [mul_le_mul_of_nonneg_left count hd.le]

/-- The area under a clipped exponential tail equals one in units of
its decay scale beyond the point `log B` where the tail drops below one.
Use geometric layers of arbitrary positive width `h`. The excess from
rounding each observation up is at most `h * D`. -/
theorem mean_of_exponential {Ω : Type} (s : Finset Ω) (f : Ω → ℝ) (L : ℝ)
    {D B : ℝ} (hd : 0 < D) (hb : 1 ≤ B)
    (tail : ∀ z : ℝ, 0 ≤ z →
      (#{x ∈ s | L + D * (z - (1 + log B)) < f x} : ℝ) ≤ s.card * (B * exp (-z))) :
    ∑ x ∈ s, f x ≤ s.card * L := by
  have layers (h : ℝ) (hh : 0 < h) : ∑ x ∈ s, f x ≤ s.card * (L + D * h) := by
    have lt : 1 / (1 + h) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [show L + D * h = L - D + 1 * (1 / (1 - 1 / (1 + h))) * (D * h) by
      rw [show 1 - 1 / (1 + h) = h / (1 + h) by field_simp; ring]
      field_simp
      ring]
    refine mean_of_geometric s f (L - D) (by positivity) zero_le_one (by positivity) lt ?_
    intro i
    have level : 0 ≤ log B + i * h := add_nonneg (log_nonneg hb) (by positivity)
    rw [show L - D + D * h * i = L + D * (log B + i * h - (1 + log B)) by ring]
    refine (tail _ level).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [neg_add, exp_add, exp_neg, exp_log (zero_lt_one.trans_le hb),
      ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hb).ne', ← mul_neg,
      exp_natCast_mul, one_mul, one_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp h])
  by_contra! lt
  let h := (∑ x ∈ s, f x - s.card * L) / (s.card * D + 1)
  have hh : 0 < h := div_pos (sub_pos.mpr lt) (by positivity)
  have eq : h * (s.card * D + 1) = ∑ x ∈ s, f x - s.card * L :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [layers h hh, eq, hh]

end SameVerdict
