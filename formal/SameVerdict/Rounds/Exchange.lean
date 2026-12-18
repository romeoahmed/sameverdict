module

public import SameVerdict.Rounds.Contraction
public import SameVerdict.Rounds.Hoeffding

/-!
# Sampling bounded scores without replacement

Tilting by a product of nonnegative weights favors an included coordinate
over a fresh one. Pairing each outcome with a transposition proves the
comparison by a square. It gives the usual independent-draw moment bound
even on a mixture of exchangeable rows. Each row may have its own center.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

variable {Ω ι : Type} [DecidableEq ι]

/-- Invariance of a finite sum under every transposition in `I`. -/
def Exchangeable (s : Finset Ω) (I : Finset ι) (X : Ω → ι → ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ f : (ι → ℝ) → ℝ,
    ∑ x ∈ s, f (X x ∘ Equiv.swap i j) = ∑ x ∈ s, f (X x)

/-- Centered exchangeable scores, with each row in an interval of width one. -/
structure Exchange (s : Finset Ω) (I : Finset ι) (X : Ω → ι → ℝ) : Prop where
  swap : Exchangeable s I X
  center : ∀ x ∈ s, ∑ i ∈ I, X x i = 0
  width : ∀ x ∈ s, ∃ l, ∀ i ∈ I, X x i ∈ Set.Icc l (l + 1)

variable {s : Finset Ω} {I a : Finset ι} {X : Ω → ι → ℝ} {i j : ι}

namespace Exchangeable

private theorem pair (x : ι → ℝ) (nn : ∀ k ∈ a, 0 ≤ x k) (out : j ∉ a) :
    0 ≤ (x i - x j) * ((∏ k ∈ a, x k) - ∏ k ∈ a, (x ∘ Equiv.swap i j) k) := by
  have fix (b : Finset ι) (hi : i ∉ b) (hj : j ∉ b) :
      ∏ k ∈ b, (x ∘ Equiv.swap i j) k = ∏ k ∈ b, x k := by
    apply prod_congr rfl
    intro k hk
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)]
  by_cases hi : i ∈ a
  · rw [← mul_prod_erase _ x hi, ← mul_prod_erase _ (x ∘ Equiv.swap i j) hi,
      fix _ (notMem_erase _ _) (fun h => out (mem_of_mem_erase h)), Function.comp_apply,
      Equiv.swap_apply_left, ← sub_mul, ← mul_assoc, ← sq]
    exact mul_nonneg (sq_nonneg _) (prod_nonneg fun k hk => nn k (mem_of_mem_erase hk))
  · rw [fix a hi out, sub_self, mul_zero]

private theorem compare (h : Exchangeable s I X) (nn : ∀ x ∈ s, ∀ k ∈ a, 0 ≤ X x k)
    (hi : i ∈ I) (hj : j ∈ I) (out : j ∉ a) :
    ∑ x ∈ s, X x j * ∏ k ∈ a, X x k ≤ ∑ x ∈ s, X x i * ∏ k ∈ a, X x k := by
  have eq := h i hi j hj fun y => (y i - y j) * ∏ k ∈ a, y k
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at eq
  have step := sum_nonneg (s := s) fun x hx => pair (i := i) (X x) (nn x hx) out
  simp only [mul_sub, sum_sub_distrib, Function.comp_apply] at step
  simp only [sub_mul, sum_sub_distrib] at step eq
  linarith only [step, eq]

/-- If each row has mean weight at most `B`, the mean product on any
fixed sample without replacement is at most `B ^ a.card`. -/
theorem product_le (h : Exchangeable s I X) (sub : a ⊆ I)
    (nn : ∀ x ∈ s, ∀ i ∈ I, 0 ≤ X x i) {B : ℝ} (hb : 0 ≤ B)
    (mean : ∀ x ∈ s, ∑ i ∈ I, X x i ≤ I.card * B) :
    ∑ x ∈ s, ∏ i ∈ a, X x i ≤ s.card * B ^ a.card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert j a out ih =>
    obtain ⟨hj, sub⟩ := insert_subset_iff.mp sub
    rw [card_insert_of_notMem out, pow_succ, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih sub) hb)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < I.card by exact_mod_cast card_pos.mpr ⟨j, hj⟩)
    have cmp := sum_le_sum (s := I) fun i hi =>
      h.compare (fun x hx k hk => nn x hx k (sub hk)) hi hj out
    rw [sum_const, nsmul_eq_mul, sum_comm (s := I) (t := s)] at cmp
    simp only [prod_insert out]
    apply cmp.trans
    rw [← mul_assoc, mul_sum, sum_mul]
    apply sum_le_sum
    intro x hx
    rw [← sum_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mean x hx) (prod_nonneg fun k hk => nn x hx k (sub hk))

end Exchangeable

namespace Exchange

/-- The single-row moment bound transfers to any subset of positions. -/
theorem exponential (h : Exchange s I X) (sub : a ⊆ I) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x ∈ s, exp (t * ∑ i ∈ a, X x i) ≤ s.card * exp (a.card * (t ^ 2 / 8)) := by
  let Y (x : Ω) (i : ι) := exp (t * X x i)
  have swap : Exchangeable s I Y :=
    fun i hi j hj f => h.swap i hi j hj fun y => f fun k => exp (t * y k)
  simp only [mul_sum, exp_sum, exp_natCast_mul]
  apply swap.product_le sub (fun _ _ _ _ => (exp_pos _).le) (exp_pos _).le
  intro x hx
  obtain ⟨_, width⟩ := h.width x hx
  exact hoeffding (h.center x hx) width ht

/-- One-sided Hoeffding bound, with the optimizing tilt already chosen. -/
theorem upper (h : Exchange s I X) (sub : a ⊆ I) (ha : 0 < a.card)
    {b : ℝ} (hb : 0 ≤ b) :
    (#{x ∈ s | b < ∑ i ∈ a, X x i} : ℝ) ≤ s.card * exp (-(2 * b ^ 2 / a.card)) := by
  let t := 4 * b / a.card
  have pos : 0 < (a.card : ℝ) := by exact_mod_cast ha
  have ht : 0 ≤ t := by unfold t; positivity
  rw [show -(2 * b ^ 2 / a.card) = a.card * (t ^ 2 / 8) - t * b by
    unfold t; field_simp; ring, exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _),
    ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (h.exponential sub ht)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    |>.trans' (sum_le_sum fun x hx => exp_monotone
      (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le ht))

theorem neg (h : Exchange s I X) : Exchange s I (fun x i => -X x i) where
  swap i hi j hj f := h.swap i hi j hj (fun g => f fun k => -g k)
  center x hx := by rw [sum_neg_distrib, h.center x hx, neg_zero]
  width x hx := by
    obtain ⟨l, width⟩ := h.width x hx
    refine ⟨-(l + 1), fun i hi => ?_⟩
    obtain ⟨lo, up⟩ := width i hi
    constructor <;> linarith

/-- The two-sided bound at one deterministic block. -/
theorem deviation (h : Exchange s I X) (sub : a ⊆ I) (ha : 0 < a.card)
    {b : ℝ} (hb : 0 ≤ b) :
    (#{x ∈ s | b < |∑ i ∈ a, X x i|} : ℝ) ≤
      s.card * (2 * exp (-(2 * b ^ 2 / a.card))) := by
  classical
  have down := h.neg.upper sub ha hb
  simp only [sum_neg_distrib] at down
  simp only [lt_abs, filter_or]
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  linarith only [h.upper sub ha hb, down]

/-- Allocate a total weight of one over all positive block lengths. -/
private def budget (k : ℕ) : ℝ :=
  if k = 0 then 1 else (√k + 1 / 2) * exp (1 - 2 * √k)

private theorem quadratic {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 ≤ exp t := by
  convert sum_le_exp_of_nonneg ht 3 using 1
  norm_num [sum_range_succ, Nat.factorial]

private theorem budget_step (k : ℕ) :
    exp (1 - 2 * √(k + 1 : ℕ)) ≤ budget k - budget (k + 1) := by
  simp only [budget, Nat.succ_ne_zero, ↓reduceIte]
  by_cases hk : k = 0
  · subst k
    norm_num
    rw [exp_neg]
    field_simp
    linarith [quadratic (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [ite_eq_right hk, le_sub_iff_add_le]
  let x : ℝ := √k
  let y : ℝ := √(k + 1 : ℕ)
  have pos : 0 ≤ x := sqrt_nonneg _
  have le : x ≤ y := sqrt_le_sqrt (by simp)
  have diff : y ^ 2 = x ^ 2 + 1 := by
    unfold x y
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity), Nat.cast_add_one]
  have bound : 1 + (y + 1 / 2) ≤ (x + 1 / 2) * exp (2 * (y - x)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (quadratic (by linarith)) (by linarith))
    linarith only [diff, mul_nonneg pos (sq_nonneg (y - x))]
  change exp (1 - 2 * y) + _ ≤ (x + 1 / 2) * exp (1 - 2 * x)
  rw [show 1 - 2 * x = 2 * (y - x) + (1 - 2 * y) by ring, exp_add, ← mul_assoc]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right bound (exp_pos (1 - 2 * y)).le

variable {b : ℝ}

private theorem block_tail (h : Exchange s I X) (sub : a ⊆ I) (ha : 0 < a.card)
    (hb : 1 ≤ b) :
    (#{x ∈ s | b * root a.card ^ 3 < |∑ i ∈ a, X x i|} : ℝ) ≤
      s.card * (2 * exp (-(b ^ 4))) * exp (1 - 2 * √a.card) := by
  let p := root a.card
  have hu : (0 : ℝ) < a.card := by exact_mod_cast ha
  have pos : 0 < p := by unfold p root; positivity
  have bp : 0 < b := by linarith
  have pow : p ^ 4 = a.card := root_four hu.le
  have half : p ^ 2 = √a.card := sq_sqrt (sqrt_nonneg _)
  rcases le_total p b with big | small
  · have all (x) (hx : x ∈ s) : |∑ i ∈ a, X x i| ≤ b * p ^ 3 := by
      obtain ⟨l, width⟩ := h.width x hx
      calc
        _ ≤ ∑ i ∈ a, |X x i| := abs_sum_le_sum_abs ..
        _ ≤ a.card := by
          simpa using sum_le_card_nsmul a _ 1
            (fun i hi => abs_le_one_of_centered (h.center x hx) width (sub hi))
        _ ≤ _ := by rw [← pow, pow_succ']; gcongr
    rw [filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (all x hx), card_empty, Nat.cast_zero]
    positivity
  apply (h.deviation sub ha (by positivity : 0 ≤ b * p ^ 3)).trans
  rw [mul_assoc (↑s.card : ℝ), mul_assoc 2, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_monotone
  rw [show 2 * (b * p ^ 3) ^ 2 / (a.card : ℝ) = 2 * b ^ 2 * p ^ 2 by
    rw [← pow]; field_simp, ← half]
  linarith only [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hb (n := 2)))
    (sub_nonneg.mpr (pow_le_pow_left₀ bp.le small 2)), sq_nonneg (b ^ 2 - 1)]

/-- One block of each length, for instance every suffix. The bound
remains valid when a data-dependent algorithm selects the length. -/
theorem simultaneous (h : Exchange s I X) (hb : 1 ≤ b) (n : ℕ)
    (block : ℕ → Finset ι) (sub : ∀ k < n, block k ⊆ I)
    (len : ∀ k < n, (block k).card = k + 1)
    {bad : Finset Ω} (within : bad ⊆ s)
    (fails : ∀ x ∈ bad, ∃ k < n, b * root (k + 1 : ℕ) ^ 3 <
      |∑ i ∈ block k, X x i|) :
    (bad.card : ℝ) ≤ s.card * (2 * exp (-(b ^ 4))) := by
  classical
  let events (k : ℕ) := {x ∈ s | b * root (block k).card ^ 3 < |∑ i ∈ block k, X x i|}
  have cover : bad ⊆ (range n).biUnion events := by
    intro x hx
    obtain ⟨k, lt, shift⟩ := fails x hx
    exact mem_biUnion.mpr ⟨k, mem_range.mpr lt, mem_filter.mpr
      ⟨within hx, by rwa [len k lt]⟩⟩
  let c := s.card * (2 * exp (-(b ^ 4)))
  calc
    _ ≤ ∑ k ∈ range n, ((events k).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ k ∈ range n, c * (budget k - budget (k + 1)) := by
      apply sum_le_sum
      intro k hk
      have lt := mem_range.mp hk
      have tail := h.block_tail (sub k lt) (by rw [len k lt]; omega) hb
      apply tail.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [len k lt]
      exact budget_step k
    _ ≤ c := by
      rw [← mul_sum, sum_range_sub']
      apply mul_le_of_le_one_right (by unfold c; positivity)
      have hn : 0 ≤ budget n := by unfold budget; split <;> positivity
      simpa [budget] using sub_le_self (1 : ℝ) hn

end Exchange
end SameVerdict
