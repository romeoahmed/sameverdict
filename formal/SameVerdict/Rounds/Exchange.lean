module

public import SameVerdict.Rounds.Contraction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sampling bounded scores without replacement

Swapping an included coordinate with an excluded one can only lower the
excluded coordinate's mean under an exponential tilt towards a large sum.
This gives a finite exponential bound even for a mixture of histograms.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

variable {Ω ι : Type} [DecidableEq ι]

/-- A uniform finite experiment with exchangeable, centered scores on I. -/
structure Exchange (s : Finset Ω) (I : Finset ι) (X : Ω → ι → ℝ) : Prop where
  swap : ∀ i ∈ I, ∀ j ∈ I, ∀ f : (ι → ℝ) → ℝ,
    ∑ x ∈ s, f (X x ∘ Equiv.swap i j) = ∑ x ∈ s, f (X x)
  center : ∀ x ∈ s, ∑ i ∈ I, X x i = 0
  bound : ∀ x ∈ s, ∀ i ∈ I, |X x i| ≤ 1

namespace Exchange

variable {s : Finset Ω} {I a : Finset ι} {X : Ω → ι → ℝ}
  {t : ℝ} {i j : ι}

private def tilt (t : ℝ) (a : Finset ι) (x : ι → ℝ) : ℝ :=
  exp (t * ∑ i ∈ a, x i)

/-- Pair each outcome with the transposed one. If i is inside the sample,
the two differences have the same sign. Otherwise the tilt is unchanged. -/
private theorem pair (x : ι → ℝ) (ht : 0 ≤ t) (hj : j ∉ a) :
    0 ≤ (x i - x j) * (tilt t a x - tilt t a (x ∘ Equiv.swap i j)) := by
  have fix (b : Finset ι) (hi : i ∉ b) (hj : j ∉ b) :
      ∑ k ∈ b, (x ∘ Equiv.swap i j) k = ∑ k ∈ b, x k := by
    apply sum_congr rfl
    intro k hk
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)]
  unfold tilt
  by_cases hi : i ∈ a
  · rw [← sum_erase_add a x hi, ← sum_erase_add a (x ∘ Equiv.swap i j) hi,
      fix _ (notMem_erase _ _) (by simp [hj]), Function.comp_apply, Equiv.swap_apply_left]
    rcases le_total (x j) (x i) with le | le
    · exact mul_nonneg (sub_nonneg.mpr le)
        (sub_nonneg.mpr (exp_monotone (mul_le_mul_of_nonneg_left (by gcongr) ht)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le)
        (sub_nonpos.mpr (exp_monotone (mul_le_mul_of_nonneg_left (by gcongr) ht)))
  · rw [fix a hi hj, sub_self, mul_zero]

private theorem compare (h : Exchange s I X) (ht : 0 ≤ t) (hi : i ∈ I)
    (hj : j ∈ I) (out : j ∉ a) :
    ∑ x ∈ s, X x j * tilt t a (X x) ≤ ∑ x ∈ s, X x i * tilt t a (X x) := by
  have eq := h.swap i hi j hj fun y => (y i - y j) * tilt t a y
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at eq
  have nn : 0 ≤ ∑ x ∈ s, ((X x i - X x j) * tilt t a (X x) +
      (X x j - X x i) * tilt t a (X x ∘ Equiv.swap i j)) := by
    apply sum_nonneg
    intro x _
    linarith only [pair (i := i) (X x) ht out]
  rw [sum_add_distrib, eq, ← two_mul, sum_congr rfl (fun x _ => sub_mul _ _ _),
    sum_sub_distrib] at nn
  linarith

private theorem fresh (h : Exchange s I X) (ht : 0 ≤ t) (hj : j ∈ I) (out : j ∉ a) :
    ∑ x ∈ s, X x j * tilt t a (X x) ≤ 0 := by
  have le := sum_le_sum (s := I) fun i hi => h.compare ht hi hj out
  rw [sum_const, nsmul_eq_mul, sum_comm (s := I) (t := s)] at le
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < I.card by exact_mod_cast card_pos.mpr ⟨j, hj⟩)
  rw [mul_zero]
  refine le.trans (le_of_eq (sum_eq_zero fun x hx => ?_))
  rw [← sum_mul, h.center x hx, zero_mul]

private theorem quadratic {x : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) (small : t ≤ 1) :
    exp (t * x) ≤ exp (t ^ 2) + t * x := by
  have le : |t * x| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    simpa using mul_le_mul_of_nonneg_left hx ht
  have rem := (abs_le.mp (abs_exp_sub_one_sub_id_le (le.trans small))).2
  have sq := sq_le_sq' (abs_le.mp le).1 (abs_le.mp le).2
  linarith [add_one_le_exp (t ^ 2)]

/-- A moment bound with no independence assumption. -/
theorem exponential (h : Exchange s I X) (sub : a ⊆ I) (ht : 0 ≤ t) (small : t ≤ 1) :
    ∑ x ∈ s, exp (t * ∑ i ∈ a, X x i) ≤ s.card * exp (a.card * t ^ 2) := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert j a out ih =>
    obtain ⟨hj, sub⟩ := insert_subset_iff.mp sub
    rw [card_insert_of_notMem out, Nat.cast_add_one, add_mul, one_mul, exp_add, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih sub) (exp_pos _).le)
    calc
      _ ≤ ∑ x ∈ s, (tilt t a (X x) * exp (t ^ 2) + t * (X x j * tilt t a (X x))) := by
        apply sum_le_sum
        intro x hx
        rw [sum_insert out, mul_add, exp_add]
        have step := mul_le_mul_of_nonneg_right (quadratic (h.bound x hx j hj) ht small)
          (show 0 ≤ tilt t a (X x) from (exp_pos _).le)
        unfold tilt at *
        linarith only [step]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (h.fresh ht hj out))

/-- An upper-tail inequality expressed as a bound on the number of bad outcomes. -/
theorem upper (h : Exchange s I X) (sub : a ⊆ I) (ht : 0 ≤ t) (small : t ≤ 1) (b : ℝ) :
    (#{x ∈ s | b < ∑ i ∈ a, X x i} : ℝ) ≤ s.card * exp (a.card * t ^ 2 - t * b) := by
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (h.exponential sub ht small)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    |>.trans' (sum_le_sum fun x hx => exp_monotone
      (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le ht))

theorem neg (h : Exchange s I X) : Exchange s I (fun x i => -X x i) where
  swap i hi j hj f := h.swap i hi j hj (fun g => f fun k => -g k)
  center x hx := by rw [sum_neg_distrib, h.center x hx, neg_zero]
  bound x hx i hi := by rw [abs_neg]; exact h.bound x hx i hi

variable {b : ℝ}

private theorem small_tail {u p : ℝ} (hu : 1 ≤ u) (hp : p ^ 4 = u) :
    exp (-(3 * p ^ 2)) ≤ 1 / u - 1 / (u + 1) := by
  have large : u * (u + 1) ≤ exp (3 * p ^ 2) := by
    refine le_trans ?_ (pow_div_factorial_le_exp _ (by positivity) 4)
    rw [show (3 * p ^ 2) ^ 4 = 81 * (p ^ 4) ^ 2 by ring, hp]
    norm_num [Nat.factorial]
    nlinarith
  have pos : 0 < u := by linarith
  rw [exp_neg, show 1 / u - 1 / (u + 1) = (u * (u + 1))⁻¹ by field_simp; ring]
  exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr large

private theorem upper_root (h : Exchange s I X) (sub : a ⊆ I) (ha : 0 < a.card)
    (hb : 1 ≤ b) :
    (#{x ∈ s | 5 * b * root a.card ^ 3 < ∑ i ∈ a, X x i} : ℝ) ≤
      s.card * exp (-(b ^ 4)) * (1 / a.card - 1 / (a.card + 1)) := by
  let p := root a.card
  have hu : (1 : ℝ) ≤ a.card := by exact_mod_cast ha
  have hp : 1 ≤ p := root_one ▸ root_mono hu
  have pos : 0 < p := by linarith
  have bp : 0 < b := by linarith
  have pow : p ^ 4 = a.card := root_four (by positivity)
  have decay := small_tail hu pow
  by_cases big : b ≤ p
  · have le : b / p ≤ 1 := div_le_one_of_le₀ big pos.le
    apply le_trans (h.upper sub (by positivity : 0 ≤ b / p) le _)
    rw [mul_assoc (↑s.card : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left decay (exp_pos _).le)
    rw [← exp_add]
    apply exp_monotone
    change (a.card : ℝ) * (b / p) ^ 2 - b / p * (5 * b * p ^ 3) ≤ _
    rw [← pow, show p ^ 4 * (b / p) ^ 2 - b / p * (5 * b * p ^ 3) = -4 * b ^ 2 * p ^ 2 by
      field_simp; ring]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le big 2) (sq_nonneg b),
      mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 2)) (sq_nonneg p)]
  · have small : (a.card : ℝ) ≤ 5 * b * p ^ 3 := by
      rw [← pow, pow_succ']
      gcongr
      linarith
    have none (x) (hx : x ∈ s) : ∑ i ∈ a, X x i ≤ 5 * b * p ^ 3 := by
      refine le_trans ?_ small
      simpa using sum_le_card_nsmul a (X x) 1
        (fun i hi => (abs_le.mp (h.bound x hx i (sub hi))).2)
    rw [filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (none x hx), card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) ((exp_pos _).le.trans decay)

/-- One block of each length, for instance every suffix. The probability
bound remains valid when a data-dependent algorithm selects the length. -/
theorem simultaneous (h : Exchange s I X) (hb : 1 ≤ b) (n : ℕ)
    (block : ℕ → Finset ι) (sub : ∀ k < n, block k ⊆ I)
    (len : ∀ k < n, (block k).card = k + 1)
    {bad : Finset Ω} (within : bad ⊆ s)
    (fails : ∀ x ∈ bad, ∃ k < n, 5 * b * root (k + 1 : ℕ) ^ 3 <
      |∑ i ∈ block k, X x i|) :
    (bad.card : ℝ) ≤ s.card * (2 * exp (-(b ^ 4))) := by
  classical
  let events (k : ℕ) := {x ∈ s | 5 * b * root (block k).card ^ 3 <
    |∑ i ∈ block k, X x i|}
  have cover : bad ⊆ (range n).biUnion events := by
    intro x hx
    obtain ⟨k, lt, shift⟩ := fails x hx
    exact mem_biUnion.mpr ⟨k, mem_range.mpr lt, mem_filter.mpr
      ⟨within hx, by rwa [len k lt]⟩⟩
  let f (k : ℕ) := 1 / ((k : ℝ) + 1)
  let c := s.card * (2 * exp (-(b ^ 4)))
  calc
    _ ≤ ∑ k ∈ range n, ((events k).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ k ∈ range n, c * (f k - f (k + 1)) := by
      apply sum_le_sum
      intro k hk
      have lt := mem_range.mp hk
      have pos : 0 < (block k).card := by rw [len k lt]; omega
      have up := h.upper_root (sub k lt) pos hb
      have down := h.neg.upper_root (sub k lt) pos hb
      simp only [sum_neg_distrib] at down
      simp only [events, lt_abs, filter_or]
      refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
      rw [Nat.cast_add]
      apply le_trans (add_le_add up down)
      simp only [c, f, len k lt, Nat.cast_add_one]
      exact le_of_eq (by ring)
    _ ≤ c := by
      rw [← mul_sum, sum_range_sub']
      exact mul_le_of_le_one_right (by unfold c; positivity) (by
        simp only [f, Nat.cast_zero, zero_add, div_one]
        exact sub_le_self _ (by positivity))

end Exchange
end SameVerdict
