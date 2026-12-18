module

public import SameVerdict.Rounds.Residual

import SameVerdict.Rounds.Layers

/-!
# From an adaptive run to a deterministic suffix

For a central odd tally the first residual length is deterministic.
At each subsequent stage we apply the one-block deviation inequality
at the previous *deterministic bound*. Monotonicity covers every
shorter suffix. We never condition on the random length left by a run.
-/

@[expose] public section

noncomputable section

namespace SameVerdict.Panel

open Finset Real Cutoff

variable {m u e j : ℕ} {s : Finset (Panel m)} {v : Vote} {b : ℝ}

/-- With one more mark than non-marks, both sides of the maximum in
`shrink` have mean at most half the suffix length before truncation. -/
theorem shrink_tail (closed : PermutationClosed s)
    (central : ∀ x ∈ s, 2 * x.val.count v = m + 1)
    (fit : u ≤ m) (pos : 0 < u) (hb : 0 ≤ b) :
    (#{x ∈ s | (u : ℝ) / 2 + b < x.shrink v 0 u} : ℝ) ≤
      s.card * (2 * exp (-(2 * b ^ 2 / u))) := by
  have tail := prefix_deviation closed (marked_bound v) (by omega : m - u < m) hb
  rw [Nat.sub_sub_self fit] at tail
  apply le_trans _ tail
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨mem, high⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem, ?_⟩
  rw [score, score, List.take_of_length_le (Nat.le_of_eq x.property), marked_sum, marked_sum]
  let y := (x.val.drop (m - u)).count v
  have count : ((x.val.take (m - u)).count v : ℝ) + y = x.val.count v := by
    exact_mod_cast (List.count_append ..).symm.trans
      (congrArg (List.count v) (List.take_append_drop (m - u) x.val))
  have total : (2 : ℝ) * x.val.count v = m + 1 := by exact_mod_cast central x mem
  have hm : (0 : ℝ) < m := by exact_mod_cast pos.trans_le fit
  have bias : (0 : ℝ) ≤ u / (m : ℝ) ∧ u / (m : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast fit) hm.le⟩
  have mean : ((m - u : ℕ) : ℝ) / m * x.val.count v =
      x.val.count v - u / 2 - u / (m : ℝ) / 2 := by
    rw [Nat.cast_sub fit]
    field_simp
    nlinarith
  rw [mean, lt_abs]
  have le : y ≤ u := by
    have := List.count_le_length (l := x.val.drop (m - u)) (a := v)
    rwa [List.length_drop, x.property, Nat.sub_sub_self fit] at this
  change ↑u / 2 + b < ((max (u - y) (y - 1) - 0 : ℕ) : ℝ) at high
  rw [Nat.sub_zero, Nat.cast_max, Nat.cast_sub le, lt_max_iff] at high
  rcases high with lower | upper
  · left; linarith
  · have hy : 1 ≤ y := by
      by_contra! small
      rw [Nat.sub_eq_zero_of_le small.le, Nat.cast_zero] at upper
      exact (not_lt.mpr (by positivity)) upper
    rw [Nat.cast_sub hy, Nat.cast_one] at upper
    right; linarith

/-- Square-root radius for the first three stages and the stationary bound.
Stage one costs no probability. The next two use their actual short horizon. -/
def radius (j t : ℕ) : ℝ :=
  if j ≤ 1 then 0 else if j = 2 then √(9 + (t : ℝ)) / 2
  else if j = 3 then √(9 + 3 * (t : ℝ)) else √((29 / 5) ^ 2 + 3 * (t : ℝ))

private theorem radius_nonneg (j t : ℕ) : 0 ≤ radius j t := by
  unfold radius
  split_ifs <;> positivity

private theorem radius_sq (j t : ℕ) :
    radius j t ^ 2 ≤ (29 / 5 : ℝ) ^ 2 + 3 * t := by
  unfold radius
  split_ifs
  · norm_num; positivity
  · rw [div_pow, sq_sqrt (by positivity)]; linarith
  · rw [sq_sqrt (by positivity)]; linarith
  · rw [sq_sqrt (by positivity)]

/-- Young's inequality with coefficients `7/10` and `7/8` closes the
induction. No infinite series or independence between stages is needed. -/
private theorem radius_step (hj : 1 ≤ j) (t : ℕ) :
    radius j (t + 1) / √2 + √(9 + (t : ℝ)) / 2 ≤ radius (j + 1) t := by
  let a := radius j (t + 1) / √2
  let b := √(9 + (t : ℝ)) / 2
  have sa : a ^ 2 = radius j (t + 1) ^ 2 / 2 := by
    unfold a
    rw [div_pow, sq_sqrt (by norm_num)]
  have sb : b ^ 2 = (9 + (t : ℝ)) / 4 := by
    unfold b
    rw [div_pow, sq_sqrt (by positivity)]
    ring
  rcases hj.eq_or_lt with eq | lt
  · subst j
    simp [radius]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (radius_nonneg ..)
  change (a + b) ^ 2 ≤ _
  rcases (show 2 ≤ j from lt).eq_or_lt with eq | large
  · subst j
    have r : radius 2 (t + 1) ^ 2 = (9 + ((t + 1 : ℕ) : ℝ)) / 4 := by
      rw [show radius 2 (t + 1) = √(9 + ((t + 1 : ℕ) : ℝ)) / 2 by simp [radius], div_pow,
        sq_sqrt (by positivity)]
      ring
    rw [show radius (2 + 1) t = √(9 + 3 * (t : ℝ)) by simp [radius],
      sq_sqrt (by positivity)]
    rw [Nat.cast_add_one] at r
    linarith [sq_nonneg (a - b)]
  · rw [show radius (j + 1) t = √((29 / 5) ^ 2 + 3 * (t : ℝ)) by
      simp [radius, show ¬j + 1 ≤ 1 by omega, show j + 1 ≠ 2 by omega, show j + 1 ≠ 3 by omega],
      sq_sqrt (by positivity)]
    have prior := radius_sq j (t + 1)
    rw [Nat.cast_add_one] at prior
    linarith [sq_nonneg (2 * a - 5 * b)]

/-- One step from a random remaining length. Round the deterministic
square-root bound down to a length, then use monotonicity. -/
private theorem next_tail (closed : PermutationClosed s)
    (central : ∀ x ∈ s, 2 * x.val.count v = m + 1)
    (f : Panel m → ℕ) (fit : ∀ x, f x ≤ m) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    (#{x ∈ s | a / √2 + √z / 2 < √(x.shrink v 0 (f x))} : ℝ) ≤
      (#{x ∈ s | a < √(f x)} : ℝ) + s.card * (2 * exp (-z)) := by
  classical
  let n := min m ⌊a ^ 2⌋₊
  have le : (n : ℝ) ≤ a ^ 2 :=
    (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (sq_nonneg _))
  let d := √n * √z / √2
  have bound : (n : ℝ) / 2 + d ≤ (a / √2 + √z / 2) ^ 2 := by
    have dn := mul_le_mul_of_nonneg_right ((sqrt_le_iff).mpr ⟨ha, le⟩) (sqrt_nonneg z)
    have ed := div_le_div_of_nonneg_right dn (by positivity : 0 ≤ √2)
    rw [add_sq, div_pow, sq_sqrt (by norm_num)]
    unfold d
    rw [show 2 * (a / √2) * (√z / 2) = a * √z / √2 by ring]
    linarith only [le, ed, sq_nonneg (√z / 2)]
  let bad := {x ∈ s | (n : ℝ) / 2 + d < x.shrink v 0 n}
  have rare : (bad.card : ℝ) ≤ s.card * (2 * exp (-z)) := by
    by_cases zero : n = 0
    · have empty : bad = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x _
        have := x.shrink_le v 0 n
        have no : x.shrink v 0 n = 0 := by omega
        rw [no, Nat.cast_zero]
        exact not_lt.mpr (by unfold d; positivity)
      rw [empty, card_empty, Nat.cast_zero]
      positivity
    have tail := shrink_tail closed central (min_le_left m ⌊a ^ 2⌋₊)
      (Nat.pos_of_ne_zero zero) (by unfold d; positivity : 0 ≤ d)
    have identity : 2 * d ^ 2 / n = z := by
      unfold d
      rw [div_pow, mul_pow, sq_sqrt hz, sq_sqrt (by positivity), sq_sqrt (by norm_num)]
      field_simp
    rwa [identity] at tail
  have cover : {x ∈ s | a / √2 + √z / 2 < √(x.shrink v 0 (f x))} ⊆
      {x ∈ s | a < √(f x)} ∪ bad := by
    intro x hx
    obtain ⟨mem, high⟩ := mem_filter.mp hx
    by_cases over : a < √(f x)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, over⟩)
    have inside : f x ≤ n :=
      le_min (fit x) (Nat.le_floor ((sqrt_le_iff.mp (not_lt.mp over)).2))
    have next := (x.shrink_mono v 0) inside
    exact mem_union_right _ (mem_filter.mpr ⟨mem,
      (bound.trans_lt ((lt_sqrt (by positivity)).mp high)).trans_le (Nat.cast_le.mpr next)⟩)
  apply le_trans (Nat.cast_le.mpr ((card_le_card cover).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  exact add_le_add_right rare _

/-- The first `j` rounds fit in a deterministic square-root envelope
except on at most `4 exp (-(9 + t))` of the central orders. -/
theorem envelope (closed : PermutationClosed s)
    (central : ∀ x ∈ s, 2 * x.val.count v = m + 1)
    (hj : 1 ≤ j) (t : ℕ) :
    (#{x ∈ s | √((m : ℝ) / 2 ^ j) + radius j t < √((x.shrink v 0)^[j] m : ℕ)} : ℝ) ≤
      s.card * (4 * exp (-(9 + (t : ℝ)))) := by
  induction j, hj using Nat.le_induction generalizing t with
  | base =>
    have none (x) (hx : x ∈ s) : √((x.shrink v 0)^[1] m) ≤ √((m : ℝ) / 2 ^ 1) + radius 1 t := by
      have eq := central x hx
      simp only [Function.iterate_one, shrink, marks, Nat.sub_self, List.drop_zero, Nat.sub_zero,
        pow_one, show radius 1 t = 0 by simp [radius], add_zero]
      apply sqrt_le_sqrt
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : max (m - x.val.count v) (x.val.count v - 1) * 2 ≤ m)
    rw [filter_eq_empty_iff.mpr (fun x hx => (none x hx).not_gt), card_empty, Nat.cast_zero]
    positivity
  | succ j hj ih =>
    let f (x : Panel m) := (x.shrink v 0)^[j] m
    let a := √((m : ℝ) / 2 ^ j) + radius j (t + 1)
    have fit (x : Panel m) : f x ≤ m := Function.iterate_le_id_of_le_id (x.shrink_le v 0) _ _
    have step := next_tail (a := a) closed central f fit
      (add_nonneg (sqrt_nonneg _) (radius_nonneg ..))
      (by positivity : 0 ≤ 9 + (t : ℝ))
    have lim : a / √2 + √(9 + (t : ℝ)) / 2 ≤ √((m : ℝ) / 2 ^ (j + 1)) + radius (j + 1) t := by
      unfold a
      rw [pow_succ, ← div_div, sqrt_div (by positivity : 0 ≤ (m : ℝ) / 2 ^ j),
        add_div, add_assoc]
      exact add_le_add_right (radius_step hj t) _
    refine le_trans ?_ (step.trans ?_)
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨mem, high⟩ := mem_filter.mp hx
      rw [Function.iterate_succ_apply'] at high
      exact mem_filter.mpr ⟨mem, lim.trans_lt high⟩
    · apply le_trans (add_le_add_left (ih (t + 1)) _)
      rw [Nat.cast_add_one, ← add_assoc, neg_add, exp_add]
      linarith only [mul_le_mul_of_nonneg_left exp_neg_one_le_half
        (by positivity : 0 ≤ (s.card : ℝ) * exp (-(9 + t)))]

/-- Round the radius at zero slack up to one of three constants. -/
def offset (j : ℕ) : ℝ := if j ≤ 1 then 0 else if j ≤ 3 then 3 else 29 / 5

/-- A deterministic suffix length for the first `j` stages. The first condition
uses the initial batch alone. The second uses the square-root envelope. -/
def Covers (m e j h : ℕ) : Prop :=
  m / 2 ≤ h + e ∨
    ((m : ℝ) / 2 ^ j ≤ 1024 * (e + 1 : ℕ) ∧
      (√((m : ℝ) / 2 ^ j) + offset j) ^ 2 < (h + e + 1 : ℕ))

private theorem radius_gap (j t : ℕ) :
    radius j t ^ 2 ≤ offset j ^ 2 + 3 * t ∧ radius j t ≤ offset j + t / 2 := by
  by_cases first : j ≤ 1
  · simp only [radius, offset, ite_eq_left first]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t]
  have large : 3 ≤ offset j := by unfold offset; split_ifs <;> norm_num
  have sq : radius j t ^ 2 ≤ offset j ^ 2 + 3 * t := by
    by_cases early : j ≤ 3
    · simp only [radius, offset, ite_eq_right first, ite_eq_left early]
      split
      · rw [div_pow, sq_sqrt (by positivity)]; linarith
      · rw [ite_eq_left (by omega : j = 3), sq_sqrt (by positivity)]; linarith
    · simpa only [offset, ite_eq_right first, ite_eq_right early] using radius_sq j t
  refine ⟨sq, le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith) ?_⟩
  linarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) t),
    sq_nonneg (t : ℝ)]

private theorem cover_shift {h t : ℕ} (base : (m : ℝ) / 2 ^ j ≤ 1024 * (e + 1 : ℕ))
    (start : (√((m : ℝ) / 2 ^ j) + offset j) ^ 2 < (h + e + 1 : ℕ)) :
    (√((m : ℝ) / 2 ^ j) + radius j t) ^ 2 < (h + e + 1 + 35 * t * (e + 1) : ℕ) := by
  let x := √((m : ℝ) / 2 ^ j)
  have pos : 0 ≤ x := sqrt_nonneg _
  have size : x ≤ 32 * (e + 1 : ℕ) := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, base.trans ?_⟩
    push_cast
    nlinarith
  obtain ⟨sq, gap⟩ := radius_gap j t
  have diff : (x + radius j t) ^ 2 ≤ (x + offset j) ^ 2 + 35 * t * (e + 1 : ℕ) := by
    have one : (1 : ℝ) ≤ (e + 1 : ℕ) := by simp
    linarith only [sq, mul_le_mul_of_nonneg_left gap pos,
      mul_le_mul_of_nonneg_right size (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left one (Nat.cast_nonneg t)]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact diff.trans_lt (add_lt_add_left start _)

/-- Allowance is subtracted at least once on every nonempty trajectory. -/
private theorem iterate_le (x : Panel m) (v : Vote) (e : ℕ) (hj : 1 ≤ j) :
    (x.shrink v e)^[j] m ≤ (x.shrink v 0)^[j] m - e := by
  cases j with
  | zero => omega
  | succ j =>
    have mono := x.shrink_mono v 0
    have le : x.shrink v e ≤ x.shrink v 0 := fun i => by simp [shrink]
    have bound := (x.shrink_mono v e).iterate_le_of_le le j m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simpa only [shrink, Nat.sub_zero] using Nat.sub_le_sub_right (mono bound) e

/-- A single suffix length controls the entire overrun distribution.
Each additional `35 * (e + 1)` positions halve the bound. -/
theorem unread_tail (closed : PermutationClosed s)
    (central : ∀ x ∈ s, 2 * x.val.count v = m + 1)
    {h : ℕ} (hj : 1 ≤ j) (cover : Covers m e j h) (t : ℕ) :
    (#{x ∈ s | h + 35 * t * (e + 1) < (x.shrink v e)^[j] m} : ℝ) ≤
      s.card * (1 / 2000 * (1 / 2) ^ t) := by
  have tail := envelope closed central hj t
  refine le_trans ?_ (tail.trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨mem, high⟩ := mem_filter.mp hx
    have le := x.iterate_le v e hj
    have low : h + e + 1 + 35 * t * (e + 1) ≤ (x.shrink v 0)^[j] m := by omega
    refine mem_filter.mpr ⟨mem, ?_⟩
    rcases cover with half | ⟨base, start⟩
    · have bound : (x.shrink v 0)^[j] m ≤ x.shrink v 0 m := by
        cases j with
        | zero => omega
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact Function.iterate_le_id_of_le_id (x.shrink_le v 0) i _
      have := central x mem
      simp only [shrink, marks, Nat.sub_self, List.drop_zero, Nat.sub_zero] at bound
      omega
    · apply (lt_sqrt (add_nonneg (sqrt_nonneg _) (radius_nonneg ..))).mpr
      exact (cover_shift base start).trans_le (by exact_mod_cast low)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have large : 8000 ≤ exp 9 := by
      apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 19)
      norm_num [sum_range_succ, Nat.factorial]
    have small : 4 * exp (-9) ≤ 1 / 2000 := by
      rw [exp_neg]
      field_simp
      linarith
    rw [neg_add, exp_add, show -(t : ℝ) = t * (-1 : ℝ) by ring, exp_natCast_mul, ← mul_assoc]
    exact mul_le_mul small (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_le_half t)
      (by positivity) (by norm_num)

end SameVerdict.Panel
