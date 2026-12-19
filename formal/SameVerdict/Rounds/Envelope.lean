module

public import SameVerdict.Rounds.Residual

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

variable {m u e j : ℕ} {s : Finset (Panel m)} {v : Vote}

/-- At a central tally the two competing gaps are balanced around `u/2`.
Use the same mark estimate and square-root step as on a critical panel. -/
private theorem shrink_step {x : Panel m} {z : ℝ}
    (central : 2 * x.val.count v = m + 1) (fit : u ≤ m) (hz : 0 ≤ z)
    (track : x.Tracks (marked v) m (m - u) √(z / 2)) :
    √(x.shrink v 0 u) ≤ √u / √2 + √z / 2 := by
  have total : (2 : ℝ) * x.val.count v = m + 1 := by exact_mod_cast central
  have bound := marked_tracks (ρ := 1 / 2) (by constructor <;> norm_num) (by linarith)
    track (Nat.sub_le ..)
  rw [Nat.sub_sub_self fit] at bound
  let y := (x.val.drop (m - u)).count v
  have step : (x.shrink v 0 u : ℝ) ≤ (1 / √2) ^ 2 * u + √(z / 2) * √u := by
    rw [div_pow, one_pow, sq_sqrt (by positivity), shrink, Nat.sub_zero, Nat.cast_max]
    change max ((u - y : ℕ) : ℝ) ((y - 1 : ℕ) : ℝ) ≤ _
    apply max_le
    · rw [Nat.cast_sub (show y ≤ u by
        have := List.count_le_length (l := x.val.drop (m - u)) (a := v)
        rwa [List.length_drop, x.property, Nat.sub_sub_self fit] at this)]
      linarith only [bound.1]
    · by_cases h : 1 ≤ y
      · rw [Nat.cast_sub h, Nat.cast_one]
        linarith only [bound.2]
      rw [Nat.sub_eq_zero_of_le (by omega : y ≤ 1), Nat.cast_zero]
      positivity
  have le := sqrt_step (by positivity) (Nat.cast_nonneg _) (sqrt_nonneg _) step
  rwa [one_div_mul_eq_div, sqrt_div hz,
    show √z / √2 / (2 * (1 / √2)) = √z / 2 by field_simp] at le

/-- Exact accumulated square-root error. The first stage is deterministic. -/
def radius : ℕ → ℕ → ℝ
  | 0, _ | 1, _ => 0
  | j + 2, t => radius (j + 1) (t + 1) / √2 + √(9 + (t : ℝ)) / 2

private theorem radius_nonneg (j t : ℕ) : 0 ≤ radius j t := by
  induction j generalizing t with
  | zero => simp [radius]
  | succ j ih =>
    cases j with
    | zero => simp [radius]
    | succ j => rw [radius]; have := ih (t + 1); positivity

/-- Round the radius at zero slack up to one of three constants. -/
def offset (j : ℕ) : ℝ := if j ≤ 1 then 0 else if j ≤ 3 then 3 else 29 / 5

/-- Two short horizons and one uniform estimate for all later stages. -/
private theorem radius_sq (j t : ℕ) :
    radius j t ^ 2 ≤ offset j ^ 2 + 3 * t := by
  induction j generalizing t with
  | zero => simp [radius, offset]
  | succ j ih =>
    cases j with
    | zero => simp [radius, offset]
    | succ j =>
      let a := radius (j + 1) (t + 1) / √2
      let b := √(9 + (t : ℝ)) / 2
      have sa : a ^ 2 = radius (j + 1) (t + 1) ^ 2 / 2 := by
        unfold a
        rw [div_pow, sq_sqrt (by norm_num)]
      have sb : b ^ 2 = (9 + (t : ℝ)) / 4 := by
        unfold b
        rw [div_pow, sq_sqrt (by positivity)]
        ring
      change (a + b) ^ 2 ≤ offset (j + 2) ^ 2 + 3 * t
      rcases j with _ | _ | k
      · have eq : a = 0 := by simp [a, radius]
        rw [eq, zero_add, show offset (0 + 2) = 3 by simp [offset]]
        linarith [Nat.cast_nonneg (α := ℝ) t]
      · have prev : radius 2 (t + 1) ^ 2 = (9 + (t + 1 : ℝ)) / 4 := by
          simp only [radius, zero_div, zero_add, div_pow]
          rw [sq_sqrt (by positivity), Nat.cast_add_one]
          ring
        rw [show offset (1 + 2) = 3 by simp [offset]]
        linarith [sq_nonneg (a - b)]
      · have prior := ih (t + 1)
        rw [Nat.cast_add_one] at prior
        have big : offset (k + 2 + 1) ^ 2 ≤ (29 / 5 : ℝ) ^ 2 := by
          unfold offset; split_ifs <;> norm_num
        rw [show offset (k + 2 + 2) = 29 / 5 by simp [offset]]
        linarith [sq_nonneg (2 * a - 5 * b)]

/-- In the central majority case the multiplier is `1 / √2`. -/
private theorem next_tail (closed : PermutationClosed s)
    (central : ∀ x ∈ s, 2 * x.val.count v = m + 1)
    {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) {bad : Finset (Panel m)} (within : bad ⊆ s)
    (fails : ∀ x ∈ bad, ∃ u ≤ m, √u ≤ a ∧ a / √2 + √z / 2 < √(x.shrink v 0 u)) :
    (bad.card : ℝ) ≤ s.card * (2 * exp (-z)) := by
  let n := min m ⌊a ^ 2⌋₊
  have fit : n ≤ m := min_le_left ..
  have le : √n ≤ a := (sqrt_le_left ha).mpr
    ((Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (sq_nonneg _)))
  refine full_deviation (t := m - n) closed (marked_bound v) hz within ?_
  intro x hx
  obtain ⟨u, hu, small, late⟩ := fails x hx
  have bound : u ≤ n := le_min hu (Nat.le_floor ((sqrt_le_left ha).mp small))
  have high := late.trans_le (sqrt_le_sqrt (Nat.cast_le.mpr (x.shrink_mono v 0 bound)))
  have pos : 0 < x.shrink v 0 n := by
    exact_mod_cast sqrt_pos.mp ((by positivity : 0 ≤ a / √2 + √z / 2).trans_lt high)
  have := x.shrink_le v 0 n
  exact ⟨by omega, fun tr => high.not_ge ((shrink_step (central x (within hx)) fit hz tr).trans
    (add_le_add_left (div_le_div_of_nonneg_right le (by positivity)) _))⟩

/-- The first `j` rounds fit in a deterministic square-root envelope
except for an `envelopeFactor * exp (-(9 + t))` fraction of central orders. -/
theorem envelope (closed : PermutationClosed s)
    (central : ∀ x ∈ s, 2 * x.val.count v = m + 1)
    (hj : 1 ≤ j) (t : ℕ) :
    (#{x ∈ s | √((m : ℝ) / 2 ^ j) + radius j t < √((x.shrink v 0)^[j] m : ℕ)} : ℝ) ≤
      s.card * (envelopeFactor * exp (-(9 + (t : ℝ)))) := by
  apply envelope_tail s (fun i l x =>
    √((m : ℝ) / 2 ^ i) + radius i l < √((x.shrink v 0)^[i] m : ℕ)) 9 _ _ hj t
  · intro l x hx
    have eq := central x hx
    simp only [Function.iterate_one, shrink, marks, Nat.sub_self, List.drop_zero, Nat.sub_zero,
      pow_one, show radius 1 l = 0 by simp [radius], add_zero]
    apply not_lt.mpr
    apply sqrt_le_sqrt
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : max (m - x.val.count v) (x.val.count v - 1) * 2 ≤ m)
  · intro i hi l bad within fails
    let a := √((m : ℝ) / 2 ^ i) + radius i (l + 1)
    refine next_tail closed central (a := a) (z := 9 + (l : ℝ))
      (add_nonneg (sqrt_nonneg _) (radius_nonneg ..)) (by positivity) within ?_
    intro x hx
    obtain ⟨inside, late⟩ := fails x hx
    refine ⟨_, Function.iterate_le_id_of_le_id (x.shrink_le v 0) _ _, not_lt.mp inside, ?_⟩
    rw [Function.iterate_succ_apply'] at late
    refine lt_of_le_of_lt ?_ late
    unfold a
    rw [pow_succ, ← div_div, sqrt_div (by positivity : 0 ≤ (m : ℝ) / 2 ^ i),
      add_div, add_assoc]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact le_rfl

/-- A deterministic suffix length for the first `j` stages. The first condition
uses the initial batch alone. The second uses the square-root envelope. -/
def Covers (m e j h : ℕ) : Prop :=
  m / 2 ≤ h + e ∨
    ((m : ℝ) / 2 ^ j ≤ 1024 * (e + 1 : ℕ) ∧
      (√((m : ℝ) / 2 ^ j) + offset j) ^ 2 < (h + e + 1 : ℕ))

private theorem radius_gap (j t : ℕ) :
    radius j t ^ 2 ≤ offset j ^ 2 + 3 * t ∧ radius j t ≤ offset j + t / 2 := by
  have sq := radius_sq j t
  refine ⟨sq, ?_⟩
  by_cases first : j ≤ 1
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [radius, offset, ite_eq_left first, zero_add] <;> positivity
  have large : 3 ≤ offset j := by unfold offset; split_ifs <;> norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith)
  linarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) t), sq_nonneg (t : ℝ)]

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
    refine le_trans (mul_le_mul_of_nonneg_right envelopeFactor_bounds.2 (exp_pos _).le) ?_
    rw [neg_add, exp_add, show -(t : ℝ) = t * (-1 : ℝ) by ring, exp_natCast_mul, ← mul_assoc]
    exact mul_le_mul small (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_le_half t)
      (by positivity) (by norm_num)

end SameVerdict.Panel
