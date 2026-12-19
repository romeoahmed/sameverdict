module

public import SameVerdict.Rounds.Trajectory

import SameVerdict.Price

/-!
# Deadline and allowance certificates

Translate the residual by the allowance divided by the quota fraction.
Both tails now compare a geometric trajectory with a fixed threshold.
The gap between thresholds controls the number of possible integer rounds
at a chosen confidence level. Setting the translation to zero on the
upper side retains the small-allowance bound.
-/

@[expose] public section

noncomputable section

namespace SameVerdict.Cutoff

open Finset Real

variable (c : Cutoff) {m e r : ℕ} {s : Finset (Panel m)} {θ A z h : ℝ}

/-- Translating lengths by `e / ρ` absorbs an allowance of `e` in the drift. -/
def shift (m e : ℕ) := e / c.rate m

theorem shift_nonneg (pos : 0 < c.minimum m) (e : ℕ) : 0 ≤ c.shift m e :=
  div_nonneg (Nat.cast_nonneg _) (c.rate_pos pos).le

private theorem shift_eq (pos : 0 < c.minimum m) (e : ℕ) : c.rate m * c.shift m e = e :=
  mul_div_cancel₀ _ (c.rate_pos pos).ne'

/-- At round `r`, a bound strictly below `h + j(e + 1)` on the translated
distance guarantees completion in `j` further batches. This includes `j = 0`. -/
theorem deadline_tail (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    (hz : 0 ≤ z) (hh : 0 ≤ h) (credit : c.rate m * h ≤ e) {j : ℕ}
    (finish : (c.residualCenter m r h + c.upperError m A z) ^ 2 < h + j * (e + 1 : ℕ)) :
    (#{x ∈ s | r + j < c.rounds x e} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (c.upper_residual pos closed hθ ha reg hz hh credit r)
  intro x hx
  obtain ⟨mem, late⟩ := mem_filter.mp hx
  have lt : c.bought x e r + j * (e + 1) < c.stop x :=
    Nat.lt_of_not_ge fun h => late.not_ge (c.finish h)
  have le : j * (e + 1) ≤ c.stop x - 1 - c.bought x e r := by omega
  refine mem_filter.mpr ⟨mem, by omega, lt_of_not_ge fun hi => finish.not_ge ?_⟩
  rw [add_comm, ← Nat.cast_mul]
  exact (add_le_add_left (Nat.cast_le.mpr le) h).trans (sqrt_le_iff.mp hi).2

/-- Below this threshold an open position is unlikely to remain. -/
def finishThreshold (m e : ℕ) (A z : ℝ) := √(c.shift m e) - c.upperError m A z

/-- Above this threshold a critical suffix is likely to contain a mark. -/
def pendingThreshold (m e : ℕ) (z : ℝ) :=
  √(c.shift m (e + 1) + (√(z / 2) / c.rate m) ^ 2) + c.lowerError m (z + 1)

/-- With the full translation `e / ρ` no further batches are needed. -/
theorem finish_by (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    (hz : 0 ≤ z)
    (small : c.residualCenter m r (c.shift m e) < c.finishThreshold m e A z) :
    (#{x ∈ s | r < c.rounds x e} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  refine c.deadline_tail pos closed hθ ha reg hz (c.shift_nonneg pos e)
    (c.shift_eq pos e).le (r := r) (j := 0) ?_
  rw [Nat.cast_zero, zero_mul, add_zero]
  have a := c.ratio_pos m
  have := contractionRadius_nonneg (c.ratio_lt pos) (by positivity : 0 ≤ 2 * A) z
  apply (lt_sqrt (by unfold residualCenter upperError; positivity)).mp
  exact lt_sub_iff_add_lt.mp small

/-- At a critical tally, completion requires an empty deterministic suffix
or a failure of the translated lower envelope. -/
theorem early_finish (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (crit : ∀ x ∈ s, c.Critical x) (hz : 0 ≤ z)
    (large : c.pendingThreshold m e z < c.residualCenter m r (c.shift m (e + 1))) :
    (#{x ∈ s | c.rounds x e ≤ r} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  let H := c.shift m (e + 1)
  let L := c.residualCenter m r H - c.lowerError m (z + 1)
  let u := ⌈L ^ 2 - H⌉₊
  have ρ := c.rate_pos pos
  have hh : 0 ≤ H := c.shift_nonneg pos _
  have far : √(H + (√(z / 2) / c.rate m) ^ 2) < L := lt_sub_iff_add_lt.mpr large
  have big := (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans_lt far
  refine envelope_step
    (c.lower_residual pos closed crit (by positivity) hh (c.shift_eq pos (e + 1)).ge r) ?_
  intro bad within fails
  refine Panel.full_deviation (t := m - u) closed (marked_bound (c.mark m)) hz within ?_
  intro x hx
  obtain ⟨h, done⟩ := fails x hx
  obtain ⟨nonempty, fit, len⟩ := lower_anchor hh big (not_lt.mp h)
  have stop : c.stop x ≤ c.bought x e r := c.rounds_le_iff.mp done
  have openAt : m - u < m := by omega
  refine ⟨openAt, ?_⟩
  intro track
  have hit := crit x (within hx)
  have eq := (c.critical_gap hit openAt.le).2.mp (by omega)
  have le := (c.critical_tracks hit track openAt.le).1
  rw [eq, Nat.cast_zero, zero_add, Nat.sub_sub_self (by omega : u ≤ m)] at le
  have dist : (√(z / 2) / c.rate m) ^ 2 < u := by
    have lt := (sqrt_lt_sqrt_iff (by positivity)).mp (far.trans_le len)
    linarith only [lt]
  have lt := (div_lt_iff₀ ρ).mp ((lt_sqrt (by positivity)).mpr dist)
  have no := mul_lt_mul_of_pos_left lt (show 0 < √u by positivity)
  rw [← mul_assoc, mul_self_sqrt (Nat.cast_nonneg _)] at no
  linarith only [no, le]

open scoped Classical in
/-- At a critical tally, test early completion at allowance `f` and
late completion at `e`. If `e ≤ f`, the same good orders stay in the
round window at every allowance in between. -/
theorem critical_window (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (crit : ∀ x ∈ s, c.Critical x) (hz : 0 ≤ z) {k f : ℕ}
    (first : k = 0 ∨ c.pendingThreshold m f z < c.residualCenter m (k - 1) (c.shift m (f + 1)))
    (last : c.residualCenter m r (c.shift m e) < c.finishThreshold m e 0 z) :
    (#{x ∈ s | ∃ b ∈ Set.Icc e f, c.rounds x b < k ∨ r < c.rounds x b} : ℝ) ≤
      s.card * (2 * envelopeFactor * exp (-z)) := by
  have early : (#{x ∈ s | c.rounds x f < k} : ℝ) ≤
      s.card * (envelopeFactor * exp (-z)) := by
    cases k with
    | zero =>
      rw [filter_eq_empty_iff.mpr (fun _ _ => Nat.not_lt_zero _), card_empty, Nat.cast_zero]
      have := zero_lt_one.trans_le envelopeFactor_bounds.1
      positivity
    | succ n =>
      simpa only [Nat.lt_succ_iff, Nat.add_sub_cancel] using
        c.early_finish pos closed crit hz (first.resolve_left (Nat.succ_ne_zero _))
  have late := c.finish_by pos closed (by simp : (0 : ℝ) ∈ Set.Icc 0 1) le_rfl
    (fun x hx => c.binary_regular (crit x hx).1) hz last
  have cover : {x ∈ s | ∃ b ∈ Set.Icc e f, c.rounds x b < k ∨ r < c.rounds x b} ⊆
      {x ∈ s | c.rounds x f < k ∨ r < c.rounds x e} := by
    apply monotone_filter_right
    rintro x _ ⟨b, ⟨lo, hi⟩, miss⟩
    simp only [rounds_eq] at miss ⊢
    have mono := (c.decision m).rounds_antitone (Schedule.unit m) x
    exact miss.imp (lt_of_le_of_lt (mono hi)) (lt_of_lt_of_le · (mono lo))
  rw [filter_or] at cover
  refine (Nat.cast_le.mpr ((card_le_card cover).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  linarith only [early, late]

/-- If one geometric step crosses both thresholds, two adjacent round
counts cover the critical tally with probability at least `1 - 2 * envelopeFactor * exp(-z)`.
The first index depends only on the center and the pending threshold. -/
theorem two_rounds (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (crit : ∀ x ∈ s, c.Critical x) (hz : 0 ≤ z)
    (gap : c.ratio m * c.pendingThreshold m e z < c.finishThreshold m e 0 z) :
    ∃ k : ℕ, (#{x ∈ s | c.rounds x e < k ∨ k + 1 < c.rounds x e} : ℝ) ≤
      s.card * (2 * envelopeFactor * exp (-z)) := by
  let H := c.shift m (e + 1)
  have ρ := c.rate_pos pos
  have a := c.ratio_pos m
  have hh : 0 < H := by unfold H shift; positivity
  have large : 0 < c.pendingThreshold m e z := by
    have := contractionRadius_nonneg (c.ratio_lt pos) (le_refl 0) (z + 1)
    unfold pendingThreshold lowerError
    change 0 < √(H + _) + _
    positivity
  have some : ∃ i, c.residualCenter m i H ≤ c.pendingThreshold m e z := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one
      (by positivity : 0 < c.pendingThreshold m e z / √(m + H)) (c.ratio_lt pos)
    exact ⟨i, ((lt_div_iff₀ (by positivity)).mp hi).le⟩
  let k := Nat.find some
  have first : k = 0 ∨ c.pendingThreshold m e z < c.residualCenter m (k - 1) H := by
    by_cases zero : k = 0
    · exact Or.inl zero
    exact Or.inr (lt_of_not_ge (Nat.find_min some (by omega : k - 1 < k)))
  have last : c.residualCenter m (k + 1) (c.shift m e) < c.finishThreshold m e 0 z := by
    refine lt_of_le_of_lt ?_ gap
    rw [residualCenter, pow_succ', mul_assoc]
    have le : c.shift m e ≤ H :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) ρ.le
    apply mul_le_mul_of_nonneg_left _ a.le
    refine le_trans ?_ (Nat.find_spec some)
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_right le _)) (by positivity)
  refine ⟨k, ?_⟩
  simpa only [Set.Icc_self, Set.mem_singleton_iff, exists_eq_left] using
    c.critical_window pos closed crit hz first last

end SameVerdict.Cutoff
