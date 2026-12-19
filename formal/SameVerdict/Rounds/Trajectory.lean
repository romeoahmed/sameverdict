module

public import SameVerdict.Rounds.Contraction
public import SameVerdict.Rounds.Gaps

/-!
# Rounds with unit prices and no capacity constraint

Translate remaining lengths by `h` before taking square roots. In one
step the deterministic drift gains `rate * h`, which can cancel the full
allowance. Only the sampling and tie errors accumulate across rounds.
-/

@[expose] public section

namespace SameVerdict.Cutoff

variable (c : Cutoff) {m e r i j : ℕ} {x : Panel m}

/-- Number of votes bought through round i. -/
def bought (x : Panel m) (e i : ℕ) : ℕ := c.trace (Schedule.unit m) e i x

theorem bought_le (x : Panel m) (e i : ℕ) : c.bought x e i ≤ m :=
  (c.trace_legal (Schedule.unit m) m e).bound i x

theorem bought_mono (le : i ≤ j) : c.bought x e i ≤ c.bought x e j :=
  c.trace_mono (Schedule.unit m) le

theorem bought_next (pending : c.bought x e i < c.stop x) :
    c.bought x e (i + 1) = min m (c.bought x e i +
      c.gap (x.val.take (c.bought x e i)) (m - c.bought x e i) + e) := by
  have le := c.bought_le x e i
  have openAt := Nat.not_le.mpr pending
  rw [stop_le_iff, known_iff] at openAt
  change c.dispatch (Schedule.unit m) m e i (x.val.take (c.bought x e i)) = _
  simp only [dispatch, List.length_take, x.property, Nat.min_eq_left le, ite_eq_right openAt,
    Schedule.unit_endpoint]

/-- After any round, each further order advances by at least e+1 or finishes. -/
theorem finish (enough : c.stop x ≤ c.bought x e i + j * (e + 1)) :
    c.rounds x e ≤ i + j := by
  rw [rounds_le_iff, ← bought]
  induction j generalizing i with
  | zero => simpa using enough
  | succ j ih =>
    by_cases done : c.stop x ≤ c.bought x e i
    · exact done.trans (c.bought_mono (by omega))
    rw [show i + (j + 1) = i + 1 + j by omega]
    apply ih
    rw [c.bought_next (Nat.lt_of_not_ge done)]
    rw [Nat.succ_mul] at enough
    rw [stop_le_iff, known_iff] at done
    have := c.stop_le x
    omega

noncomputable section

open Finset Real

variable {θ A b z h : ℝ} {s : Finset (Panel m)}

/-- The square root of the distance contracts by this factor. -/
def ratio (m : ℕ) := √(1 - c.rate m)

theorem ratio_pos (m : ℕ) : 0 < c.ratio m :=
  sqrt_pos.mpr (by linarith [c.rate_le m])

theorem ratio_lt (pos : 0 < c.minimum m) : c.ratio m < 1 := by
  have := c.rate_pos pos
  exact (sqrt_lt' zero_lt_one).mpr (by linarith)

theorem ratio_sq (m : ℕ) : c.ratio m ^ 2 = 1 - c.rate m :=
  sq_sqrt (by linarith [c.rate_le m])

/-- Deterministic center on the translated square-root scale. -/
def residualCenter (m r : ℕ) (h : ℝ) := c.ratio m ^ r * √(m + h)

theorem residualCenter_sq (m r : ℕ) (hh : 0 ≤ h) :
    c.residualCenter m r h ^ 2 = (1 - c.rate m) ^ r * (m + h) := by
  rw [residualCenter, mul_pow, ← pow_mul, mul_comm r, pow_mul, ratio_sq,
    sq_sqrt (by positivity)]

/-- A lower bound on purchases gives an upper bound on the remaining
distance. Test the gap at that lower bound, which need not be a checkpoint. -/
private theorem upper_step {n t : ℕ} (openAt : n < c.stop x) (ha : 0 ≤ A)
    (reg : c.Regular x θ A) (hb : 0 ≤ b) (track : x.Tracks (weight θ) n t b)
    (hh : 0 ≤ h) (credit : c.rate m * h ≤ e) (prior : t ≤ c.bought x e i)
    (lt : c.bought x e i < n) (pending : c.bought x e (i + 1) ≤ n) :
    √((n - c.bought x e (i + 1) : ℕ) + h) ≤
      c.ratio m * √((n - t : ℕ) + h) + (2 * A + b) / (2 * c.ratio m) := by
  have early := prior.trans_lt lt
  have enough := c.progress openAt ha reg track early
  have mono := ((c.decision m).staircase x prior).1
  rw [c.earliest_eq (early.trans openAt), c.earliest_eq (lt.trans openAt)] at mono
  have diff : n - c.bought x e (i + 1) + c.gap (x.val.take t) (m - t) + e ≤ n - t := by
    have := c.bought_next (lt.trans openAt)
    have := c.stop_le x
    omega
  have bound := (Nat.cast_le (α := ℝ)).mpr diff
  rw [Nat.cast_add, Nat.cast_add] at bound
  apply sqrt_step (c.ratio_pos _) (by positivity) (by positivity)
  rw [ratio_sq]
  have le := sqrt_le_sqrt (le_add_of_nonneg_right hh (a := ((n - t : ℕ) : ℝ)))
  linarith only [enough, bound, credit, mul_le_mul_of_nonneg_left le
    (by positivity : 0 ≤ 2 * A + b)]

/-- On a critical histogram a prefix cannot force more purchases than
the number of marks left, plus the allowance. -/
private theorem affordable {t : ℕ} (crit : c.Critical x) (fit : t ≤ m)
    (prior : c.bought x e i ≤ t) :
    c.bought x e (i + 1) ≤ t + c.remaining x t + e := by
  have step := (c.audit (.unit m) m e).safe_of_legal
    (c.audit (.unit m) m e).greedy_legal i x
  rw [← trace_eq_greedy, Decision.safe_iff, Schedule.unit_endpoint] at step
  have mono := ((c.decision m).staircase x prior).1
  have le : (c.decision m).earliest x t ≤ t + c.remaining x t := by
    by_cases done : c.stop x ≤ t
    · exact ((c.decision m).earliest_le rfl).trans (done.trans (Nat.le_add_right ..))
    rw [c.earliest_eq (Nat.lt_of_not_ge done)]
    exact Nat.add_le_add_left (c.critical_gap crit fit).1 _
  exact (step.trans (min_le_right ..)).trans (Nat.add_le_add_right (mono.trans le) e)

private theorem lower_step {t : ℕ} (crit : c.Critical x) (hb : 0 ≤ b)
    (track : x.Tracks (marked (c.mark m)) m t b) (fit : t ≤ m) (prior : c.bought x e i ≤ t)
    (hh : 0 ≤ h) (credit : (e + 1 : ℕ) ≤ c.rate m * h) :
    c.ratio m * √((m - t : ℕ) + h) ≤ √((m - c.bought x e (i + 1) : ℕ) + h) +
      b / c.ratio m := by
  have pay : m - t ≤ m - c.bought x e (i + 1) + c.remaining x t + e := by
    have := c.affordable crit fit prior
    omega
  have bound := (Nat.cast_le (α := ℝ)).mpr pay
  simp only [Nat.cast_add] at bound
  have count := (c.critical_tracks crit track fit).2
  apply sqrt_step_rev (c.ratio_pos m) (by positivity) (by positivity) hb
  rw [ratio_sq]
  rw [Nat.cast_add_one] at credit
  have le := sqrt_le_sqrt (le_add_of_nonneg_right hh (a := ((m - t : ℕ) : ℝ)))
  linarith only [bound, count, credit, mul_le_mul_of_nonneg_left le hb]

/-- Error above the center for regular panels. -/
def upperError (m : ℕ) (A z : ℝ) :=
  contractionRadius (c.ratio m) (2 * A) z / (2 * c.ratio m)

/-- Error below the center for a critical panel. -/
def lowerError (m : ℕ) (z : ℝ) := contractionRadius (c.ratio m) 0 z / c.ratio m

private theorem upper_advance (pos : 0 < c.minimum m) (hz : 0 ≤ z) (A h : ℝ) (i : ℕ) :
    c.ratio m * (c.residualCenter m i h + c.upperError m A (z + 1)) +
      (2 * A + √(z / 2)) / (2 * c.ratio m) ≤
      c.residualCenter m (i + 1) h + c.upperError m A z := by
  have a := c.ratio_pos m
  rw [upperError, upperError, residualCenter, residualCenter, pow_succ',
    mul_assoc, mul_add, add_assoc, add_le_add_iff_left, ← mul_div_assoc, ← add_div, ← add_assoc]
  exact div_le_div_of_nonneg_right
    (contractionRadius_step a.le (c.ratio_lt pos) (2 * A) hz) (by positivity)

private theorem upper_anchor {U : ℝ} {v : ℕ} (inside : √((v : ℝ) + h) ≤ U) :
    let u := ⌊U ^ 2 - h⌋₊
    v ≤ u ∧ √((u : ℝ) + h) ≤ U := by
  intro u
  obtain ⟨nn, small⟩ := sqrt_le_iff.mp inside
  have bound := le_sub_iff_add_le.mpr small
  exact ⟨Nat.le_floor bound, (sqrt_le_left nn).mpr
    (le_sub_iff_add_le.mp (Nat.floor_le ((Nat.cast_nonneg _).trans bound)))⟩

/-- The remaining distance to the last open prefix, on orders still pending.
Any translation with `ρh ≤ e` works, including zero at zero allowance. -/
theorem upper_residual (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    (hz : 0 ≤ z) (hh : 0 ≤ h) (credit : c.rate m * h ≤ e) (r : ℕ) :
    (#{x ∈ s | c.bought x e r < c.stop x ∧ c.residualCenter m r h + c.upperError m A z <
      √((c.stop x - 1 - c.bought x e r : ℕ) + h)} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  let B (i t : ℕ) := c.residualCenter m i h + c.upperError m A (z + t)
  let P (i t : ℕ) (x : Panel m) := c.bought x e i < c.stop x ∧
    B i t < √((c.stop x - 1 - c.bought x e i : ℕ) + h)
  suffices le : (#{x ∈ s | P r 0 x} : ℝ) ≤
      s.card * (envelopeFactor * exp (-(z + (0 : ℕ)))) by
    simpa [P, B] using le
  have a := c.ratio_pos m
  apply envelope_tail s P z _ _ (Nat.zero_le r)
  · intro t x _ fails
    have fit : c.stop x - 1 - c.bought x e 0 ≤ m := by have := c.stop_le x; omega
    have := contractionRadius_nonneg (c.ratio_lt pos) (by positivity : 0 ≤ 2 * A) (z + t)
    apply fails.2.not_ge
    unfold B upperError residualCenter
    rw [pow_zero, one_mul]
    exact (sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr fit) h)).trans
      (le_add_of_nonneg_right (by positivity))
  · intro i _ t bad within fails
    let u := ⌊B i (t + 1) ^ 2 - h⌋₊
    apply Panel.stopped_deviation c closed (weight_bound hθ) (by positivity) within u
    intro x hx n
    obtain ⟨prev, pending, high⟩ := fails x hx
    have lt : c.bought x e i < n := by
      by_contra! h
      have done : c.rounds x e ≤ i + 1 := c.finish (by unfold n at h; simp; omega)
      exact pending.not_ge (c.rounds_le_iff.mp done)
    have openAt : n < c.stop x := by unfold n; omega
    have inside : √((n - c.bought x e i : ℕ) + h) ≤ B i (t + 1) :=
      not_lt.mp fun l => prev ⟨lt.trans openAt, l⟩
    obtain ⟨prior, fitted⟩ := upper_anchor inside
    refine ⟨by omega, ?_⟩
    intro track
    have step := c.upper_step openAt ha (reg x (within hx)) (sqrt_nonneg _) track hh credit
      (show n - u ≤ c.bought x e i by omega) lt (by unfold n; omega)
    have clip : n - (n - u) ≤ u := by omega
    have bound := (sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr clip) h)).trans fitted
    apply high.not_ge
    refine step.trans ((add_le_add_left (mul_le_mul_of_nonneg_left bound a.le) _).trans ?_)
    unfold B
    rw [Nat.cast_add_one, ← add_assoc]
    exact c.upper_advance pos (by positivity) A h i

private theorem lower_advance (pos : 0 < c.minimum m) (hz : 0 ≤ z) (h : ℝ) (i : ℕ) :
    c.residualCenter m (i + 1) h - c.lowerError m z + √(z / 2) / c.ratio m ≤
      c.ratio m * (c.residualCenter m i h - c.lowerError m (z + 1)) := by
  have a := c.ratio_pos m
  have le := div_le_div_of_nonneg_right
    (contractionRadius_step a.le (c.ratio_lt pos) 0 hz) a.le
  rw [add_zero, add_div, mul_div_cancel_left₀ _ a.ne'] at le
  rw [lowerError, lowerError, residualCenter, residualCenter, pow_succ',
    mul_sub, mul_div_cancel₀ _ a.ne']
  linarith only [le]

/-- Round a positive translated lower bound up to a deterministic suffix.
Both the lower trajectory and the terminal mark test use this length. -/
theorem lower_anchor {L : ℝ} {v : ℕ} (hh : 0 ≤ h) (big : √h < L)
    (prior : L ≤ √((v : ℝ) + h)) :
    let u := ⌈L ^ 2 - h⌉₊
    0 < u ∧ u ≤ v ∧ L ≤ √((u : ℝ) + h) := by
  intro u
  have pos := (sqrt_nonneg _).trans_lt big
  refine ⟨Nat.ceil_pos.mpr (sub_pos.mpr ((sqrt_lt hh pos.le).mp big)), ?_, ?_⟩
  · exact Nat.ceil_le.mpr (sub_le_iff_le_add.mpr ((le_sqrt' pos).mp prior))
  · exact le_sqrt_of_sq_le (sub_le_iff_le_add.mp (Nat.le_ceil _))

/-- A critical suffix can lose at most `E = e + 1` votes in excess of
its expected mark count and sampling error. Translate by `E / ρ`. -/
theorem lower_residual (pos : 0 < c.minimum m) (closed : PermutationClosed s)
    (crit : ∀ x ∈ s, c.Critical x) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (credit : (e + 1 : ℕ) ≤ c.rate m * h) (r : ℕ) :
    (#{x ∈ s | √((m - c.bought x e r : ℕ) + h) <
      c.residualCenter m r h - c.lowerError m z} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  let B (i t : ℕ) := c.residualCenter m i h - c.lowerError m (z + t)
  let P (i t : ℕ) (x : Panel m) := √((m - c.bought x e i : ℕ) + h) < B i t
  suffices le : (#{x ∈ s | P r 0 x} : ℝ) ≤
      s.card * (envelopeFactor * exp (-(z + (0 : ℕ)))) by
    simpa [P, B] using le
  have a := c.ratio_pos m
  apply envelope_tail s P z _ _ (Nat.zero_le r)
  · intro t x _
    have := contractionRadius_nonneg (c.ratio_lt pos) (le_refl 0) (z + t)
    unfold P B lowerError residualCenter
    simp only [pow_zero, one_mul, bought, trace, Nat.sub_zero]
    exact not_lt.mpr (sub_le_self _ (by positivity))
  · intro i _ t bad within fails
    let u := ⌈B i (t + 1) ^ 2 - h⌉₊
    apply Panel.full_deviation (t := m - u) closed (marked_bound (c.mark m))
      (by positivity) within
    intro x hx
    obtain ⟨prev, high⟩ := fails x hx
    have advance : B (i + 1) t + √((z + t) / 2) / c.ratio m ≤
        c.ratio m * B i (t + 1) := by
      unfold B
      rw [Nat.cast_add_one t, ← add_assoc z]
      exact c.lower_advance pos (by positivity) h i
    have big : √h < B i (t + 1) := by
      have le : √h ≤ √((m - c.bought x e (i + 1) : ℕ) + h) :=
        sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have lt := (le.trans_lt high).trans_le
        ((le_add_of_nonneg_right (by positivity)).trans advance)
      exact lt.trans_le (mul_le_of_le_one_left
        (pos_of_mul_pos_right ((sqrt_nonneg _).trans_lt lt) a.le).le (c.ratio_lt pos).le)
    obtain ⟨nonempty, fit, large⟩ := lower_anchor hh big (not_lt.mp prev)
    refine ⟨by omega, ?_⟩
    intro track
    have step := c.lower_step (crit x (within hx)) (sqrt_nonneg _) track (by omega)
      (show c.bought x e i ≤ m - u by omega) hh credit
    rw [Nat.sub_sub_self (by omega : u ≤ m)] at step
    have le := advance.trans ((mul_le_mul_of_nonneg_left large a.le).trans step)
    exact high.not_ge ((add_le_add_iff_right _).mp le)

end
end SameVerdict.Cutoff
