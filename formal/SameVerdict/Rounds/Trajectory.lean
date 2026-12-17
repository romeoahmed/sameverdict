module

public import SameVerdict.Rounds.Gaps

/-!
# Rounds with unit prices and no capacity constraint

The upper bound tracks the distance to the last open position. On a critical
histogram the lower bound tracks the number of unread positions instead.
Both use the same geometric ratio and hold at *every* round of the run.
-/

@[expose] public section

namespace SameVerdict.Cutoff

variable (c : Cutoff) {m e r i j : ℕ} {x : Panel m}

/-- Number of votes bought through round i. -/
def bought (x : Panel m) (e i : ℕ) : ℕ := c.trace (Schedule.unit m) e i x

theorem bought_le (x : Panel m) (e i : ℕ) : c.bought x e i ≤ m :=
  (c.trace_legal (Schedule.unit m) m e).bound i x

theorem bought_mono (le : i ≤ j) : c.bought x e i ≤ c.bought x e j := by
  rw [bought, bought, trace_eq_greedy]
  exact Audit.greedy_mono _ le x

theorem bought_next (pending : c.bought x e i < c.stop x) :
    c.bought x e (i + 1) = min m (c.bought x e i +
      c.gap (x.val.take (c.bought x e i)) (m - c.bought x e i) + e) := by
  have le := c.bought_le x e i
  have openAt := Nat.not_le.mpr pending
  rw [stop_le_iff, known_iff] at openAt
  change c.dispatch (Schedule.unit m) m e i (x.val.take (c.bought x e i)) = _
  simp only [dispatch, List.length_take, x.property, Nat.min_eq_left le, ite_eq_right openAt,
    Schedule.unit_endpoint]

/-- First decisive feedback round, including zero for a constant rule. -/
def rounds (x : Panel m) (e : ℕ) : ℕ :=
  first m fun r => c.stop x ≤ c.bought x e r

theorem rounds_le_iff : c.rounds x e ≤ r ↔ c.stop x ≤ c.bought x e r :=
  first_le_iff (fun le done => done.trans (c.bought_mono le))
    (c.trace_finishes (Schedule.unit m) x e)

/-- After any round, each further order advances by at least e+1 or finishes. -/
theorem finish (enough : c.stop x ≤ c.bought x e i + j * (e + 1)) :
    c.rounds x e ≤ i + j := by
  rw [rounds_le_iff]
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

variable {θ A b : ℝ}

/-- One step of the linearized trajectory has multiplier (1 − ρ)^(1/4). -/
def ratio (m : ℕ) := root (1 - c.rate m)

theorem ratio_lt (pos : 0 < c.minimum m) : c.ratio m < 1 := by
  have := c.rate_pos pos
  unfold ratio
  rw [← pow_lt_pow_iff_left₀ (root_nonneg _) zero_le_one (by decide : 4 ≠ 0),
    root_four (by linarith [c.rate_le m]), one_pow]
  linarith

theorem ratio_pow (m r : ℕ) :
    (c.ratio m ^ r * root m) ^ 4 = (1 - c.rate m) ^ r * m := by
  rw [ratio, mul_pow, ← pow_mul, mul_comm r, pow_mul, root_four (Nat.cast_nonneg m),
    root_four (by linarith [c.rate_le m])]

private theorem upper_step {n : ℕ} (openAt : n < c.stop x) (ha : 0 ≤ A)
    (reg : c.Regular x θ A) (hb : 1 ≤ b) (track : x.Tracks (weight θ) n b) (e i : ℕ) :
    root (n - c.bought x e (i + 1) : ℕ) ≤
      c.ratio m * root (n - c.bought x e i : ℕ) + 2 * (5 * b + 2 * A) := by
  have pos := c.rate_pos (Nat.pos_of_ne_zero fun zero => by
    have := (c.minimum_zero_iff x).mp zero
    omega)
  apply root_upper (by linarith [c.rate_le m]) (by linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith)
  have nn : 0 ≤ 1 - c.rate m := by linarith [c.rate_le m]
  have nonneg := root_nonneg ((n - c.bought x e i : ℕ) : ℝ)
  by_cases finish : n ≤ c.bought x e (i + 1)
  · rw [Nat.sub_eq_zero_of_le finish, Nat.cast_zero]
    have : 0 ≤ b := by linarith
    positivity
  have lt := (c.bought_mono (show i ≤ i + 1 by omega)).trans_lt (Nat.lt_of_not_ge finish)
  have enough := c.progress openAt ha reg track lt
  have diff : n - c.bought x e (i + 1) +
      c.gap (x.val.take (c.bought x e i)) (m - c.bought x e i) ≤ n - c.bought x e i := by
    have := c.bought_next (lt.trans openAt)
    have := c.stop_le x
    omega
  have bound := (Nat.cast_le (α := ℝ)).mpr diff
  rw [Nat.cast_add] at bound
  linarith only [enough, bound]

/-- High-probability upper certificate. Only the score deviation is random. -/
theorem upper_rounds (pos : 0 < c.minimum m) (ha : 0 ≤ A)
    (reg : c.Regular x θ A) (hb : 1 ≤ b)
    (track : x.Tracks (weight θ) (c.stop x - 1) b)
    (enough : (c.ratio m ^ r * root m + 2 * (5 * b + 2 * A) / (1 - c.ratio m)) ^ 4 <
      (j : ℝ) * (e + 1 : ℕ)) :
    c.rounds x e ≤ r + j := by
  let n := c.stop x - 1
  have openAt : n < c.stop x := by have := c.minimum_le x; unfold n; omega
  let u (i : ℕ) := root (n - c.bought x e i : ℕ)
  have ra : 0 ≤ c.ratio m := root_nonneg _
  have bound := drift ra (c.ratio_lt pos) (by linarith : 0 ≤ 2 * (5 * b + 2 * A))
    u (c.upper_step openAt ha reg hb track e) r
  have init : u 0 ≤ root m := root_mono (Nat.cast_le.mpr (by
    have := c.stop_le x
    omega))
  have le := bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left init (pow_nonneg ra r)) _)
  have pow := pow_le_pow_left₀ (root_nonneg _) le 4
  rw [root_four (Nat.cast_nonneg _)] at pow
  have steps : n - c.bought x e r < j * (e + 1) := by exact_mod_cast pow.trans_lt enough
  exact c.finish (by unfold n at steps; omega)

private theorem lower_step (crit : c.Critical x) (hb : 1 ≤ b)
    (track : x.Tracks (c.marked m) m b) (e i : ℕ) :
    c.ratio m * root (m - c.bought x e i : ℕ) ≤
      root (m - c.bought x e (i + 1) : ℕ) + (10 * b + root (e + 1 : ℕ)) := by
  have bound : m - c.bought x e i ≤
      m - c.bought x e (i + 1) + c.remaining x (c.bought x e i) + e := by
    by_cases done : c.stop x ≤ c.bought x e i
    · have same := (c.audit (Schedule.unit m) m e).greedy_stops (n := i) (x := x)
      rw [c.decided_iff, ← trace_eq_greedy] at same
      have := same done
      unfold bought
      omega
    have := c.bought_next (Nat.lt_of_not_ge done)
    have := (c.critical_gap crit (c.bought_le x e i)).1
    omega
  have step := (Nat.cast_le (α := ℝ)).mpr bound
  simp only [Nat.cast_add] at step
  have upper := (abs_le.mp (c.critical_tracks crit track (c.bought_le x e i))).2
  have rate : 0 ≤ c.rate m := by unfold rate; positivity
  have lin := root_lower (by linarith [c.rate_le m] : 1 / 2 ≤ 1 - c.rate m)
    (by linarith) (Nat.cast_nonneg (m - c.bought x e i))
    (add_nonneg (Nat.cast_nonneg (m - c.bought x e (i + 1))) (Nat.cast_nonneg (e + 1)))
    (by linarith : 0 ≤ 5 * b) (by rw [Nat.cast_add_one]; linarith only [step, upper])
  unfold ratio
  linarith only [lin, root_add_le (Nat.cast_nonneg (m - c.bought x e (i + 1)))
    (Nat.cast_nonneg (e + 1))]

private theorem last_unread (pos : 0 < c.minimum m) (crit : c.Critical x)
    (hb : 1 ≤ b) (track : x.Tracks (c.marked m) m b) (done : c.rounds x e ≤ r) :
    root (m - c.bought x e r : ℕ) ≤ 6 * b / (1 - c.ratio m) := by
  let u : ℝ := (m - c.bought x e r : ℕ)
  have le := c.bought_le x e r
  have zero := (c.critical_gap crit le).2.mp (c.rounds_le_iff.mp done)
  have lower := (abs_le.mp (c.critical_tracks crit track le)).1
  rw [zero, Nat.cast_zero] at lower
  have rate := c.rate_pos pos
  have small := c.ratio_lt pos
  have ra : 0 ≤ c.ratio m := root_nonneg _
  have loss : 1 - c.ratio m ≤ c.rate m := by
    have h : c.ratio m ^ 4 ≤ c.ratio m := pow_le_of_le_one ra small.le (by decide)
    rw [ratio, root_four (by linarith [c.rate_le m])] at h
    unfold ratio
    linarith
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  rcases le.eq_or_lt with eq | lt
  · rw [eq, Nat.sub_self, Nat.cast_zero, root_zero]
    linarith
  have big : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ m - c.bought x e r)
  have h : 1 ≤ root u := root_one ▸ root_mono big
  have pow := one_le_pow₀ h (n := 3)
  apply le_of_mul_le_mul_right _ (show 0 < root u ^ 3 by linarith)
  have comp := mul_le_mul_of_nonneg_right loss (pow_nonneg (root_nonneg u) 4)
  change -(1 + 5 * b * root u ^ 3) ≤ 0 - c.rate m * u at lower
  change root u * _ * _ ≤ _
  linarith only [comp, one_le_mul_of_one_le_of_one_le hb pow, lower,
    congrArg (c.rate m * ·) (root_four (by linarith : 0 ≤ u))]

/-- Conversely a critical panel cannot finish too early. This compares
the actual decision round with the same geometric trajectory. -/
theorem lower_rounds (pos : 0 < c.minimum m) (crit : c.Critical x)
    (hb : 1 ≤ b) (track : x.Tracks (c.marked m) m b) (done : c.rounds x e ≤ r) :
    c.ratio m ^ r * root m ≤ (16 * b + root (e + 1 : ℕ)) / (1 - c.ratio m) := by
  let f (i : ℕ) := c.ratio m ^ i * root m - root (m - c.bought x e i : ℕ)
  have start : f 0 = 0 := by simp [f, bought, trace]
  have nn := root_nonneg ((e + 1 : ℕ) : ℝ)
  have le := drift (show 0 ≤ c.ratio m from root_nonneg _) (c.ratio_lt pos)
    (by linarith : 0 ≤ 10 * b + root (e + 1 : ℕ)) f (fun i => by
      unfold f
      rw [pow_succ']
      linarith only [c.lower_step crit hb track e i]) r
  rw [start, mul_zero, zero_add] at le
  have last := c.last_unread pos crit hb track done
  unfold f at le
  rw [show 16 * b + root (e + 1 : ℕ) = 6 * b + (10 * b + root (e + 1 : ℕ)) by ring, add_div]
  linarith only [le, last]

end
end SameVerdict.Cutoff
