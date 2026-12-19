module

public import SameVerdict.Counting.Population
public import SameVerdict.Rounds.Tails

import SameVerdict.Rounds.Paths

/-!
# Pricing a deadline under a uniform shuffle

The least allowance is a threshold because raising the budget can only
shorten the review. The same inverse function converts both probability
bounds to budget tests. Its slope controls the error in the square root
of the least integer allowance, uniformly over positive deadlines.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

/-- Invert the translated comparison for a fixed horizon. The same signed
error handles both the regular deadline and critical early completion. -/
def budgetRoot (t M d : ℝ) := (d + t * √((1 - t ^ 2) * M + d ^ 2)) / (1 - t ^ 2)

variable {t M : ℝ}

/-- A contraction subtracted from the identity has slope at least `1 - t`. -/
theorem budget_slope (ht : 0 ≤ t) (hM : 0 ≤ M) {x y : ℝ} (le : x ≤ y) :
    (1 - t) * (y - x) ≤ (y - t * √(M + y ^ 2)) - (x - t * √(M + x ^ 2)) := by
  have diff := sub_nonneg.mpr le
  have near : x ≤ √(M + x ^ 2) := le_sqrt_of_sq_le (le_add_of_nonneg_left hM)
  have step : √(M + y ^ 2) ≤ √(M + x ^ 2) + (y - x) := by
    apply (sqrt_le_left (by positivity)).mpr
    rw [add_sq, sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right near diff]
  linarith only [mul_le_mul_of_nonneg_left step ht]

/-- Substitute the inverse into the signed comparison. -/
theorem budgetRoot_eq (ht : 0 ≤ t) (lt : t < 1) (hM : 0 ≤ M) (d : ℝ) :
    budgetRoot t M d - t * √(M + budgetRoot t M d ^ 2) = d := by
  let Y := √((1 - t ^ 2) * M + d ^ 2)
  have pos : 0 < 1 - t ^ 2 := by nlinarith
  have sq : Y ^ 2 = (1 - t ^ 2) * M + d ^ 2 := sq_sqrt (by positivity)
  have nn : 0 ≤ Y + t * d := by
    rw [← neg_le_iff_add_nonneg]
    apply le_sqrt_of_sq_le
    linarith only [mul_nonneg pos.le hM, mul_nonneg pos.le (sq_nonneg d)]
  have norm : √(M + budgetRoot t M d ^ 2) = (Y + t * d) / (1 - t ^ 2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity), budgetRoot]
    change M + ((d + t * Y) / (1 - t ^ 2)) ^ 2 = _
    field_simp
    linarith only [congrArg ((1 - t ^ 2) * ·) sq]
  rw [norm, budgetRoot]
  unfold Y
  field_simp
  ring

/-- The zero-error crossing gives the leading budget. -/
theorem budgetRoot_zero_sq (ht : 0 ≤ t) (lt : t < 1) (hM : 0 ≤ M) :
    budgetRoot t M 0 ^ 2 = t ^ 2 * M / (1 - t ^ 2) := by
  have eq := congrArg (· ^ 2) (sub_eq_zero.mp (budgetRoot_eq ht lt hM 0))
  rw [mul_pow, sq_sqrt (by positivity)] at eq
  rw [eq_div_iff (by nlinarith : 1 - t ^ 2 ≠ 0)]
  linarith only [eq]

/-- Compare a proposed allowance with the root in either direction.
Both tests are strict. Neither certifies a budget at equality. -/
theorem budgetRoot_compare (ht : 0 ≤ t) (lt : t < 1) (hM : 0 ≤ M) (x d : ℝ) :
    (budgetRoot t M d < x ↔ t * √(M + x ^ 2) + d < x) ∧
    (x < budgetRoot t M d ↔ x < t * √(M + x ^ 2) + d) := by
  have mono : StrictMono (fun x : ℝ => x - t * √(M + x ^ 2)) := fun _ _ le =>
    sub_pos.mp ((mul_pos (sub_pos.mpr lt) (sub_pos.mpr le)).trans_le (budget_slope ht hM le.le))
  have eq := budgetRoot_eq ht lt hM d
  rw [← mono.lt_iff_lt (a := budgetRoot t M d) (b := x),
    ← mono.lt_iff_lt (a := x) (b := budgetRoot t M d), eq]
  simp [lt_sub_iff_add_lt, sub_lt_iff_lt_add, add_comm d]

namespace Cutoff

/-- A critical order can attain the hard deadline on every schedule at once. -/
theorem critical_hard (c : Cutoff) {m : ℕ} (pos : 0 < c.minimum m) :
    ∃ x ∈ c.criticalSet m, ∀ (S : Schedule) (e r : ℕ),
      c.rounds x e S ≤ r ↔ m ≤ S.checkpoint m (c.minimum m) e r := by
  have fit := c.minimum_le_size m
  have path := anchor_path (w := 0) (d := c.minimum m) (s := m) le_rfl
    (by omega) (Nat.zero_le _) le_rfl fit (by rw [minimum_eq]; omega) (by omega)
  let yes := decide (c.atCount m ≤ m + 1 - c.atCount m)
  obtain ⟨x, side, binary, last, eq⟩ := c.realize path yes (.inl (by
    simp only [yes, deciding, decide_eq_true_eq]
    split <;> omega))
  have count := c.wins_at_stop x (by omega)
  simp only [last, List.take_of_length_le x.property.le, binary, side, Nat.sub_zero, yes,
    decide_eq_true_eq] at count
  have crit : c.Critical x := by
    refine ⟨binary, ?_⟩
    have := Vote.counts x.val
    rw [x.property] at this
    rw [minimum_eq, mark]
    split <;> split at count <;> omega
  have tight : (c.decision m).Tight x (c.minimum m) := by
    refine ⟨last, fun t lt => ?_⟩
    rw [eq t lt.le]
    unfold anchor
    omega
  refine ⟨x, (c.mem_criticalSet x).mpr crit, fun S e r => ?_⟩
  rw [c.rounds_eq, Decision.rounds_le_iff, Decision.greedy_iff,
    (c.decision m).tight_iff S pos tight]

variable (c : Cutoff) {m r : ℕ} {s : Finset (Panel m)} {θ A : ℝ}

/-- Invert both threshold tests at a prescribed positive deadline.
The second test removes the length needed to ensure a surviving mark.
It can only bind when that length is less than the panel size. -/
theorem budget_thresholds (pos : 0 < c.minimum m) (hr : 0 < r) (e : ℕ) (A z : ℝ) :
    let t := c.ratio m ^ r
    let Z := (√(z / 2) / c.rate m) ^ 2
    let H := c.shift m (e + 1)
    (budgetRoot t m (c.upperError m A z) < √(c.shift m e) ↔
      c.residualCenter m r (c.shift m e) < c.finishThreshold m e A z) ∧
    (Z ≤ m → (√(H + Z) < budgetRoot t (m - Z) (-c.lowerError m (z + 1)) ↔
      c.pendingThreshold m e z < c.residualCenter m r H)) := by
  intro t Z H
  have nn : 0 ≤ t := pow_nonneg (c.ratio_pos m).le _
  have lt : t < 1 := pow_lt_one₀ (c.ratio_pos m).le (c.ratio_lt pos) hr.ne'
  have hh : 0 ≤ H := c.shift_nonneg pos _
  constructor
  · rw [(budgetRoot_compare nn lt (Nat.cast_nonneg m) _ _).1,
      sq_sqrt (c.shift_nonneg pos _), finishThreshold, lt_sub_iff_add_lt]
    rfl
  · intro fit
    have eq : (m - Z) + (H + Z) = m + H := by ring
    rw [(budgetRoot_compare nn lt (sub_nonneg.mpr fit) _ _).2,
      sq_sqrt (add_nonneg hh (sq_nonneg _)), eq, ← sub_eq_add_neg, lt_sub_iff_add_lt]
    rfl

/-- One budget center for all positive deadlines. The two widths remain
bounded independently of `m` and `r` when the quota fraction stays away from zero.
Combine with `finish_by` and `early_finish` for the probability bounds. -/
theorem budget_band (pos : 0 < c.minimum m) (hr : 0 < r) (e : ℕ) (ha : 0 ≤ A) (z : ℝ) :
    let t := c.ratio m ^ r
    let X := budgetRoot t m 0
    let H := c.shift m (e + 1)
    (c.upperError m A z < (1 - t) * (√(c.shift m e) - X) →
      c.residualCenter m r (c.shift m e) < c.finishThreshold m e A z) ∧
    (√(z / 2) / c.rate m + c.lowerError m (z + 1) < (1 - t) * (X - √H) →
      c.pendingThreshold m e z < c.residualCenter m r H) := by
  intro t X H
  have ρ := c.rate_pos pos
  have a := c.ratio_pos m
  have nn : 0 ≤ t := pow_nonneg a.le _
  have lt : t < 1 := pow_lt_one₀ a.le (c.ratio_lt pos) hr.ne'
  have eq : X - t * √(m + X ^ 2) = 0 := budgetRoot_eq nn lt (Nat.cast_nonneg m) _
  have hh : 0 ≤ H := c.shift_nonneg pos _
  constructor
  · intro gap
    have := contractionRadius_nonneg (c.ratio_lt pos) (by positivity : 0 ≤ 2 * A) z
    have nonneg : 0 ≤ c.upperError m A z := by unfold upperError; positivity
    have le := pos_of_mul_pos_right (lt_of_le_of_lt nonneg gap) (sub_nonneg.mpr lt.le)
    have diff := budget_slope nn (Nat.cast_nonneg m) (sub_pos.mp le).le
    rw [sq_sqrt (c.shift_nonneg pos e), eq] at diff
    unfold residualCenter finishThreshold
    linarith only [gap, diff]
  · intro gap
    have := contractionRadius_nonneg (c.ratio_lt pos) (le_refl 0) (z + 1)
    have nonneg : 0 ≤ c.lowerError m (z + 1) := by unfold lowerError; positivity
    have le := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) gap) (sub_nonneg.mpr lt.le)
    have diff := budget_slope nn (Nat.cast_nonneg m) (sub_pos.mp le).le
    rw [sq_sqrt hh, eq] at diff
    -- The same inequality at t = 1 gives √(H + Z) - √H ≤ √Z.
    have bound := budget_slope zero_le_one hh
      (show 0 ≤ √(z / 2) / c.rate m by positivity)
    simp only [sub_self, zero_mul, one_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at bound
    unfold residualCenter pendingThreshold
    linarith only [gap, diff, bound]

/-- The probability of missing the deadline is at most η under the
uniform shuffle of each histogram represented in s. -/
def MeetsDeadline (s : Finset (Panel m)) (r e : ℕ) (η : ℝ) : Prop :=
  ∀ x ∈ s, (#{w ∈ x.orbit | r < c.rounds w e} : ℝ) ≤ #x.orbit * η

/-- The upper certificate controls every histogram. To rule out a
smaller allowance one critical histogram suffices. The two exponents
need only meet their respective risk targets. -/
theorem budget_bracket (pos : 0 < c.minimum m) (hr : 0 < r)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    {x : Panel m} (mem : x ∈ s) (crit : c.Critical x)
    {η u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (late : envelopeFactor * exp (-u) ≤ η) (early : envelopeFactor * exp (-v) < 1 - η) :
    ∃ b : ℕ, (∀ e, b ≤ e ↔ c.MeetsDeadline s r e η) ∧ ∀ e,
      (c.residualCenter m r (c.shift m e) < c.finishThreshold m e A u → b ≤ e) ∧
      (c.pendingThreshold m e v < c.residualCenter m r (c.shift m (e + 1)) → e < b) := by
  classical
  let meets (e : ℕ) := c.MeetsDeadline s r e η
  have mono {e f : ℕ} (le : e ≤ f) (yes : meets e) : meets f := by
    intro y hy
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans (yes y hy)
    intro w hw
    obtain ⟨hw, miss⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw, ?_⟩
    rw [c.rounds_eq] at miss ⊢
    exact lt_of_lt_of_le miss ((c.decision m).rounds_antitone _ w le)
  have all : meets m := by
    intro y _
    have done (w : Panel m) : c.rounds w m ≤ r :=
      (c.finish (i := 0) (j := 1) (e := m) (x := w) (by have := c.stop_le w; omega)).trans hr
    rw [filter_eq_empty_iff.mpr (fun w _ => (done w).not_gt), card_empty, Nat.cast_zero]
    have := zero_lt_one.trans_le envelopeFactor_bounds.1
    exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) late)
  refine ⟨first m meets, fun _ => first_le_iff mono all, fun e => ?_⟩
  rw [← not_le (a := first m meets) (b := e), first_le_iff mono all]
  constructor
  · intro upper y hy
    have regular (w : Panel m) (hw : w ∈ y.orbit) : c.Regular w θ A := by
      simpa only [Regular, (Word.mem_orbit.mp hw).count_eq] using reg y hy
    exact (c.finish_by pos y.orbit_closed hθ ha regular hu upper).trans
      (mul_le_mul_of_nonneg_left late (by positivity))
  intro large yes
  have miss := yes x mem
  have critical (w : Panel m) (hw : w ∈ x.orbit) : c.Critical w := by
    simpa only [Critical, (Word.mem_orbit.mp hw).count_eq] using crit
  have mass : (0 : ℝ) < #x.orbit := by exact_mod_cast card_pos.mpr x.orbit_nonempty
  have hit := (c.early_finish pos x.orbit_closed critical hv large).trans_lt
    (mul_lt_mul_of_pos_left early mass)
  have sum := card_filter_add_card_filter_not (s := x.orbit)
    (fun w => r < c.rounds w e)
  simp only [not_lt] at sum
  have total := congrArg (Nat.cast (R := ℝ)) sum
  rw [Nat.cast_add] at total
  linarith only [miss, hit, total]

/-- Passing an integer threshold and testing its predecessor costs
at most one on the square-root scale. -/
private theorem round_budget {b : ℕ} {ρ t X K : ℝ} (hp : 0 < ρ) (lt : t < 1)
    (hx : 0 ≤ X) (hk : 0 ≤ K)
    (upper : ∀ e : ℕ, K < (1 - t) * (√(e / ρ) - X) → b ≤ e)
    (lower : (1 - t) * (X - √((b + 1 : ℕ) / ρ)) ≤ K) :
    |√(b : ℝ) - √ρ * X| ≤ 1 + √ρ * (K / (1 - t)) := by
  have pos := sub_pos.mpr lt
  have scale (e : ℕ) : √ρ * √(e / ρ) = √(e : ℝ) := by
    rw [sqrt_div (by positivity : 0 ≤ (e : ℝ)), mul_div_cancel₀ _ (by positivity)]
  have step (e : ℕ) : √((e + 1 : ℕ) : ℝ) ≤ √(e : ℝ) + 1 := by
    apply (sqrt_le_left (by positivity)).mpr
    rw [add_sq, sq_sqrt (Nat.cast_nonneg _), Nat.cast_add_one]
    linarith only [sqrt_nonneg (e : ℝ)]
  rw [abs_le]
  constructor
  · have le := (le_div_iff₀' pos).mpr lower
    have bound := mul_le_mul_of_nonneg_left le (sqrt_nonneg ρ)
    rw [mul_sub, scale] at bound
    linarith only [bound, step b]
  · cases b with
    | zero =>
      rw [Nat.cast_zero, sqrt_zero]
      exact (sub_nonpos.mpr (by positivity)).trans (by positivity)
    | succ n =>
      have le := (le_div_iff₀' pos).mpr (le_of_not_gt fun h => (Nat.not_succ_le_self n) (upper n h))
      have bound := mul_le_mul_of_nonneg_left le (sqrt_nonneg ρ)
      rw [mul_sub, scale] at bound
      linarith only [bound, step n]

/-- A single estimate for the smallest integer allowance at any positive
deadline. For fixed risk and regularity its square-root error is bounded
uniformly whenever the smaller quota fraction is bounded below. -/
theorem budget_estimate (pos : 0 < c.minimum m) (hr : 0 < r)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A) (reg : ∀ x ∈ s, c.Regular x θ A)
    {x : Panel m} (mem : x ∈ s) (crit : c.Critical x)
    {η u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (late : envelopeFactor * exp (-u) ≤ η) (early : envelopeFactor * exp (-v) < 1 - η) :
    let t := c.ratio m ^ r
    let ρ := c.rate m
    let K := max (c.upperError m A u) (√(v / 2) / ρ + c.lowerError m (v + 1))
    let price := ρ * ((1 - ρ) ^ r * m / (1 - (1 - ρ) ^ r))
    ∃ b : ℕ, (∀ e, b ≤ e ↔ c.MeetsDeadline s r e η) ∧
      |√(b : ℝ) - √price| ≤ 1 + √ρ * (K / (1 - t)) := by
  intro t ρ K price
  obtain ⟨b, boundary, tests⟩ := c.budget_bracket pos hr hθ ha reg mem crit hu hv late early
  refine ⟨b, boundary, ?_⟩
  have hp : 0 < ρ := c.rate_pos pos
  have nn : 0 ≤ t := pow_nonneg (c.ratio_pos m).le _
  have lt : t < 1 := pow_lt_one₀ (c.ratio_pos m).le (c.ratio_lt pos) hr.ne'
  have hx : 0 ≤ budgetRoot t m 0 := by
    rw [sub_eq_zero.mp (budgetRoot_eq nn lt (Nat.cast_nonneg m) 0)]
    positivity
  have hk : 0 ≤ K := by
    have a := c.ratio_pos m
    have := contractionRadius_nonneg (c.ratio_lt pos) (by positivity : 0 ≤ 2 * A) u
    exact le_max_of_le_left (by unfold upperError; positivity)
  have decay : (1 - ρ) ^ r = t ^ 2 := by
    unfold ρ t
    rw [← c.ratio_sq, ← pow_mul, Nat.mul_comm, pow_mul]
  unfold price
  rw [decay, ← budgetRoot_zero_sq nn lt (Nat.cast_nonneg m), sqrt_mul hp.le, sqrt_sq hx]
  refine round_budget hp lt hx hk (fun e gap => (tests e).1 ?_) ?_
  · exact (c.budget_band pos hr e ha u).1 ((le_max_left ..).trans_lt gap)
  apply le_of_not_gt
  intro gap
  have small := (c.budget_band pos hr b ha v).2 ((le_max_right ..).trans_lt gap)
  exact (lt_irrefl b) ((tests b).2 small)

end Cutoff

end SameVerdict
