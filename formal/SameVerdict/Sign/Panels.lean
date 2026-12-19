module

public import SameVerdict.Example
public import SameVerdict.Sign.Unconditional

import Mathlib.Tactic.IntervalCases
import SameVerdict.Sign.Counts

/-!
# Sharp panel sizes on 512 disagreements

Control false approvals at 5% through gain `k` and require 80% power
from gain 64. A single net-win threshold suffices for each optimum
with ties. The search for smaller panels uses no monotonicity in size.
-/

namespace SameVerdict

namespace Example

open Cutoff

/-- Maximum number of false approvals in any null population. -/
@[expose] public def limit (m : ℕ) := (512 : ℕ).choose m / 20

/-- Minimum number of approvals needed in each alternative population. -/
@[expose] public def target (m : ℕ) := (4 * (512 : ℕ).choose m + 4) / 5

/-- Overall size control. The null may contain ties. -/
@[expose] public def Overall (k m : ℕ) (c : Cutoff) : Prop :=
  ∀ w z l, w + l + z = 512 → w ≤ l + k → c.approvals m w z l ≤ limit m

/-- Conditional size control at every possible number of non-ties. -/
@[expose] public def Conditional (k m : ℕ) (c : Cutoff) : Prop :=
  ∀ h ≤ m, level.Valid (512 - m) h (c.atCount h) k

/-- Guarantee the given number of approving subsets on every alternative. -/
@[expose] public def Power (m t : ℕ) (c : Cutoff) : Prop :=
  ∀ w z l, w + l + z = 512 → l + 64 ≤ w → t ≤ c.approvals m w z l

/-- Feasible panels, allowing ties on both sides of the test. -/
@[expose] public def panelsFor (size : ℕ → Cutoff → Prop) : Set ℕ :=
  {m | m ≤ 512 ∧ ∃ c, size m c ∧ Power m (target m) c}

/-- Only the alternatives must be binary. -/
@[expose] public def binaryPanels (k : ℕ) : Set ℕ :=
  {m | m ≤ 512 ∧ ∃ c, Overall k m c ∧
    ∀ w l, w + l = 512 → l + 64 ≤ w → target m ≤ c.approvals m w 0 l}

variable {c : Cutoff} {k m : ℕ}

private theorem Conditional.overall (fit : m ≤ 512) (valid : Conditional k m c) :
    Overall k m c := by
  intro w z l n null
  have risk := level.size_control (m := m) (u := 512 - m) null (by omega : w + l + z = _)
  rw [n] at risk
  apply (level.most_powerful valid w z l).trans
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
  simpa only [level, one_mul, Nat.mul_comm] using risk

private theorem binary_of_overall (h : m ∈ panelsFor (Overall k)) : m ∈ binaryPanels k := by
  obtain ⟨fit, c, size, power⟩ := h
  exact ⟨fit, c, size, fun w l n gain => power w 0 l (by omega) gain⟩

private theorem overall_of_conditional (h : m ∈ panelsFor (Conditional k)) :
    m ∈ panelsFor (Overall k) := by
  obtain ⟨fit, c, size, power⟩ := h
  exact ⟨fit, c, size.overall fit, power⟩

private theorem binary_iff (hk : k ≤ 512) :
    m ∈ binaryPanels k ↔ m ≤ 512 ∧
      ∃ a, Urn.tail ((512 + k) / 2) (512 - (512 + k) / 2) m a ≤ limit m ∧
        target m ≤ Urn.tail 288 224 m a :=
  and_congr_right fun _ => binary_design_iff hk (by decide : 64 ≤ 512) m _ _

-- Propose a separating count. Each comparison is checked independently,
-- so neither feasibility nor the proposed separator needs to be monotone.
private def lastFail (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let a := lastFail w m
    if Nat.fast_choose 512 (m + 1) / 20 < Urn.tailCount w (512 - w) (m + 1) (a + 1)
    then a + 1 else a

private theorem candidates {n first : ℕ} (hk : k ≤ 512)
    (check : ∀ i < n, i = first ∨ i = first + 2 ∨
      let u := (512 + k) / 2
      let a := lastFail u i
      Nat.fast_choose 512 i / 20 < Urn.tailCount u (512 - u) i a ∧
        Urn.tailCount 288 224 i (a + 1) < (4 * Nat.fast_choose 512 i + 4) / 5)
    (h : m ∈ binaryPanels k) (small : m < n) : m = first ∨ m = first + 2 := by
  obtain ⟨_, b, size, power⟩ := (binary_iff hk).mp h
  rcases check m small with eq | eq | bad
  · exact Or.inl eq
  · exact Or.inr eq
  simp only [← Nat.choose_eq_fast_choose, Urn.tailCount_eq] at bad
  rcases le_or_gt b (lastFail ((512 + k) / 2) m) with le | gt
  · exact (bad.1.not_ge ((Urn.tail_anti le).trans size)).elim
  · exact (bad.2.not_ge (power.trans (Urn.tail_anti gt))).elim

private theorem zero_candidates (h : m ∈ binaryPanels 0) (small : m < 232) :
    m = 228 ∨ m = 230 :=
  candidates (first := 228) (by decide) (by decide +kernel) h small

private theorem margin_candidates (h : m ∈ binaryPanels 16) (small : m < 303) :
    m = 299 ∨ m = 301 :=
  candidates (first := 299) (by decide) (by decide +kernel) h small

/-- Smallest panels with no ties under the alternatives. -/
public theorem binary_minima :
    IsLeast (binaryPanels 0) 228 ∧ IsLeast (binaryPanels 16) 299 := by
  constructor
  · refine ⟨(binary_iff (by decide)).mpr ⟨by decide, 124, ?_⟩, ?_⟩
    · simp only [limit, target, Nat.choose_eq_fast_choose, ← Urn.tailCount_eq]
      decide +kernel
    · intro m h
      by_contra! lt
      have := zero_candidates h (by omega)
      omega
  · refine ⟨(binary_iff (by decide)).mpr ⟨by decide, 164, ?_⟩, ?_⟩
    · simp only [limit, target, Nat.choose_eq_fast_choose, ← Urn.tailCount_eq]
      decide +kernel
    · intro m h
      by_contra! lt
      have := margin_candidates h (by omega)
      omega

private theorem check_lead {d : ℕ} (check : ∀ h < m + 1,
    let a := (lead d).atCount h
    let j := Level.peak k (512 - m) h a
    h + min h k < 2 * a ∧ 20 * Urn.tailCount (j + k) j h a ≤ Nat.fast_choose (j + k + j) h) :
    Conditional k m (lead d) := by
  intro h hh
  rw [Level.margin_iff]
  simpa only [level, Level.Pass, one_mul, Urn.tailCount_eq, ← Nat.choose_eq_fast_choose] using
    check h (by omega)

private theorem size20 : Conditional 0 232 (lead 20) := check_lead (by decide +kernel)

private theorem size29 : Conditional 16 303 (lead 29) := check_lead (by decide +kernel)

-- If a single cell would overspend, its rejection gives an upper bound
-- on power at the population with two ties and 64 net wins.
private theorem conditional_bound (size : Conditional 0 m c)
    (small : m = 228 ∨ m = 230) :
    c.approvals m 287 2 223 ≤ (lead 20).approvals m 287 2 223 := by
  let a := (m - 1 + 19) / 2
  let b := m - 1 - a
  have cell : a + b + 1 = m := by unfold b a; omega
  have gap : (a : ℤ) - b = 19 := by unfold b a; omega
  have cost : Nat.fast_choose 510 (a + b) < 20 * Urn.tailCount 255 255 (a + b) a := by
    unfold b a
    rcases small with rfl | rfl <;> decide +kernel
  have reject : a < c.atCount (a + b) := by
    by_contra! le
    have h := level.valid_mono le (size (a + b) (by omega))
      255 255 (by decide) (by omega) (by omega)
    rw [← Nat.choose_eq_fast_choose, Urn.tailCount_eq] at cost
    exact cost.not_ge (by simpa only [level, Level.Pass, one_mul] using h)
  apply (c.reject_bound reject m 287 2 223).trans_eq
  rw [← cell, (one_tie_counts a b 287 2 223 le_rfl).2, gap]
  rfl

private theorem overall_bound (size : Overall 16 m c)
    (small : m = 299 ∨ m = 301 ∨ m = 303) :
    c.approvals m 287 2 223 ≤ (lead 29).approvals m 287 2 223 := by
  have cost : limit m < (lead 28).approvals m 263 2 247 := by
    simp only [limit, Nat.choose_eq_fast_choose, ← panelCount_eq]
    rcases small with rfl | rfl | rfl <;> decide +kernel
  exact c.lead_ceiling (by rw [abs_lt]; omega) (by omega) le_rfl
    ((size 263 2 247 (by decide) (by decide)).trans_lt cost) 287 2 223 le_rfl

private theorem conditional_floor (h : m ∈ panelsFor (Conditional 0)) : 232 ≤ m := by
  by_contra! small
  have cand := zero_candidates (binary_of_overall (overall_of_conditional h)) small
  obtain ⟨_, c, size, power⟩ := h
  have hits := power 287 2 223 (by decide) (by decide)
  apply (not_le_of_gt _) (hits.trans (conditional_bound size cand))
  simp only [target, Nat.choose_eq_fast_choose, ← panelCount_eq]
  rcases cand with rfl | rfl <;> decide +kernel

private theorem overall_floor (h : m ∈ panelsFor (Overall 16)) : 303 ≤ m := by
  by_contra! small
  have cand := margin_candidates (binary_of_overall h) small
  obtain ⟨_, c, size, power⟩ := h
  have hits := power 287 2 223 (by decide) (by decide)
  apply (not_le_of_gt _) (hits.trans (overall_bound size (by omega)))
  simp only [target, Nat.choose_eq_fast_choose, ← panelCount_eq]
  rcases cand with rfl | rfl <;> decide +kernel

-- Bound all populations in a band by one population at a corner.
-- Narrow the bands near the binary population, where the constraints bind.
private def knot (u d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let x := knot u d i
    x + (u - x) / d + 1

private def Covers (u d n : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  u < knot u d (12 * n) ∧ ∀ i < n, ∀ r < 12,
    let j := 12 * i + r
    let x := knot u d j
    x ≤ u → P x (min u (knot u d (j + 1) - 1))

private theorem Covers.band {P : ℕ → ℕ → Prop} {u d n j : ℕ}
    (cover : Covers u d n P) (hj : j ≤ u) :
    ∃ x y, x ≤ j ∧ j ≤ y ∧ y ≤ u ∧ P x y := by
  have hit (s : ℕ) (hs : j < knot u d s) :
      ∃ i < s, knot u d i ≤ j ∧ j < knot u d (i + 1) := by
    induction s with
    | zero => simp [knot] at hs
    | succ s ih =>
      rcases lt_or_ge j (knot u d s) with lt | le
      · obtain ⟨i, hi, rest⟩ := ih lt
        exact ⟨i, by omega, rest⟩
      · exact ⟨s, Nat.lt_succ_self _, le, hs⟩
  obtain ⟨i, hi, lo, high⟩ := hit _ (hj.trans_lt cover.1)
  have check := cover.2 (i / 12) (by omega) (i % 12) (by omega)
  simp only [Nat.div_add_mod] at check
  exact ⟨_, _, lo, by omega, by omega, check (lo.trans hj)⟩

private theorem power_bands (d n : ℕ) {t : ℕ}
    (cover : Covers 224 d n fun x y => t ≤ c.approvals m (x + 64) (448 - (x + y)) y) :
    Power m t c := by
  rw [Power, power_iff]
  intro j hj
  obtain ⟨x, y, lo, high, fit, h⟩ := cover.band (j := j) (by omega)
  exact h.trans (c.approvals_mono (by omega) (by omega) high)

-- Split finite checks so the kernel can discard each block's reduction cache.
local macro "check_bands" : tactic => `(tactic| (
  unfold Covers
  simp only [← panelCount_eq]
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  interval_cases i <;> decide +kernel
))

private theorem size19 : Overall 0 228 (lead 19) := by
  have cover : Covers 256 16 5 fun x y =>
      (lead 19).approvals 228 y (512 - (x + y)) x ≤ limit 228 := by
    unfold limit
    rw [Nat.choose_eq_fast_choose]
    check_bands
  rw [Overall, size_iff _ _ _ (by decide : 0 ≤ 512)]
  intro j hj
  obtain ⟨x, y, lo, high, fit, h⟩ := cover.band (j := j) (by omega)
  exact (approvals_mono _ (by omega) (by omega) lo).trans h

private theorem power19 : Power 228 ((lead 19).approvals 228 288 0 224) (lead 19) :=
  power_bands 20 5 (by check_bands)

private theorem power20 : Power 232 ((lead 20).approvals 232 287 2 223) (lead 20) :=
  power_bands 28 7 (by check_bands)

private theorem power29 : Power 303 ((lead 29).approvals 303 287 2 223) (lead 29) :=
  power_bands 36 8 (by check_bands)

-- Evaluate the default rule with the already verified calibration recurrence.
private def calibrated : Cutoff where
  atCount h := (level.calibrate 448 0 h).a + 1
  slope h := by
    simp only [level.calibrated_cutoff (by decide : 0 < 448), Nat.zero_add]
    exact rule.slope h

/-- The default 64-draw rule has minimum power between 22.92% and 22.93%.
The worst gain-64 population has twelve ties. -/
public theorem default_power :
    Power 64 (rule.approvals 64 282 12 218) rule ∧
    2292 * (512 : ℕ).choose 64 < 10000 * rule.approvals 64 282 12 218 ∧
    10000 * rule.approvals 64 282 12 218 < 2293 * (512 : ℕ).choose 64 := by
  have eq : rule = calibrated := by
    simp only [rule, Level.rule, calibrated, Cutoff.mk.injEq]
    funext h
    simpa using (level.calibrated_cutoff (by decide : 0 < 448) 0 h).symm
  rw [eq]
  refine ⟨power_bands 24 6 (by check_bands), ?_⟩
  simp only [Nat.choose_eq_fast_choose, ← panelCount_eq]
  decide +kernel

/-- A saddle point. The net-win rule meets the target at its worst alternative.
At that same alternative no overall level test can approve more subsets. -/
public structure Optimal (k m d w z l : ℕ) : Prop where
  valid : Overall k m (lead d)
  alternative : w + l + z = 512 ∧ l + 64 ≤ w
  meets : target m ≤ (lead d).approvals m w z l
  lower : Power m ((lead d).approvals m w z l) (lead d)
  upper : ∀ c, Overall k m c → c.approvals m w z l ≤ (lead d).approvals m w z l

private theorem Optimal.power {d w z l : ℕ} (opt : Optimal k m d w z l) :
    Power m (target m) (lead d) :=
  fun _ _ _ n g => opt.meets.trans (opt.lower _ _ _ n g)

/-- The no-tie alternative attains the minimum for a lead of 19. -/
public theorem overall_design : Optimal 0 228 19 288 0 224 := by
  refine ⟨size19, by decide, ?_, power19, ?_⟩
  · simp only [target, Nat.choose_eq_fast_choose, ← panelCount_eq]
    decide +kernel
  intro c size
  rw [no_tie_count, no_tie_count]
  apply Urn.tail_anti
  by_contra! lt
  have risk := size 256 0 256 (by decide) (by decide)
  rw [no_tie_count] at risk
  have le : c.atCount 228 ≤ 123 := by simp only [lead] at lt; omega
  apply (not_le_of_gt _) ((Urn.tail_anti le).trans risk)
  simp only [limit, Nat.choose_eq_fast_choose, ← Urn.tailCount_eq]
  decide +kernel

/-- At 232 draws a lead of 20 is conditionally valid and optimal even
under overall control. Accepting the one-tie cell exceeds 5% by less
than one thousandth of a percentage point. -/
public theorem conditional_design :
    Conditional 0 232 (lead 20) ∧ Optimal 0 232 20 287 2 223 := by
  refine ⟨size20, size20.overall (by decide), by decide, ?_, power20, ?_⟩
  · simp only [target, Nat.choose_eq_fast_choose, ← panelCount_eq]
    decide +kernel
  intro c size
  have cost : limit 232 < (lead 19).approvals 232 255 2 255 := by
    simp only [limit, Nat.choose_eq_fast_choose, ← panelCount_eq]
    decide +kernel
  exact c.lead_ceiling (by decide) (by decide) le_rfl
    ((size 255 2 255 (by decide) (by decide)).trans_lt cost) 287 2 223 le_rfl

/-- At margin 16 a single net-win rule attains both optima. -/
public theorem margin_design :
    Conditional 16 303 (lead 29) ∧ Optimal 16 303 29 287 2 223 := by
  refine ⟨size29, size29.overall (by decide), by decide, ?_, power29,
    fun _ h => overall_bound h (by decide)⟩
  simp only [target, Nat.choose_eq_fast_choose, ← panelCount_eq]
  decide +kernel

/-- Smallest panels for 80% power when either population may contain ties. -/
public theorem panel_minima :
    IsLeast (panelsFor (Overall 0)) 228 ∧ IsLeast (panelsFor (Conditional 0)) 232 ∧
    IsLeast (panelsFor (Overall 16)) 303 ∧ IsLeast (panelsFor (Conditional 16)) 303 :=
  ⟨⟨⟨by decide, _, overall_design.valid, overall_design.power⟩,
      fun _ h => binary_minima.1.2 (binary_of_overall h)⟩,
   ⟨⟨by decide, _, conditional_design.1, conditional_design.2.power⟩,
      fun _ h => conditional_floor h⟩,
   ⟨⟨by decide, _, margin_design.2.valid, margin_design.2.power⟩, fun _ h => overall_floor h⟩,
   ⟨⟨by decide, _, margin_design.1, margin_design.2.power⟩,
      fun _ h => overall_floor (overall_of_conditional h)⟩⟩

end Example
end SameVerdict
