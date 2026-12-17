module

public import SameVerdict.Dispatch
public import SameVerdict.Frontier
public import SameVerdict.Sign.Calibration

/-!
# Two decisions with sharp deadlines

A panel of 64 sampled from 512 disagreements at level 1/20, and a
monotone rule where shuffling never helps on one histogram.
-/

@[expose] public section

namespace SameVerdict.Example

def level : Level := ⟨1, 20, by decide⟩

def rule := level.rule 448

set_option maxRecDepth 4096 in
theorem cutoff : rule.atCount 64 = 39 := by
  change level.critical 448 64 = 39
  rw [← level.calibrated_cutoff (by decide)]
  cbv

theorem minimum : rule.minimum 64 = 26 := by
  rw [Cutoff.minimum_eq, cutoff]
  decide

/-- A deadline and its exact price, uniformly over all ternary orders. -/
theorem deadline (r e : ℕ) :
    (∃ q, (rule.audit (Schedule.unit 64) 64 e).Legal q ∧ ∀ x, rule.stop x ≤ q r x) ↔
      39 ≤ r * (e + 1) := by
  have least : (rule.decision 64).Minimum 26 := minimum ▸ rule.isMinimum 64
  simpa only [Cutoff.audit, Cutoff.decision] using
    (rule.decision 64).unit_deadline_iff least (by decide) e r

theorem three_rounds (e : ℕ) :
    (∃ q, (rule.audit (Schedule.unit 64) 64 e).Legal q ∧ ∀ x, rule.stop x ≤ q 3 x) ↔
      12 ≤ e := by
  rw [deadline]
  omega

theorem six_rounds (e : ℕ) :
    (∃ q, (rule.audit (Schedule.unit 64) 64 e).Legal q ∧ ∀ x, rule.stop x ≤ q 6 x) ↔
      6 ≤ e := by
  rw [deadline]
  omega

/-- Approve when there is a win and at most n losses. -/
def veto (n : ℕ) : Cutoff where
  atCount h := h - (n + 1) + 1
  slope _ := by omega

theorem veto_iff (n w l : ℕ) :
    (veto n).atCount (w + l) ≤ w ↔ 0 < w ∧ l ≤ n := by
  simp only [veto]
  omega

def ties (n : ℕ) : Panel (2 * n + 1) :=
  ⟨List.replicate (2 * n + 1) .tie, List.length_replicate⟩

/-- Balanced initial quotas do not guarantee logarithmic rounds.
The single all-tie word attains the worst case for every allowance. -/
theorem all_ties (n e r : ℕ) :
    (∃ q, ((veto n).audit (Schedule.unit (2 * n + 1)) (2 * n + 1) e).Legal q ∧
      (veto n).stop (ties n) ≤ q r (ties n)) ↔ n + 1 ≤ r * (e + 1) := by
  let D := (veto n).decision (2 * n + 1)
  have gap (t : ℕ) (lt : t < 2 * n + 1) :
      t + (veto n).gap ((ties n).val.take t) (2 * n + 1 - t) = max (n + 1) (t + 1) := by
    rw [Cutoff.gap_eq]
    simp [ties, veto, List.take_replicate, List.count_replicate]
    omega
  have last : (veto n).stop (ties n) = 2 * n + 1 := by
    refine Nat.le_antisymm ((veto n).stop_le _) (Nat.le_of_not_lt fun lt => ?_)
    have := gap _ lt
    have known := (veto n).stop_le_iff.mp (Nat.le_refl ((veto n).stop (ties n)))
    have zero := (veto n).known_iff.mp known
    omega
  have tight : D.Tight (ties n) (n + 1) := by
    refine ⟨last, fun t lt => ?_⟩
    exact ((veto n).earliest_eq (x := ties n) (t := t) (by rwa [last])).trans (gap t lt)
  refine (D.tight_iff (Schedule.unit _) (Nat.succ_pos _) tight e r).trans ?_
  rw [Schedule.unit_reaches (by omega) (by omega) (Nat.le_refl _)]
  omega

end SameVerdict.Example
