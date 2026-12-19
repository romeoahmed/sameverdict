module

public import SameVerdict.Rounds.Calendar
public import SameVerdict.Sign.Calibration
public import SameVerdict.Sign.Power

/-!
# Sharp deadlines and an interior null maximum

Two sign tests at level 1/20 and a monotone rule where shuffling
never helps on one histogram.
-/

@[expose] public section

namespace SameVerdict.Example

/-- A one-sided test at level 1/20. -/
def level : Level := ⟨1, 20, by decide⟩

/-- The cutoff table for 64 draws from 512 disagreements, leaving 448 unseen. -/
def rule := level.rule 448

theorem cutoff : rule.atCount 64 = 39 := by
  simp only [rule, Level.rule]
  exact (level.calibrated_cutoff (by decide : 0 < 448) 0 64).symm.trans (by cbv)

/-- An interior urn matters even in eight draws. At a margin of four
the largest boundary urn would let seven wins pass at level 1/20. -/
theorem interior_peak :
    level.Pass 15 11 8 7 ∧ ¬level.Pass 8 4 8 7 ∧ level.critical 18 8 4 = 8 := by
  rw [← level.calibrated_cutoff (by decide : 0 < 18) 4 4]
  cbv

theorem minimum : rule.minimum 64 = 26 := by
  rw [Cutoff.minimum_eq, cutoff]
  decide

/-- The 64-vote test needs 78 slots to protect round 30, 108 to protect
rounds 6 and 30, and 128 to protect every deadline through 30. -/
theorem reservations :
    rule.reservation 64 [6] = 80 ∧ rule.reservation 64 (List.range' 1 6) = 80 ∧
    rule.reservation 64 [30] = 78 ∧ rule.reservation 64 [6, 30] = 108 ∧
    rule.reservation 64 (List.range' 1 30) = 128 := by
  simp only [Cutoff.reservation, Cutoff.reserved, Cutoff.slots, Cutoff.peak, minimum]
  decide +kernel

/-- Here the approval and retention gaps start at 39 and 26. With unit
prices and unlimited capacity the worst case therefore needs
`64 + 1 - 26 = 39` positions of progress at `e + 1` per round. -/
theorem deadline (r e : ℕ) :
    (∃ q, (rule.audit (Schedule.unit 64) 64 e).Legal q ∧ ∀ x, rule.stop x ≤ q r x) ↔
      39 ≤ r * (e + 1) := by
  rw [← cutoff]
  exact rule.majority_deadline_iff (by rw [cutoff]; decide) (by rw [cutoff]; decide) r e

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

/-- After ten wins and sixteen losses, the earliest stop is at position
`26 + 10 = 36`. Three further rounds suffice for every continuation exactly
when `64 + 1 - 36 ≤ 3 * (e + 1)`, independent of the order of the first 26 votes. -/
theorem remaining {x : Panel 64} (wins : (x.val.take 26).count .win = 10)
    (losses : (x.val.take 26).count .loss = 16) (e : ℕ) :
    (∃ q, (((rule.decision 64).after x 26).audit (Schedule.unit 38) e).Legal q ∧
      ∀ y, rule.stop (x.fill 26 y) ≤ 26 + q 3 y) ↔ 9 ≤ e := by
  have gap : rule.gap (x.val.take 26) (64 - 26) = 10 := by
    simp only [Cutoff.gap, wins, losses, Cutoff.distance, Nat.reduceAdd, Nat.reduceSub, cutoff]
    decide
  generalize rule = c at gap ⊢
  have pending : 26 < c.stop x := by
    rw [← not_le, c.stop_le_iff, c.known_iff, gap]
    decide
  refine ((c.decision 64).remaining_iff pending e 3).trans ?_
  rw [c.earliest_eq pending, gap]
  omega

/-- Approve when there is a win and at most n losses. -/
def veto (n : ℕ) : Cutoff where
  atCount h := h - (n + 1) + 1
  slope _ := by omega

theorem veto_iff (n w l : ℕ) :
    (veto n).atCount (w + l) ≤ w ↔ 0 < w ∧ l ≤ n := by
  simp only [veto]
  omega

/-- An odd panel on which every purchase reveals a tie. -/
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
