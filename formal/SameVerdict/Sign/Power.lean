module

public import SameVerdict.Frontier
public import SameVerdict.Sign.Sampling

/-!
# Designing the panel before scheduling it

On a common set of IDs, changing a loss to a tie or a tie to a win can
only add approving panels. Hence exact size and minimum power live on
the two net-win boundaries. Across panel sizes power can decrease, but
the no-tie critical count can only increase. It prices hard deadlines.
-/

public section

namespace SameVerdict

open Finset

variable {w l z m n k g u N : ℕ}

namespace Cutoff

variable (c : Cutoff)

/-- Place wins at the left of the population and losses at the right.
This lets two populations share exactly the same random subset. -/
private theorem placed (size : w + l + z = N) :
    c.approvals m w z l =
      #{s ∈ (range N).powersetCard m |
        c.atCount (#(s ∩ range w) + #(s ∩ Ico (N - l) N)) ≤ #(s ∩ range w)} := by
  have dis : Disjoint (range w) (Ico (N - l) N) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  have sub : range w ∪ Ico (N - l) N ⊆ range N :=
    union_subset (range_mono (by omega)) (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
  have eq := c.approvals_eq (m := m) dis (disjoint_sdiff_self_right (y := range N))
  rw [union_sdiff_of_subset sub, card_sdiff_of_subset sub, card_union_of_disjoint dis,
    card_range, card_range, Nat.card_Ico, show N - (N - l) = l by omega,
    show N - (w + l) = z by omega] at eq
  rw [← eq]
  congr 1
  apply filter_congr
  intro s _
  rw [inter_union_distrib_left,
    card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]

/-- The slope condition on cutoffs gives the product order on vote counts. -/
theorem improve {w' l' : ℕ} (wins : w ≤ w') (losses : l' ≤ l)
    (approved : c.atCount (w + l) ≤ w) : c.atCount (w' + l') ≤ w' := by
  rcases le_total (w + l) (w' + l') with le | le <;> have := c.bounds le <;> omega

/-- A pointwise improvement of the population preserves every approval. -/
theorem approvals_mono {w' l' z' : ℕ} (size : w + l + z = w' + l' + z')
    (wins : w ≤ w') (losses : l' ≤ l) :
    c.approvals m w z l ≤ c.approvals m w' z' l' := by
  rw [c.placed size, c.placed rfl]
  apply card_le_card
  apply monotone_filter_right
  intro s _ approved
  have win := card_le_card (inter_subset_inter_left (s := s) (range_mono wins))
  have loss := card_le_card (inter_subset_inter_left (s := s)
    (Ico_subset_Ico (Nat.sub_le_sub_left losses (w' + l' + z')) (le_refl (w' + l' + z'))))
  exact c.improve win loss approved

/-- Compare tests by containment of their approval regions. Rows with
an impossible cutoff impose no condition. -/
theorem approvals_anti {d : Cutoff}
    (incl : ∀ h ≤ m, d.atCount h ≤ h → c.atCount h ≤ d.atCount h) (w z l : ℕ) :
    d.approvals m w z l ≤ c.approvals m w z l := by
  unfold approvals
  apply sum_le_sum
  intro h hh
  apply Nat.mul_le_mul_right
  by_cases possible : d.atCount h ≤ h
  · exact Urn.tail_anti (incl h (mem_range_succ_iff.mp hh) possible)
  · rw [Urn.tail_empty (by omega)]
    exact Nat.zero_le _

/-- Without population ties only the last row can be sampled. -/
theorem no_tie_count (m w l : ℕ) :
    c.approvals m w 0 l = Urn.tail w l m (c.atCount m) := by
  rw [approvals, sum_eq_single_of_mem m (mem_range_succ_iff.mpr le_rfl)]
  · simp
  · intro h hh ne
    have := mem_range_succ_iff.mp hh
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < m - h), mul_zero]

/-- A threshold ignores the split between ties and losses. -/
theorem threshold_count (a m w z l : ℕ) :
    (threshold a).approvals m w z l = Urn.tail w (l + z) m a := by
  have sub : range w ⊆ range (w + l + z) := range_mono (by omega)
  have eq := urn_count (disjoint_sdiff_self_right (x := range w) (y := range (w + l + z))) m a
  rw [union_sdiff_of_subset sub, card_sdiff_of_subset sub, card_range, card_range,
    show w + l + z - w = l + z by omega] at eq
  rw [(threshold a).placed rfl, ← eq]
  congr 1
  apply filter_congr
  intro s _
  simp only [threshold]
  omega

/-- Size and power are expressed in numbers of approving subsets out of
`N.choose m`. The null allows a gain of at most `k`. -/
@[expose] def ControlsSize (N m k limit : ℕ) : Prop :=
  ∀ w z l, w + l + z = N → w ≤ l + k → c.approvals m w z l ≤ limit

/-- Require at least `target` approvals at every gain of `g` or more. -/
@[expose] def HasPower (N m g target : ℕ) : Prop :=
  ∀ w z l, w + l + z = N → l + g ≤ w → target ≤ c.approvals m w z l

/-- Approval count on the gain-`g` boundary, indexed by population losses. -/
@[expose] def onBoundary (N m g j : ℕ) :=
  c.approvals m (j + g) (N - (2 * j + g)) j

/-- To certify a lower bound on power, check only populations with exactly
`g` more wins than losses. The target counts approving subsets. -/
theorem power_iff (N m g target : ℕ) :
    c.HasPower N m g target ↔ ∀ j, 2 * j + g ≤ N → target ≤ c.onBoundary N m g j := by
  constructor
  · exact fun bound j fit => bound _ _ _ (by omega) le_rfl
  · intro bound w z l size gain
    exact (bound l (by omega)).trans (c.approvals_mono (by omega) gain le_rfl)

/-- The dual check for the maximum false approval rate. -/
theorem size_iff (m limit : ℕ) (fit : k ≤ N) :
    c.ControlsSize N m k limit ↔ ∀ j, 2 * j + k ≤ N → c.onBoundary N m k j ≤ limit := by
  constructor
  · exact fun bound j feasible => bound _ _ _ (by omega) le_rfl
  · intro bound w z l size null
    exact (c.approvals_mono (w' := w - k + k) (l' := w - k) (by omega) (by omega)
      (by omega)).trans (bound (w - k) (by omega))

/-- At unit prices and unlimited capacity the no-tie cutoff itself is
the number of slots the deadline must cover for any nonconstant test
with a strict majority threshold. -/
theorem majority_deadline_iff (high : m < 2 * c.atCount m) (possible : c.atCount m ≤ m)
    (r e : ℕ) :
    (∃ q, (c.audit (Schedule.unit m) m e).Legal q ∧ ∀ x, c.stop x ≤ q r x) ↔
      c.atCount m ≤ r * (e + 1) := by
  have least := c.isMinimum m
  rw [Cutoff.minimum_eq, Nat.min_eq_right (by omega)] at least
  simpa only [Cutoff.audit, Cutoff.decision, Nat.sub_sub_self (by omega : c.atCount m ≤ m + 1)]
    using (c.decision m).unit_deadline_iff least (by omega) e r

/-- With a common nondecreasing price list, a larger strict-majority
cutoff on a larger panel cannot make the hard deadline cheaper. -/
theorem deadline_of_larger {c d : Cutoff} {S : Schedule}
    (sorted : S.Sorted n) (le : m ≤ n) (high : m < 2 * d.atCount m)
    (bound : d.atCount m ≤ c.atCount n) (possible : c.atCount n ≤ n)
    {r e : ℕ} (done : ∃ q, (c.audit S n e).Legal q ∧ ∀ x, c.stop x ≤ q r x) :
    ∃ q, (d.audit S m e).Legal q ∧ ∀ x, d.stop x ≤ q r x := by
  apply ((d.decision m).deadline_iff S (d.isMinimum m) e r).mpr
  have reach := ((c.decision n).deadline_iff S (c.isMinimum n) e r).mp done
  by_cases zero : d.minimum m = 0
  · exact .inl zero
  have large : 0 < c.minimum n := by rw [Cutoff.minimum_eq]; omega
  have span : c.minimum n ≤ d.minimum m + (n - m) := by
    rw [Cutoff.minimum_eq, Cutoff.minimum_eq]
    omega
  have comp := S.checkpoint_shift (r := r) (e := e) sorted le (Nat.pos_of_ne_zero zero) span
  exact .inr (by omega)

end Cutoff

namespace Level

variable (α : Level) {c : Cutoff}

/-- Conditional control on every possible row of the panel. -/
@[expose] def Conditional (u m k : ℕ) (c : Cutoff) : Prop :=
  ∀ h ≤ m, α.Valid u h (c.atCount h) k

/-- Among cutoffs satisfying every conditional null constraint, the
calibrated rule accepts a superset of panels under every alternative. -/
theorem most_powerful (valid : α.Conditional u m k c) (w z l : ℕ) :
    c.approvals m w z l ≤ (α.rule u k).approvals m w z l := by
  exact (α.rule u k).approvals_anti
    (fun h hh _ => α.critical_le_iff.mpr (valid h hh)) w z l

/-- Conditional control implies overall control at the same level. -/
theorem Conditional.overall {α : Level} (valid : α.Conditional u m k c) :
    c.ControlsSize (m + u) m k (α.num * (m + u).choose m / α.den) := by
  intro w z l n null
  have risk := α.size_control null n
  rw [n] at risk
  apply (α.most_powerful valid w z l).trans
  exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt α.lt)).mpr ((Nat.mul_comm ..).trans_le risk)

/-- A valid win count still controls size if both the number drawn and
the maximum possible number of non-ties decrease. A shorter urn than
the original draw cannot contain enough wins to pass. -/
theorem restrict_valid {v a : ℕ} (draws : m ≤ n) (total : m + u ≤ n + v)
    (valid : α.Valid v n a k) : α.Valid u m a k := by
  intro w l null _ size
  by_cases few : w < a
  · exact α.no_wins few
  have := α.exceeds_margin valid
  exact α.fewer_draws draws (by omega) (valid w l null (by omega) (by omega))

/-- At fixed population size the no-tie critical count cannot decrease
as the panel grows, even though power can. -/
theorem no_tie_mono (le : m ≤ n) (fit : n ≤ N) (k : ℕ) :
    α.critical (N - m) m k ≤ α.critical (N - n) n k :=
  α.critical_le_iff.mpr (α.restrict_valid le (by omega) (α.critical_valid _ _ k))

/-- A single panel choice minimizes both sample size and the allowance
needed for *every* hard deadline. The target is in approval counts and
can depend on panel size, e.g. a rounded-up fraction of `N.choose m`.
Only the competing test needs to be nonconstant. -/
theorem design_optimal {S : Schedule} {target : ℕ → ℕ}
    (first : IsLeast {i | i ≤ N ∧ (α.rule (N - i) k).HasPower N i g (target i)} m)
    (fit : n ≤ N) (possible : c.atCount n ≤ n)
    (valid : α.Conditional (N - n) n k c)
    (power : c.HasPower N n g (target n))
    (sorted : S.Sorted n) (r e : ℕ) :
    m ≤ n ∧ ((∃ q, (c.audit S n e).Legal q ∧ ∀ x, c.stop x ≤ q r x) →
      let rule := α.rule (N - m) k
      ∃ q, (rule.audit S m e).Legal q ∧ ∀ x, rule.stop x ≤ q r x) := by
  have le : m ≤ n := first.2 ⟨fit, fun w z l size gain =>
    (power w z l size gain).trans (α.most_powerful valid w z l)⟩
  have bound := (α.no_tie_mono le fit k).trans (α.critical_le_iff.mpr (valid n le_rfl))
  have high := α.exceeds_margin (α.critical_valid (N - m) m k)
  exact ⟨le, Cutoff.deadline_of_larger sorted le (by simp only [rule]; omega) bound possible⟩

end Level
end SameVerdict
