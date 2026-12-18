module

public import SameVerdict.Sign.Power

/-!
# What unconditional calibration can buy

The smallest monotone enlargement containing a proposed cell supplies
a necessary and sufficient size check. On the no-tie row, a single urn
gives a lower bound on the cutoff of every level test and attains it.
-/

@[expose] public section

namespace SameVerdict.Cutoff

variable (c : Cutoff) {N m k a b limit : ℕ}

/-- Accept a cell and everything better than it. -/
def above (a b : ℕ) : Cutoff where
  atCount h := min (h + 1) (max a (h - b))
  slope _ := by omega

/-- Reject a cell and everything worse than it. -/
def avoid (a b : ℕ) : Cutoff where
  atCount h := min (a + 1) (h + 1 - b)
  slope _ := by omega

theorem above_iff (a b w l : ℕ) :
    (above a b).atCount (w + l) ≤ w ↔ a ≤ w ∧ l ≤ b := by
  simp only [above]
  omega

theorem avoid_iff (a b w l : ℕ) :
    (avoid a b).atCount (w + l) ≤ w ↔ a < w ∨ l < b := by
  simp only [avoid]
  omega

/-- A single cell separates an error constraint from a power target.
If accepting it would overspend on one null population, rejecting it
bounds power at every alternative. Counts use the same panel size. -/
theorem power_bound {w l z : ℕ} (level : c.approvals m w z l ≤ limit)
    (cost : limit < (above a b).approvals m w z l) (W Z L : ℕ) :
    c.approvals m W Z L ≤ (avoid a b).approvals m W Z L := by
  have reject : a < c.atCount (a + b) := by
    by_contra! accept
    apply (not_le.mpr cost) (le_trans _ level)
    apply c.approvals_anti
    intro h _ possible
    simp only [above] at possible ⊢
    rcases le_total h (a + b) with le | le <;> have := c.bounds le <;> omega
  apply approvals_anti
  intro h _ _
  simp only [avoid]
  rcases le_total h (a + b) with le | le <;> have := c.bounds le <;> omega

/-- Add one approving pair of win and loss counts and all its improvements. -/
def relax (a b : ℕ) : Cutoff where
  atCount h := min (c.atCount h) (max a (h - b))
  slope h := by have := c.slope h; omega

theorem relax_iff (a b w l : ℕ) :
    (c.relax a b).atCount (w + l) ≤ w ↔ c.atCount (w + l) ≤ w ∨ a ≤ w ∧ l ≤ b := by
  simp only [relax]
  omega

/-- Does any monotone enlargement admitting the cell `(a,b)` respect
the size limit? It suffices to check the net-win boundary of `relax`. -/
theorem relax_feasible (fit : k ≤ N) :
    (∃ d : Cutoff, d.atCount (a + b) ≤ a ∧ (∀ h ≤ m, d.atCount h ≤ c.atCount h) ∧
        ∀ w z l, w + l + z = N → w ≤ l + k → d.approvals m w z l ≤ limit) ↔
    ∀ j, 2 * j + k ≤ N →
      (c.relax a b).approvals m (j + k) (N - (2 * j + k)) j ≤ limit := by
  rw [← size_iff _ m limit fit]
  constructor
  · rintro ⟨d, accept, enlarge, size⟩ w z l total null
    apply le_trans _ (size w z l total null)
    apply d.approvals_anti
    intro h hh _
    have := enlarge h hh
    simp only [relax]
    rcases le_total h (a + b) with le | le <;> have := d.bounds le <;> omega
  · intro size
    exact ⟨c.relax a b, (c.relax_iff ..).mpr (.inr ⟨le_rfl, le_rfl⟩),
      fun _ _ => min_le_left .., size⟩

/-- A pure win threshold is most likely to pass under the null with
the most wins. That null can always be taken to have no ties. -/
theorem threshold_size_iff (fit : k ≤ N) (a m limit : ℕ) :
    (∀ w z l, w + l + z = N → w ≤ l + k → (threshold a).approvals m w z l ≤ limit) ↔
    Urn.tail ((N + k) / 2) (N - (N + k) / 2) m a ≤ limit := by
  let u := (N + k) / 2
  rw [show Urn.tail u (N - u) m a = (threshold a).approvals m u 0 (N - u)
    from (threshold_count a m u 0 (N - u)).symm]
  constructor
  · exact fun size => size u 0 (N - u) (by omega) (by omega)
  · intro risk w z l total null
    rw [threshold_count, show l + z = (l + z) + 0 by omega, ← threshold_count a m w 0 (l + z)]
    exact ((threshold a).approvals_mono (by omega) (by omega) (by omega)).trans risk

/-- The smallest attainable no-tie cutoff under unconditional size
control is the critical count in a single urn. -/
theorem no_tie_iff (fit : k ≤ N) (m a limit : ℕ) :
    (∃ c : Cutoff, c.atCount m ≤ a ∧
        ∀ w z l, w + l + z = N → w ≤ l + k → c.approvals m w z l ≤ limit) ↔
    Urn.tail ((N + k) / 2) (N - (N + k) / 2) m a ≤ limit := by
  constructor
  · rintro ⟨d, le, size⟩
    let u := (N + k) / 2
    have risk := size u 0 (N - u) (by omega) (by omega)
    rw [no_tie_count] at risk
    exact (Urn.tail_anti le).trans risk
  · exact fun risk => ⟨threshold a, Nat.min_le_left .., (threshold_size_iff fit ..).mpr risk⟩

/-- If the alternatives cannot have ties, two urns decide feasibility.
Even allowing ties under the null costs nothing here. The win threshold
attains both constraints. Targets and limits count subsets. -/
theorem binary_design_iff {g : ℕ} (fit : k ≤ N) (gain : g ≤ N) (m limit target : ℕ) :
    (∃ c : Cutoff, (∀ w z l, w + l + z = N → w ≤ l + k → c.approvals m w z l ≤ limit) ∧
      ∀ w l, w + l = N → l + g ≤ w → target ≤ c.approvals m w 0 l) ↔
    ∃ a, Urn.tail ((N + k) / 2) (N - (N + k) / 2) m a ≤ limit ∧
      target ≤ Urn.tail ((N + g + 1) / 2) (N - (N + g + 1) / 2) m a := by
  let v := (N + g + 1) / 2
  constructor
  · rintro ⟨d, size, power⟩
    refine ⟨d.atCount m, (no_tie_iff fit ..).mp ⟨d, le_rfl, size⟩, ?_⟩
    rw [← d.no_tie_count]
    exact power v (N - v) (by omega) (by omega)
  · rintro ⟨a, risk, power⟩
    refine ⟨threshold a, (threshold_size_iff fit ..).mpr risk, ?_⟩
    intro w l total enough
    have low : target ≤ (threshold a).approvals m v 0 (N - v) := by
      rw [threshold_count]
      exact power
    exact low.trans ((threshold a).approvals_mono (by omega) (by omega) (by omega))

/-- A minimum-size design hitting the no-tie bound is also optimal
for all hard deadlines. A competing level test may use a larger panel
and need only satisfy the unconditional constraints. -/
theorem optimal_deadlines {d : Cutoff} {n r e : ℕ} {S : Schedule} (α : Level)
    (fit : k ≤ N) (le : m ≤ n) (room : n ≤ N) (sorted : S.Sorted n)
    (high : m < 2 * d.atCount m)
    (sharp : ∀ a < d.atCount m, ¬ α.Pass ((N + k) / 2) (N - (N + k) / 2) m a)
    (possible : c.atCount n ≤ n)
    (size : ∀ w z l, w + l + z = N → w ≤ l + k →
      α.den * c.approvals n w z l ≤ α.num * N.choose n)
    (done : ∃ q, (c.audit S n e).Legal q ∧ ∀ x, c.stop x ≤ q r x) :
    ∃ q, (d.audit S m e).Legal q ∧ ∀ x, d.stop x ≤ q r x := by
  apply deadline_of_larger sorted le high _ possible done
  have pos : 0 < α.den := Nat.lt_of_le_of_lt (Nat.zero_le _) α.lt
  have row := (no_tie_iff fit n (c.atCount n) (α.num * N.choose n / α.den)).mp
    ⟨c, le_rfl, fun w z l total null =>
      (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact size w z l total null)⟩
  by_contra! low
  apply sharp _ low
  apply α.fewer_draws le (by omega)
  rw [Level.Pass, Nat.add_sub_of_le (by omega : (N + k) / 2 ≤ N), mul_comm]
  exact (Nat.le_div_iff_mul_le pos).mp row

end SameVerdict.Cutoff
