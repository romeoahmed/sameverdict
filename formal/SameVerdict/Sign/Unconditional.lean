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

/-- Approve at a prescribed difference between sampled wins and losses. -/
def lead (d : ℤ) : Cutoff where
  atCount h := min (h + 1) (((h : ℤ) + d + 1).toNat / 2)
  slope _ := by omega

theorem lead_iff (d : ℤ) (w l : ℕ) :
    (lead d).atCount (w + l) ≤ w ↔ d ≤ (w : ℤ) - l := by
  simp only [lead]
  omega

/-- A no-tie cutoff between one and the panel size allows just two adjacent leads. -/
theorem lead_choices {m q : ℕ} (pos : 0 < q) (fit : q ≤ m) (d : ℤ) :
    (lead d).atCount m = q ↔ d = 2 * (q : ℤ) - m - 1 ∨ d = 2 * (q : ℤ) - m := by
  simp only [lead]
  omega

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

/-- If every possible row is within one of the chosen cell, the two extreme
regions agree with adjacent net-win tests on the whole sample support. -/
theorem lead_counts (a b m w z l : ℕ)
    (lo : a + b ≤ m - z + 1) (hi : min m (w + l) ≤ a + b + 1) :
    let d := (a : ℤ) - b
    (above a b).approvals m w z l = (lead d).approvals m w z l ∧
    (avoid a b).approvals m w z l = (lead (d + 1)).approvals m w z l := by
  have eq {p q : Cutoff} (agree : ∀ h ≤ a + b + 1, a + b ≤ h + 1 → p.atCount h = q.atCount h) :
      p.approvals m w z l = q.approvals m w z l := by
    apply Finset.sum_congr rfl
    intro h hh
    have := Finset.mem_range_succ_iff.mp hh
    by_cases few : z < m - h
    · simp [Nat.choose_eq_zero_of_lt few]
    by_cases many : w + l < h
    · have zero (i : ℕ) : Urn.tail w l h i = 0 :=
        Nat.eq_zero_of_le_zero ((Urn.tail_le ..).trans_eq (Nat.choose_eq_zero_of_lt many))
      simp [zero]
    rw [agree h (by omega) (by omega)]
  constructor <;> apply eq <;> intro h upper lower
  · simp only [above, lead]
    omega
  · simp only [avoid, lead]
    omega

/-- A decision at one cell propagates to both sides of its row
by the same unit-slope bound. -/
private theorem cell_bounds (a b h : ℕ) :
    (c.atCount (a + b) ≤ a → c.atCount h ≤ max a (h - b)) ∧
    (a < c.atCount (a + b) → (avoid a b).atCount h ≤ c.atCount h) := by
  simp only [avoid]
  rcases le_total h (a + b) with le | le <;> have := c.bounds le <;> omega

/-- Accepting a cell includes every better cell on every row. -/
theorem accept_bound (accept : c.atCount (a + b) ≤ a) (m w z l : ℕ) :
    (above a b).approvals m w z l ≤ c.approvals m w z l := by
  apply c.approvals_anti
  intro h _ possible
  have := (c.cell_bounds a b h).1 accept
  simp only [above] at possible ⊢
  omega

/-- Rejecting a cell excludes every worse cell on every row. -/
theorem reject_bound (reject : a < c.atCount (a + b)) (m w z l : ℕ) :
    c.approvals m w z l ≤ (avoid a b).approvals m w z l :=
  (avoid a b).approvals_anti (fun h _ _ => (c.cell_bounds a b h).2 reject) w z l

/-- A single cell separates an error constraint from a power target.
If accepting it would overspend on one null population, rejecting it
bounds power at every alternative. Counts use the same panel size. -/
theorem power_bound {w l z : ℕ} (level : c.approvals m w z l ≤ limit)
    (cost : limit < (above a b).approvals m w z l) (W Z L : ℕ) :
    c.approvals m W Z L ≤ (avoid a b).approvals m W Z L := by
  apply c.reject_bound
  exact lt_of_not_ge fun accept => cost.not_ge ((c.accept_bound accept m w z l).trans level)

/-- Suppose lead `d` is attainable with one sample tie. If a test falls short
of that rule on one population with at most two ties, it cannot beat lead
`d + 1` on any population with at most two ties. -/
theorem lead_ceiling {w z l : ℕ} {d : ℤ} (room : |d| < m)
    (parity : (m + d) % 2 = 1) (few : z ≤ 2)
    (lt : c.approvals m w z l < (lead d).approvals m w z l)
    (W Z L : ℕ) (few' : Z ≤ 2) :
    c.approvals m W Z L ≤ (lead (d + 1)).approvals m W Z L := by
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℕ, m = a + b + 1 ∧ d = (a : ℤ) - b := by
    rw [abs_lt] at room
    exact ⟨(m + d).toNat / 2, ((m : ℤ) - d).toNat / 2, by omega, by omega⟩
  rw [← (lead_counts a b _ w z l (by omega) (min_le_left ..)).1] at lt
  rw [← (lead_counts a b _ W Z L (by omega) (min_le_left ..)).2]
  exact c.power_bound le_rfl lt W Z L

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
        d.ControlsSize N m k limit) ↔
    ∀ j, 2 * j + k ≤ N → (c.relax a b).onBoundary N m k j ≤ limit := by
  rw [← size_iff _ m limit fit]
  constructor
  · rintro ⟨d, accept, enlarge, size⟩ w z l total null
    apply le_trans _ (size w z l total null)
    apply d.approvals_anti
    intro h hh _
    exact le_min (enlarge h hh) ((d.cell_bounds a b h).1 accept)
  · intro size
    exact ⟨c.relax a b, (c.relax_iff ..).mpr (.inr ⟨le_rfl, le_rfl⟩),
      fun _ _ => min_le_left .., size⟩

/-- A pure win threshold is most likely to pass under the null with
the most wins. That null can always be taken to have no ties. -/
theorem threshold_size_iff (fit : k ≤ N) (a m limit : ℕ) :
    (threshold a).ControlsSize N m k limit ↔
    Urn.tail ((N + k) / 2) (N - (N + k) / 2) m a ≤ limit := by
  let u := (N + k) / 2
  rw [show Urn.tail u (N - u) m a = (threshold a).approvals m u 0 (N - u)
    from (threshold_count a m u 0 (N - u)).symm]
  constructor
  · exact fun size => size u 0 (N - u) (by omega) (by omega)
  · intro risk w z l total null
    calc
      _ = (threshold a).approvals m w 0 (l + z) := by simp only [threshold_count, Nat.add_zero]
      _ ≤ (threshold a).approvals m u 0 (N - u) :=
        (threshold a).approvals_mono (by omega) (by omega) (by omega)
      _ ≤ _ := risk

/-- The smallest attainable no-tie cutoff under unconditional size
control is the critical count in a single urn. -/
theorem no_tie_iff (fit : k ≤ N) (m a limit : ℕ) :
    (∃ c : Cutoff, c.atCount m ≤ a ∧ c.ControlsSize N m k limit) ↔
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
    (∃ c : Cutoff, c.ControlsSize N m k limit ∧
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
    (size : c.ControlsSize N n k (α.num * N.choose n / α.den))
    (done : ∃ q, (c.audit S n e).Legal q ∧ ∀ x, c.stop x ≤ q r x) :
    ∃ q, (d.audit S m e).Legal q ∧ ∀ x, d.stop x ≤ q r x := by
  apply deadline_of_larger sorted le high _ possible done
  by_contra! low
  apply sharp _ low
  apply α.fewer_draws le (by omega)
  rw [Level.Pass, Nat.add_sub_of_le (by omega : (N + k) / 2 ≤ N), Nat.mul_comm α.den,
    ← Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt α.lt)]
  exact (no_tie_iff fit ..).mp ⟨c, le_rfl, size⟩

end SameVerdict.Cutoff
