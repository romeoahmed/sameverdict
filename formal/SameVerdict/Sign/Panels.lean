module

public import Mathlib.Order.SaddlePoint
public import SameVerdict.Sign.Unconditional

/-!
# Certifying optimal panels by a rejected cell

Fix any class of admissible tests. If every test rejects the same cell,
`avoid` bounds all their approval counts at once. A single alternative
can then rule out a panel size or certify a saddle point. The cell and
the alternative may change with the size.
-/

public section

namespace SameVerdict

variable {N m k g u a b limit : ℕ}

namespace Level

variable (α : Level)

/-- Conditional control forces rejection exactly when the proposed count
fails on its own row. Otherwise the calibrated rule accepts it. -/
theorem conditional_reject_iff (fit : a + b ≤ m) :
    (∀ c, α.Conditional u m k c → a < c.atCount (a + b)) ↔ ¬α.Valid u (a + b) a k := by
  rw [← critical_le_iff, not_le]
  exact ⟨fun reject => reject (α.rule u k) (fun h _ => α.critical_valid u h k),
    fun low _ valid => low.trans_le (α.critical_le_iff.mpr (valid _ fit))⟩

/-- One win beyond a positive margin, the worst null for a sweep has just
one loss, however many observations remain outside the panel. -/
theorem sweep_iff (pos : 0 < k) (outside : 0 < u) :
    α.Valid u (k + 1) (k + 1) k ↔ α.den ≤ α.num * (k + 2) := by
  have peak_eq : peak k u (k + 1) (k + 1) = 1 := by
    simp only [peak, show k + 1 + 1 + 2 * k - 2 * (k + 1) = k by omega,
      ite_eq_right pos.ne', Nat.add_sub_cancel_left, Nat.mul_one, Nat.div_self pos]
    omega
  rw [margin_iff, peak_eq, Nat.add_comm 1 k, and_iff_right (by omega), Pass,
    Urn.tail_split, Urn.tail_empty (by omega)]
  simp [Urn.mass]

end Level

namespace Cutoff

/-- The cheapest nonempty approval region accepts only an all-win sample.
Its worst null contains as many wins as the margin permits. -/
theorem overall_sweep_iff (fit : k ≤ N) :
    (∃ c : Cutoff, c.atCount m ≤ m ∧ c.ControlsSize N m k limit) ↔
      ((N + k) / 2).choose m ≤ limit := by
  rw [no_tie_iff fit, Urn.tail_split, Urn.tail_empty (by omega)]
  simp [Urn.mass]

/-- Overall control forces rejection exactly when one null on the boundary
cannot afford even the smallest approval region containing the cell. -/
theorem overall_reject_iff (fit : k ≤ N) :
    (∀ c : Cutoff, c.ControlsSize N m k limit → a < c.atCount (a + b)) ↔
      ∃ i, 2 * i + k ≤ N ∧ limit < (above a b).onBoundary N m k i := by
  constructor
  · intro reject
    by_contra! cheap
    have forced := reject _ (((above a b).size_iff m limit fit).mpr cheap)
    exact forced.not_ge ((above_iff ..).mpr ⟨le_rfl, le_rfl⟩)
  rintro ⟨i, hi, cost⟩ c valid
  exact lt_of_not_ge fun accept => cost.not_ge
    ((c.accept_bound accept _ _ _ _).trans ((c.size_iff m limit fit).mp valid i hi))

variable {tests : Set Cutoff} {c : Cutoff} {j t : ℕ}

/-- A single alternative bounds the guaranteed power of every admissible test. -/
theorem power_ceiling (reject : ∀ d ∈ tests, a < d.atCount (a + b))
    (alt : 2 * j + g ≤ N) (valid : c ∈ tests) (power : c.HasPower N m g t) :
    t ≤ (avoid a b).onBoundary N m g j :=
  ((c.power_iff ..).mp power j alt).trans (c.reject_bound (reject c valid) _ _ _ _)

/-- If an admissible test guarantees at least the ceiling on every alternative,
its worst power equals the ceiling. The test and witness form a saddle point. -/
theorem panel_saddle (reject : ∀ d ∈ tests, a < d.atCount (a + b))
    (alt : 2 * j + g ≤ N) (valid : c ∈ tests)
    (attains : c.HasPower N m g ((avoid a b).onBoundary N m g j)) :
    IsSaddlePointOn {i | 2 * i + g ≤ N} tests (fun i d => d.onBoundary N m g i) j c ∧
    IsGreatest {t | ∃ d ∈ tests, d.HasPower N m g t} ((avoid a b).onBoundary N m g j) := by
  refine ⟨fun i hi d hd => ?_, ⟨c, valid, attains⟩, ?_⟩
  · exact (d.reject_bound (reject d hd) _ _ _ _).trans ((c.power_iff ..).mp attains i hi)
  rintro t ⟨d, hd, power⟩
  exact power_ceiling reject alt hd power

/-- Certify the first feasible size without assuming power increases with size.
Targets count subsets and may therefore depend on the sample size. -/
theorem panel_minimum {admissible : ℕ → Set Cutoff} {target : ℕ → ℕ}
    (fit : m ≤ N) (valid : c ∈ admissible m) (power : c.HasPower N m g (target m))
    (exclude : ∀ n < m, ∃ a b j, (∀ d ∈ admissible n, a < d.atCount (a + b)) ∧
      2 * j + g ≤ N ∧ (avoid a b).onBoundary N n g j < target n) :
    IsLeast {n | n ≤ N ∧ ∃ d ∈ admissible n, d.HasPower N n g (target n)} m := by
  refine ⟨⟨fit, c, valid, power⟩, ?_⟩
  rintro n ⟨_, d, hd, hits⟩
  by_contra! small
  obtain ⟨a, b, j, reject, alt, low⟩ := exclude n small
  exact low.not_ge (power_ceiling reject alt hd hits)

end Cutoff
end SameVerdict
