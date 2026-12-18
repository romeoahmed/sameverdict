module

/-!
# Exact curtailment for a ternary cutoff

The state (a, b, n) counts wins, losses and unread positions. Previously seen
ties no longer enter the calculation. Future ties occupy any unused slots.
-/

public section

namespace SameVerdict

/-- The terminal verdict is approval when wins reach the cutoff at the final
number of non-ties. Only the local slope condition is required. -/
structure Cutoff where
  /-- Wins required for approval at each possible final count of non-ties. -/
  atCount : Nat → Nat
  slope : ∀ h, atCount h ≤ atCount (h + 1) ∧ atCount (h + 1) ≤ atCount h + 1

namespace Cutoff

variable (c : Cutoff) {a b n k i j : Nat}

/-- A finite cutoff table on 0,…,m extends constantly beyond the horizon.
Only the adjacent comparisons on the given table have to be supplied. -/
@[expose] def ofTable {m : Nat} (q : Fin (m + 1) → Nat)
    (step : ∀ i : Fin m, q i.castSucc ≤ q i.succ ∧ q i.succ ≤ q i.castSucc + 1) :
    Cutoff where
  atCount h := q ⟨min h m, by omega⟩
  slope h := by
    by_cases lt : h < m
    · simp only [Nat.min_eq_left (Nat.le_of_lt lt), Nat.min_eq_left (show h + 1 ≤ m from lt)]
      exact step ⟨h, lt⟩
    · simp only [Nat.min_eq_right (show m ≤ h by omega),
        Nat.min_eq_right (by omega : m ≤ h + 1)]
      omega

/-- At least q wins, with all other responses counting as misses. -/
@[expose] def threshold (q : Nat) : Cutoff where
  atCount h := min q (h + 1)
  slope _ := by omega

/-- Fix `a` wins and `b` losses. A cutoff above the new row size rejects that row. -/
@[expose] def given (a b : Nat) : Cutoff where
  atCount h := c.atCount (h + (a + b)) - a
  slope h := by
    rw [Nat.add_right_comm h 1 (a + b)]
    have := c.slope (h + (a + b))
    omega

theorem bounds (h : i ≤ j) :
    c.atCount i ≤ c.atCount j ∧ c.atCount j + i ≤ c.atCount i + j := by
  induction h with
  | refl => omega
  | @step j _ ih =>
    have := c.slope j
    rw [Nat.succ_eq_add_one]
    omega

/-- All feasible allocations of future wins and losses force approval. -/
@[expose] def Wins (a b n : Nat) : Prop :=
  ∀ w l, w + l ≤ n → c.atCount (a + b + w + l) ≤ a + w

/-- All feasible allocations of future wins and losses force retention. -/
@[expose] def Loses (a b n : Nat) : Prop :=
  ∀ w l, w + l ≤ n → a + w < c.atCount (a + b + w + l)

theorem wins_iff : c.Wins a b n ↔ c.atCount (a + b + n) ≤ a := by
  constructor
  · intro h
    simpa using h 0 n (by omega)
  · intro h w l hwl
    have := c.bounds (show a + b + w + l ≤ a + b + n by omega)
    omega

theorem loses_iff : c.Loses a b n ↔ a + n < c.atCount (a + b + n) := by
  constructor
  · intro h
    simpa using h n 0 (by omega)
  · intro h w l hwl
    have := c.bounds (show a + b + w + l ≤ a + b + n by omega)
    omega

/-- The smaller gap, saturated at zero on a decided prefix. -/
@[expose] def distance (a b n : Nat) : Nat :=
  let q := c.atCount (a + b + n)
  min (q - a) (a + n + 1 - q)

/-- Some extension of at most k observations determines the verdict. -/
@[expose] def CanForce (a b n k : Nat) : Prop :=
  ∃ s w l, s ≤ k ∧ s ≤ n ∧ w + l ≤ s ∧
    (c.Wins (a + w) (b + l) (n - s) ∨ c.Loses (a + w) (b + l) (n - s))

/-- The smaller gap equals the earliest attainable decision distance.
The two witnesses use only wins or only losses. -/
theorem canForce_iff : c.CanForce a b n k ↔ c.distance a b n ≤ k := by
  unfold CanForce distance
  simp only [wins_iff, loses_iff]
  constructor
  · rintro ⟨s, w, l, _, _, _, outcome⟩
    have := c.bounds (show a + w + (b + l) + (n - s) ≤ a + b + n by omega)
    omega
  · intro h
    let q := c.atCount (a + b + n)
    by_cases small : q - a ≤ k ∧ q - a ≤ n
    · refine ⟨q - a, q - a, 0, small.1, small.2, by omega, .inl ?_⟩
      rw [show a + (q - a) + (b + 0) + (n - (q - a)) = a + b + n by omega]
      omega
    · let d := a + n + 1 - q
      refine ⟨d, 0, d, by omega, by omega, by omega, .inr ?_⟩
      rw [show a + 0 + (b + d) + (n - d) = a + b + n by omega]
      omega

/-- For normalized cutoffs, the slope condition is equivalent to the intuitive
requirement that replacing a loss by a tie or a tie by a win preserves approval. -/
theorem slope_iff_order (q : Nat → Nat) (normalized : ∀ h, q h ≤ h + 1) :
    (∀ h, q h ≤ q (h + 1) ∧ q (h + 1) ≤ q h + 1) ↔
      ∀ h w, w ≤ h →
        (q (h + 1) ≤ w → q h ≤ w) ∧ (q h ≤ w → q (h + 1) ≤ w + 1) := by
  constructor
  · intro slope h w _
    have := slope h
    omega
  · intro order h
    have := normalized h
    have := normalized (h + 1)
    have lo := order h (q (h + 1))
    have hi := order h (q h)
    omega

/-- Encode a prefix as binary wins. A tie contributes a win exactly when
removing one possible non-tie lowers the cutoff. Here h is m minus ties seen. -/
@[expose] def score (m h a : Nat) : Nat := a + (c.atCount m - c.atCount h)

/-- A win adds one, a loss adds zero and a tie adds zero or one. -/
theorem score_step (m h a : Nat) :
    c.score m h (a + 1) = c.score m h a + 1 ∧
    (c.score m h a = c.score m (h + 1) a ∨
     c.score m h a = c.score m (h + 1) a + 1) := by
  have := c.slope h
  unfold score
  omega

/-- A single binary threshold preserves both forced verdicts and the exact
distance to the nearest possible decision on every feasible prefix. -/
theorem binary_reduction {m : Nat} (le : a + b + n ≤ m) :
    let u := c.score m (a + b + n) a
    let q := c.atCount m
    (c.Wins a b n ↔ q ≤ u) ∧ (c.Loses a b n ↔ u + n < q) ∧
      (c.CanForce a b n k ↔ min (q - u) (u + n + 1 - q) ≤ k) := by
  have := c.bounds le
  simp only [wins_iff, loses_iff, canForce_iff, score, distance]
  omega

end Cutoff
end SameVerdict
