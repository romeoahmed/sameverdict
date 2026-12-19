module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Lattice
public import SameVerdict.Frontier

import Mathlib.Tactic.TypeStar

/-!
# A price for each path

To finish by round `r`, a buyer must cross at least one link of every
blocking chain. The cheapest crossing prices each chain. The largest of
these prices is the minimum allowance for this input.
-/

@[expose] public section

namespace SameVerdict

open Finset

namespace Audit

variable {X V D : Type} (A : Audit X V D) {x : X} {r e : ℕ}

/-- Extra cost of passing mark u from t. Capacity violations cost infinity. -/
noncomputable def jump (x : X) (n t u : ℕ) : ℕ∞ :=
  if t + A.width n ≤ u then ⊤
  else ⨆ y, ⨆ _ : A.view t x = A.view t y, ((A.price (u + 1) - A.cap y : ℕ) : ℕ∞)

/-- Maximum bottleneck over chains ending before the verdict. The bottom
of an empty supremum is zero. The top of an empty infimum is infinity. -/
noncomputable def required (x : X) (r : ℕ) : ℕ∞ :=
  ⨆ s : ℕ → ℕ, ⨆ _ : s 0 = 0 ∧ ¬A.Decided x (s r) ∧ ∀ n < r, s n < s (n + 1),
    ⨅ n, ⨅ _ : n < r, A.jump x n (s n) (s (n + 1))

private theorem jump_gt (n t u : ℕ) :
    (e : ℕ∞) < A.jump x n t u ↔ t + A.width n ≤ u ∨
      ∃ y, A.view t x = A.view t y ∧ e < A.price (u + 1) - A.cap y := by
  unfold jump
  split <;> simp_all only [ENat.natCast_lt_top, lt_iSup_iff, ENat.natCast_lt_natCast,
    exists_prop, true_or, false_or]

private theorem gt_inf {ι : Sort*} {f : ι → ℕ∞} :
    (e : ℕ∞) < iInf f ↔ ∀ i, (e : ℕ∞) < f i := by
  simp only [← ENat.add_one_le_iff (ENat.natCast_lt_top e).ne, le_iInf_iff]

/-- Greedy meets the deadline on `x` exactly when the allowance covers
its path price. An infinite price rules out every finite allowance. -/
theorem required_le_iff :
    A.required x r ≤ e ↔ A.Decided x ((A.withExtra e).greedy r x) := by
  rw [← not_iff_not, not_le]
  change (e : ℕ∞) < A.required x r ↔ ¬(A.withExtra e).Decided x ((A.withExtra e).greedy r x)
  rw [deadline_iff]
  change (e : ℕ∞) < A.required x r ↔ ¬∃ q, (A.withExtra e).Legal q ∧ A.Decided x (q r x)
  rw [price_certificate_iff]
  simp only [required, lt_iSup_iff, exists_prop, gt_inf, jump_gt]
  exact exists_congr fun s => by
    simp only [forall_and, and_assoc]

open scoped Classical in
/-- An arbitrary finite law can be represented by nonnegative weights.
One greedy buyer attains the entire affordable mass simultaneously. -/
theorem quantile {M : Type} [AddCommMonoid M] [Preorder M] [CanonicallyOrderedAdd M]
    (s : Finset X) (w : X → M) (r e : ℕ) (z : M) :
    (∃ q, (A.withExtra e).Legal q ∧ z ≤ ∑ x ∈ s with A.Decided x (q r x), w x) ↔
      z ≤ ∑ x ∈ s with A.required x r ≤ e, w x := by
  constructor
  · rintro ⟨q, legal, success⟩
    refine success.trans (sum_le_sum_of_subset ?_)
    intro x hx
    obtain ⟨mem, done⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem, A.required_le_iff.mpr
      (((A.withExtra e).deadline_iff x r).mpr ⟨q, legal, done⟩)⟩
  · intro target
    refine ⟨_, (A.withExtra e).greedy_legal, ?_⟩
    simpa only [A.required_le_iff] using target

end Audit
namespace Schedule

variable (S : Schedule) {m d e r : ℕ}

/-- The monotone boundary searched by `Schedule.extra_for`. -/
def extraFor (m d r : ℕ) : ℕ∞ :=
  if d = 0 then 0
  else if S.room r < m then ⊤
  else ↑(first (S.price m - S.price d) fun e => m ≤ S.checkpoint m d e r)

theorem extraFor_le_iff :
    S.extraFor m d r ≤ e ↔ d = 0 ∨ m ≤ S.checkpoint m d e r := by
  unfold extraFor
  split
  · simp_all
  rename_i nonzero
  rw [or_iff_right nonzero]
  split
  · rename_i short
    exact iff_of_false (not_le.mpr (ENat.natCast_lt_top _))
      (fun le => short.not_ge (le.trans (S.room_bound _ _ _ _)))
  · rename_i fit
    rw [ENat.natCast_le_natCast, first_le_iff]
    · exact fun le ok => ok.trans (S.checkpoint_mono le)
    · rw [S.full (Nat.pos_of_ne_zero nonzero)]
      omega

end Schedule

namespace Decision

variable {α V : Type} {m d r e : ℕ} (D : Decision α V m) (S : Schedule)

/-- Each path succeeds exactly at or above its chain price. -/
theorem required_iff (x : Word α m) :
    (D.audit S 0).required x r ≤ e ↔ D.stop x ≤ (D.audit S e).greedy r x := by
  rw [Audit.required_le_iff]
  exact D.decided_iff S

/-- More allowance cannot delay greedy completion. This follows from
the same path price for every allowance, even with varying capacities. -/
theorem rounds_antitone (x : Word α m) : Antitone (D.rounds S x) := by
  intro e f le
  rw [D.rounds_le_iff, ← D.required_iff]
  exact le_trans ((D.required_iff S x).mpr ((D.rounds_le_iff S).mp le_rfl))
    (ENat.natCast_le_natCast.mpr le)

/-- The inverse calculation includes constant decisions and capacity failures. -/
theorem extraFor_iff (least : D.Minimum d) :
    S.extraFor m d r ≤ e ↔ ∃ q, (D.audit S e).Legal q ∧ ∀ x, D.stop x ≤ q r x := by
  rw [Schedule.extraFor_le_iff, D.deadline_iff S least]

/-- The same path attains the hard price for every calendar and deadline,
including an impossible deadline whose price is infinite. -/
theorem extraFor_attained (least : D.Minimum d) :
    ∃ x, ∀ (S : Schedule) (r : ℕ), (D.audit S 0).required x r = S.extraFor m d r := by
  obtain ⟨x, hard⟩ := D.hard_word least
  refine ⟨x, fun S r => eq_of_forall_ge_iff fun allowance => ?_⟩
  cases allowance using ENat.recTopCoe with
  | top => simp
  | coe e => rw [D.required_iff, Schedule.extraFor_le_iff, hard]

/-- The hard price is the supremum of the individual chain prices. -/
theorem extraFor_eq (least : D.Minimum d) (r : ℕ) :
    S.extraFor m d r = ⨆ x, (D.audit S 0).required x r := by
  refine eq_of_forall_ge_iff fun allowance => ?_
  cases allowance using ENat.recTopCoe with
  | top => simp
  | coe e =>
    simp only [D.extraFor_iff S least, iSup_le_iff, D.required_iff]
    exact ⟨fun ⟨q, legal, done⟩ x => (D.greedy_iff S).mpr ⟨q, legal, done x⟩,
      fun done => ⟨_, (D.audit S e).greedy_legal, done⟩⟩

end Decision
end SameVerdict
