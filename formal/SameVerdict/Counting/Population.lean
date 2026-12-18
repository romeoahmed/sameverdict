module

public import Mathlib.Data.Fintype.Perm
public import SameVerdict.Order

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Sampling a fixed population by shuffling its IDs

Only the positions need to be finite. The alphabet may be infinite.
First fix the draw of IDs, then average over the possible assignments
of the population values to those IDs.
-/

@[expose] public section

namespace SameVerdict

open Finset

variable {α V : Type} {N m : ℕ}

namespace Word

/-- Match positions value by value to realize any rearrangement of a word. -/
theorem reindex {x y : Word α N} (perm : y.val.Perm x.val) :
    ∃ π : Equiv.Perm (Fin N), read y = read x ∘ π := by
  classical
  have count (z : Word α N) (v : α) :
      Fintype.card {i // read z i = v} = z.val.count v := by
    rw [Fintype.card_subtype]
    exact (List.Vector.count_toList v z).symm
  let matchValue (v : α) : {i // read y i = v} ≃ {i // read x i = v} :=
    Fintype.equivOfCardEq (by rw [count, count, perm.count_eq])
  exact ⟨Equiv.ofFiberEquiv matchValue, funext fun i => (Equiv.ofFiberEquiv_map matchValue i).symm⟩

open scoped Classical in
/-- Distinct assignments of a fixed multiset of values to N named positions. -/
noncomputable def orbit (x : Word α N) := univ.image x.permute

@[simp] theorem mem_orbit {x y : Word α N} : y ∈ x.orbit ↔ y.val.Perm x.val := by
  classical
  rw [orbit, mem_image]
  constructor
  · rintro ⟨π, _, rfl⟩
    exact x.permute_perm π
  · intro perm
    obtain ⟨π, eq⟩ := reindex perm
    exact ⟨π, mem_univ _, Subtype.ext (by simp only [permute, ofFn, ← eq, list_read])⟩

theorem orbit_closed (x : Word α N) : PermutationClosed x.orbit := by
  intro y hy z perm
  exact mem_orbit.mpr (perm.trans (mem_orbit.mp hy))

theorem orbit_nonempty (x : Word α N) : x.orbit.Nonempty :=
  ⟨x, mem_orbit.mpr (List.Perm.refl _)⟩

variable {M : Type} [AddCommMonoid M]

theorem rearrange (x : Word α N) (π : Equiv.Perm (Fin N)) (f : Word α N → M) :
    ∑ y ∈ x.orbit, f (y.permute π) = ∑ y ∈ x.orbit, f y :=
  Order.uniform ⟨fun _ => π.symm, fun _ _ _ _ => rfl⟩ (x.orbit_closed) f

theorem same_law {x y : Word α N} (perm : y.val.Perm x.val) (f : Word α N → M) :
    ∑ π, f (y.permute π) = ∑ π, f (x.permute π) := by
  obtain ⟨σ, eq⟩ := reindex perm
  simp only [permute, eq]
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun π => f (x.permute π)

/-- The average over public ID orders equals the average over distinct words. -/
theorem uniform (x : Word α N) (f : Word α N → M) :
    #x.orbit • ∑ π, f (x.permute π) = N.factorial • ∑ y ∈ x.orbit, f y := by
  calc
    _ = ∑ y ∈ x.orbit, ∑ π, f (y.permute π) := by
      rw [← sum_const]
      exact sum_congr rfl fun y hy => (same_law (mem_orbit.mp hy) f).symm
    _ = _ := by
      rw [sum_comm]
      simp only [rearrange, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The ordered panel, frozen before any ID is purchased. -/
def sample (x : Word α N) (fit : m ≤ N) : Word α m :=
  ⟨x.val.take m, by simp [x.property, fit]⟩

private def replaceSample (O : Order α m) (fit : m ≤ N) (x : Word α N) : Word α N :=
  ⟨(O.place (x.sample fit)).val ++ x.val.drop m, by
    rw [List.length_append, (O.place _).property, List.length_drop, x.property,
      Nat.add_sub_of_le fit]⟩

private theorem sample_eq (O : Order α m) (fit : m ≤ N) (x : Word α N) :
    (replaceSample O fit x).sample fit = O.place (x.sample fit) := by
  apply Subtype.ext
  let y := O.place (x.sample fit)
  change (y.val ++ x.val.drop m).take m = y.val
  simpa only [y.property] using List.take_left (l₁ := y.val) (l₂ := x.val.drop m)

/-- A buyer's adaptive reordering of just the drawn panel also preserves
the population histogram. Its order may depend on the IDs in the draw. -/
theorem uniform_sample (x : Word α N) (fit : m ≤ N) (O : Order α m) (f : Word α m → M) :
    ∑ y ∈ x.orbit, f (O.place (y.sample fit)) = ∑ y ∈ x.orbit, f (y.sample fit) := by
  have inj : Function.Injective (replaceSample O fit) := by
    intro a b eq
    have both : (O.place (a.sample fit)).val ++ a.val.drop m =
        (O.place (b.sample fit)).val ++ b.val.drop m := congrArg Subtype.val eq
    obtain ⟨orders, rest⟩ := List.append_inj both
      ((O.place _).property.trans (O.place _).property.symm)
    have first : a.val.take m = b.val.take m :=
      congrArg Subtype.val (O.injective (Subtype.ext orders))
    exact Subtype.ext (by
      rw [← List.take_append_drop m a.val, ← List.take_append_drop m b.val, rest, first])
  have perm (y : Word α N) : (replaceSample O fit y).val.Perm y.val :=
    ((O.perm (y.sample fit)).append_right (y.val.drop m)).trans
      (List.Perm.of_eq (List.take_append_drop _ _))
  simpa only [sample_eq] using
    x.orbit_closed.transport _ inj perm (fun y => f (sample y fit))

/-- For each draw, compare losses on a common response stream. Averaging
over placements then gives one population assignment on which the buyer's
mean loss over draws is at least the baseline's. The buyer may depend
on the drawn IDs. Both sides are sums over the same set of permutations. -/
theorem worst_assignment [LinearOrder M] [IsOrderedCancelAddMonoid M]
    (x : Word α N) (fit : m ≤ N)
    (O : Equiv.Perm (Fin N) → Order α m)
    (loss : Word α m → M) (cost : Equiv.Perm (Fin N) → Word α m → M)
    (dominates : ∀ π y, loss y ≤ cost π ((O π).place y)) :
    ∃ z ∈ x.orbit, ∑ π, loss ((x.permute π).sample fit) ≤
      ∑ π, cost π ((z.permute π).sample fit) := by
  by_contra! worse
  have strict := sum_lt_sum_of_nonempty x.orbit_nonempty worse
  rw [sum_comm, sum_const, x.uniform (fun y => loss (y.sample fit))] at strict
  have bound (π : Equiv.Perm (Fin N)) :
      ∑ y ∈ x.orbit, loss (y.sample fit) ≤ ∑ y ∈ x.orbit, cost π ((y.permute π).sample fit) := by
    rw [x.rearrange π (fun y => cost π (y.sample fit)), ← x.uniform_sample fit (O π) (cost π)]
    exact sum_le_sum fun _ _ => dominates _ _
  refine strict.not_ge ?_
  simpa only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin] using
    sum_le_sum (s := univ) fun π _ => bound π

end Word

/-- For any set of desired verdicts, some assignment makes the buyer
fail to deliver one by the deadline at least as often as greedy. Use
`fun _ => true` for any decision or `id` for a timely approval. Buyers
can use drawn IDs but must respect the cap on every panel. -/
theorem Decision.sample_minimax (D : Decision α V m) (S : Schedule) (x : Word α N) (fit : m ≤ N)
    {e r : ℕ} {p : Fin m → ℕ} (sorted : Monotone p)
    (price : ∀ t ≤ m, S.price t = bill p t)
    (O : Equiv.Perm (Fin N) → Order α m) (q : Equiv.Perm (Fin N) → ℕ → Word α m → ℕ)
    (policy : ∀ π, (D.audit S e).Policy (q π))
    (paid : ∀ π n y, bill (p ∘ (O π).ids y) (q π n y) ≤ S.price (D.stop ((O π).place y)) + e)
    (wanted : V → Bool) (success : Equiv.Perm (Fin N) → Word α m → Bool)
    (exact : ∀ π y, success π ((O π).place y) = true →
      (O π).Forced D y (q π r y) ∧ wanted (D.verdict ((O π).place y)) = true) :
    ∃ z ∈ x.orbit, #{π | success π ((z.permute π).sample fit) = false} ≥
      #{π | let y := (x.permute π).sample fit
        wanted (D.verdict y) = false ∨ (D.audit S e).greedy r y < D.stop y} := by
  simp only [card_filter]
  apply x.worst_assignment fit O
    (fun y => if wanted (D.verdict y) = false ∨ (D.audit S e).greedy r y < D.stop y then 1 else 0)
    (fun π z => if success π z = false then 1 else 0)
  intro π y
  by_cases h : success π ((O π).place y) = true
  · obtain ⟨forced, desired⟩ := exact π y h
    rw [D.invariant ((O π).perm y)] at desired
    have met := (O π).deadline D sorted price (policy π) (paid π) y r forced
    simp [desired, not_lt.mpr met]
  · rw [ite_eq_left (Bool.eq_false_iff.mpr h)]
    split <;> decide

end SameVerdict
