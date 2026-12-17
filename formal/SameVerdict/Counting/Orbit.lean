module

public import SameVerdict.Decision
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rearrangements of a finite, permutation-closed support
-/

@[expose] public section

namespace SameVerdict

open Finset

/-- A sample space invariant under every permutation of the labels. -/
def PermutationClosed {α : Type} {m : ℕ} (s : Finset (Word α m)) : Prop :=
  ∀ x ∈ s, ∀ y : Word α m, y.val.Perm x.val → y ∈ s

variable {α : Type} {m : ℕ}

/-- An injective rearrangement of words is measure preserving on any
permutation-closed finite support. -/
theorem PermutationClosed.transport {s : Finset (Word α m)} (closed : PermutationClosed s)
    (g : Word α m → Word α m) (inj : Function.Injective g)
    (perm : ∀ x, (g x).val.Perm x.val) {M : Type} [AddCommMonoid M] (f : Word α m → M) :
    ∑ x ∈ s, f (g x) = ∑ x ∈ s, f x := by
  classical
  have sub : s.image g ⊆ s := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact closed x hx _ (perm x)
  rw [← sum_image inj.injOn, eq_of_subset_of_card_le sub
    (by rw [card_image_of_injective s inj])]

end SameVerdict
