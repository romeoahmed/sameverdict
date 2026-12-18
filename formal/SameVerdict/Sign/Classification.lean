module

public import SameVerdict.Sign.Sampling

/-!
# Comparing whole-batch error counts by sampling only disagreements

The prediction maps determine the sampling frame. Only a purchased label
determines its vote. Common mistakes cancel from the loss comparison.
-/

@[expose] public section

namespace SameVerdict.Classification

open Finset

variable {ι Y : Type} [DecidableEq Y] {m u : ℕ}

/-- Rows where two functions differ. With a truth map this gives the error set. -/
def diff (rows : Finset ι) (f g : ι → Y) : Finset ι := {i ∈ rows | f i ≠ g i}

/-- Vote on a disagreement, including the multiclass case where both are wrong. -/
def vote (old new truth : ι → Y) (i : ι) : Vote :=
  if truth i = new i then .win else if truth i = old i then .loss else .tie

/-- Subtracting the common errors preserves the comparison. -/
theorem cancel [DecidableEq ι] (a b : Finset ι) : #(a \ b) ≤ #(b \ a) ↔ #a ≤ #b := by
  have left := card_sdiff_add_card_inter a b
  have right := card_sdiff_add_card_inter b a
  rw [inter_comm b a] at right
  omega

variable (rows : Finset ι) (old new truth : ι → Y)

private theorem partition [DecidableEq ι] :
    let a := diff rows old truth
    let b := diff rows new truth
    (a \ b) ∪ (b \ a) ⊆ diff rows old new ∧
    ∀ i ∈ diff rows old new, vote old new truth i = Level.sign (a \ b) (b \ a) i := by
  constructor
  · intro i hi
    simp only [diff, mem_filter, mem_union, mem_sdiff] at *
    grind
  · intro i hi
    simp only [vote, Level.sign, diff, mem_filter, mem_sdiff] at *
    grind

variable (α : Level) (S : Schedule) (e : ℕ)

/-- If the challenger makes at least as many mistakes, at most an α fraction
of uniform m-subsets of the disagreements approve it, in any panel order. -/
theorem audit_size (order : Finset ι → List ι) (perm : ∀ x, (order x).Perm x.toList)
    (null : #(diff rows old truth) ≤ #(diff rows new truth))
    (size : #(diff rows old new) = m + u) :
    α.den * #{x ∈ (diff rows old new).powersetCard m |
      α.outcome S u e (vote old new truth) (order x) = true} ≤
    α.num * #((diff rows old new).powersetCard m) := by
  classical
  let a := diff rows old truth
  let b := diff rows new truth
  obtain ⟨sub, agrees⟩ := partition rows old new truth
  have split := union_sdiff_of_subset sub
  have dis : Disjoint (a \ b) (b \ a) := sdiff_disjoint.mono_right sdiff_subset
  have counts := size
  rw [← split, card_union_of_disjoint disjoint_sdiff, card_union_of_disjoint dis] at counts
  rw [← split]
  exact α.audit_size S e order perm dis disjoint_sdiff ((cancel a b).mpr null)
    counts (by rw [split]; exact agrees)

/-- A census of disagreements approves exactly a strict whole-batch improvement. -/
theorem census {xs : List ι} (order : xs.Perm (diff rows old new).toList) :
    α.outcome S 0 e (vote old new truth) xs = true ↔
      #(diff rows new truth) < #(diff rows old truth) := by
  classical
  let a := diff rows old truth
  let b := diff rows new truth
  have dis : Disjoint (a \ b) (b \ a) := sdiff_disjoint.mono_right sdiff_subset
  obtain ⟨sub, agrees⟩ := partition rows old new truth
  have set : xs.toFinset = diff rows old new := by
    ext i
    simp only [List.mem_toFinset, order.mem_iff, mem_toList]
  rw [α.outcome_iff S 0 e dis (order.nodup_iff.mpr (nodup_toList _))
    (fun i hi => agrees i (mem_toList.mp (order.mem_iff.mp hi))), set,
    inter_eq_right.mpr sub, inter_eq_right.mpr (subset_union_left.trans sub),
    card_union_of_disjoint dis, α.census, ← not_le, ← cancel]
  dsimp only [a, b]
  omega

end SameVerdict.Classification
