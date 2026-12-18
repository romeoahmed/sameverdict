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
theorem cancel [DecidableEq ι] (a b : Finset ι) (k : ℕ) :
    #(a \ b) ≤ #(b \ a) + k ↔ #a ≤ #b + k := by
  have left := card_sdiff_add_card_inter a b
  have right := card_sdiff_add_card_inter b a
  rw [inter_comm b a] at right
  omega

variable (rows : Finset ι) (old new truth : ι → Y)

private theorem partition [DecidableEq ι] :
    let a := diff rows old truth
    let b := diff rows new truth
    (a \ b) ∪ (b \ a) ⊆ diff rows old new ∧
    ∀ i ∈ diff rows old new, vote old new truth i = Vote.ofSets (a \ b) (b \ a) i := by
  constructor
  · intro i hi
    simp only [diff, mem_filter, mem_union, mem_sdiff] at *
    grind
  · intro i hi
    simp only [vote, Vote.ofSets, diff, mem_filter, mem_sdiff] at *
    grind

variable (S : Schedule) (e : ℕ)

/-- Exact approval count for any cutoff. Two mistakes contribute a tie
only when the classifiers give different wrong answers. -/
theorem audit_count [DecidableEq ι] (c : Cutoff) (m : ℕ) (order : Finset ι → List ι)
    (perm : ∀ x, (order x).Perm x.toList) :
    let a := diff rows old truth
    let b := diff rows new truth
    let changes := diff rows old new
    #{x ∈ changes.powersetCard m | c.outcome S e (vote old new truth) (order x) = true} =
      c.approvals m #(a \ b) (#changes - (#(a \ b) + #(b \ a))) #(b \ a) := by
  intro a b changes
  obtain ⟨sub, agrees⟩ := partition rows old new truth
  have split := union_sdiff_of_subset sub
  have dis : Disjoint (a \ b) (b \ a) := sdiff_disjoint.mono_right sdiff_subset
  have eq := c.audit_count S e m order perm dis (ties := changes \ ((a \ b) ∪ (b \ a)))
    disjoint_sdiff (observe := vote old new truth) (by rw [split]; exact agrees)
  rw [split, card_sdiff_of_subset sub, card_union_of_disjoint dis] at eq
  exact eq

variable (α : Level) (k : ℕ)

/-- If the challenger saves at most `k` errors, at most an α fraction
of uniform m-subsets of the disagreements approve it, in any panel order. -/
theorem audit_size (order : Finset ι → List ι) (perm : ∀ x, (order x).Perm x.toList)
    (null : #(diff rows old truth) ≤ #(diff rows new truth) + k)
    (size : #(diff rows old new) = m + u) :
    α.den * #{x ∈ (diff rows old new).powersetCard m |
      (α.rule u k).outcome S e (vote old new truth) (order x) = true} ≤
    α.num * #((diff rows old new).powersetCard m) := by
  classical
  let a := diff rows old truth
  let b := diff rows new truth
  have dis : Disjoint (a \ b) (b \ a) := sdiff_disjoint.mono_right sdiff_subset
  have fit := card_le_card (partition rows old new truth).1
  rw [card_union_of_disjoint dis] at fit
  rw [audit_count rows old new truth S e _ _ order perm, card_powersetCard]
  have total := Nat.add_sub_of_le fit
  simpa only [total] using α.size_control (m := m) ((cancel a b k).mpr null) (total.trans size)

/-- A census approves exactly when the whole-batch gain exceeds the margin. -/
theorem census {xs : List ι} (order : xs.Perm (diff rows old new).toList) :
    (α.rule 0 k).outcome S e (vote old new truth) xs = true ↔
      #(diff rows new truth) + k < #(diff rows old truth) := by
  classical
  let a := diff rows old truth
  let b := diff rows new truth
  have dis : Disjoint (a \ b) (b \ a) := sdiff_disjoint.mono_right sdiff_subset
  obtain ⟨sub, agrees⟩ := partition rows old new truth
  have set : xs.toFinset = diff rows old new := by
    ext i
    simp only [List.mem_toFinset, order.mem_iff, mem_toList]
  rw [(α.rule 0 k).outcome_iff S e dis (order.nodup_iff.mpr (nodup_toList _))
    (fun i hi => agrees i (mem_toList.mp (order.mem_iff.mp hi))), set,
    inter_eq_right.mpr sub, inter_eq_right.mpr (subset_union_left.trans sub),
    card_union_of_disjoint dis, ← not_le, ← cancel]
  simp only [Level.rule, α.census _ k]
  dsimp only [a, b]
  omega

end SameVerdict.Classification
