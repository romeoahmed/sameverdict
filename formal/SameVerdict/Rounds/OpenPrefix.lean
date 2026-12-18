module

public import SameVerdict.Counting.Population
public import SameVerdict.Rounds.Insertion

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A finite tail bound from the longest open prefixes

Shuffle the first `T−1` positions of each word in the order induced by a
single permutation of the first `m−1` positions. This preserves the law,
even though `T` depends on the answers. Extend the original open prefix
to length `m−1`, then use the same permutation. Its shuffle contains
the shorter shuffle in order, so every missed deadline survives.
-/

@[expose] public section

namespace SameVerdict

open Finset

variable {α V : Type} {n t : ℕ}

namespace Word

private theorem first_indices (t m : ℕ) :
    (List.finRange m).filter (fun i => decide (i.val < t)) = (List.finRange m).take t := by
  have left : ((List.finRange m).take t).filter (fun i => decide (i.val < t)) =
      (List.finRange m).take t := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast, decide_eq_true_eq]
    simp only [List.length_take] at hj
    omega
  have right : ((List.finRange m).drop t).filter (fun i => decide (i.val < t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast, decide_eq_true_eq]
    omega
  conv => lhs; rw [← List.take_append_drop t (List.finRange m)]
  rw [List.filter_append, left, right, List.append_nil]

variable (π : Equiv.Perm (Fin n)) (x : Word α (n + 1))

/-- Indices below t in the order specified by the random permutation. -/
def prefixIndices (t : ℕ) :=
  ((List.ofFn π).map Fin.castSucc).filter fun i => decide (i.val < t)

private theorem idx_perm (le : t ≤ n) :
    (prefixIndices π t).Perm ((List.finRange (n + 1)).take t) := by
  rw [← first_indices, List.finRange_succ_last, List.filter_append]
  simp only [List.filter_cons, Fin.val_last, show ¬n < t by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, prefixIndices,
    List.ofFn_eq_map]
  exact (π.map_finRange_perm.map Fin.castSucc).filter _

private theorem prefix_perm (le : t ≤ n) :
    ((prefixIndices π t).map x.read).Perm (x.val.take t) := by
  have p := (idx_perm π le).map x.read
  rw [List.map_take, ← List.ofFn_eq_map, x.list_read] at p
  exact p

/-- Shuffle the first `t` positions according to their relative order in `π`. -/
def shufflePrefix (t : ℕ) (le : t ≤ n) : Word α (n + 1) :=
  ⟨(prefixIndices π t).map x.read ++ x.val.drop t, by
    rw [List.length_append, (prefix_perm π x le).length_eq, List.length_take,
      List.length_drop, x.property]
    omega⟩

private theorem shuffle_take (le : t ≤ n) :
    (x.shufflePrefix π t le).val.take t = (prefixIndices π t).map x.read := by
  apply List.take_left'
  rw [(prefix_perm π x le).length_eq, List.length_take, x.property]
  omega

private theorem shuffle_drop (le : t ≤ n) :
    (x.shufflePrefix π t le).val.drop t = x.val.drop t := by
  apply List.drop_left'
  rw [(prefix_perm π x le).length_eq, List.length_take, x.property]
  omega

private theorem shuffle_perm (le : t ≤ n) : (x.shufflePrefix π t le).val.Perm x.val :=
  ((prefix_perm π x le).append_right _).trans (List.Perm.of_eq (List.take_append_drop ..))

private theorem shuffle_inj (le : t ≤ n) :
    Function.Injective (fun y : Word α (n + 1) => y.shufflePrefix π t le) := by
  intro y z eq
  have head := congrArg (fun w : Word α (n + 1) => w.val.take t) eq
  have tail := congrArg (fun w : Word α (n + 1) => w.val.drop t) eq
  simp only [shuffle_take] at head
  simp only [shuffle_drop] at tail
  have same : y.val.take t = z.val.take t := by
    apply agree.mpr
    intro i hi
    apply List.map_inj_left.mp head
    rw [(idx_perm π le).mem_iff, ← first_indices, List.mem_filter]
    exact ⟨List.mem_finRange _, decide_eq_true hi⟩
  apply Subtype.ext
  exact (List.take_append_drop t y.val).symm.trans (by rw [same, tail, List.take_append_drop])

private theorem shuffle_sublist {y : Word α (n + 1)} (le : t ≤ n)
    (eq : x.val.take t = y.val.take t) :
    ((x.shufflePrefix π t le).val.take t).Sublist
      ((y.shufflePrefix π n le_rfl).val.take n) := by
  rw [shuffle_take, shuffle_take, List.map_congr_left (g := y.read) (l := prefixIndices π t)
    (fun i hi => agree.mp eq i (of_decide_eq_true (List.mem_filter.mp hi).2))]
  have all : prefixIndices π n = (List.ofFn π).map Fin.castSucc := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact decide_eq_true j.isLt
  rw [all]
  exact List.filter_sublist.map _

end Word
namespace Decision

variable (D : Decision α V (n + 1)) (S : Schedule)
  (π : Equiv.Perm (Fin n)) (x : Word α (n + 1))

private theorem time_le : D.stop x - 1 ≤ n := by have := D.stop_le x; omega

private def shuffle := x.shufflePrefix π (D.stop x - 1) (D.time_le x)

/-- The last open prefix and the first decisive prefix keep their
multisets, so both sides of the stopping time are preserved. -/
private theorem shuffle_stop : D.stop (D.shuffle π x) = D.stop x := by
  let y := D.shuffle π x
  let t := D.stop x - 1
  have perm : y.val.Perm x.val := Word.shuffle_perm _ _ _
  have tail : y.val.drop t = x.val.drop t := Word.shuffle_drop _ _ _
  have done : D.stop y ≤ D.stop x := by
    apply D.stop_of_perm (le_refl _)
    apply perm.symm.take
    rw [show D.stop x = t + (D.stop x - t) by omega, ← List.drop_drop, ← List.drop_drop,
      tail]
  apply Nat.le_antisymm done
  apply Nat.le_of_not_lt
  intro early
  have : D.stop x ≤ t := D.stop_of_perm (by omega : D.stop y ≤ t)
    (perm.take (List.Perm.of_eq tail))
  omega

private theorem shuffle_inj : Function.Injective (D.shuffle π) := by
  intro x y eq
  have stop := congrArg D.stop eq
  rw [shuffle_stop, shuffle_stop] at stop
  unfold shuffle at eq
  simp only [stop] at eq
  exact Word.shuffle_inj π (D.time_le y) eq

variable {r e : ℕ}

private theorem pad_late (sorted : S.Sorted (n + 1)) {y : Word α (n + 1)}
    (same : x.val.take (D.stop x - 1) = y.val.take (D.stop x - 1))
    (last : D.stop y = n + 1)
    (late : (D.audit S e).greedy r (D.shuffle π x) < D.stop (D.shuffle π x)) :
    let z := y.shufflePrefix π n le_rfl
    (D.audit S e).greedy r z < D.stop z := by
  intro z
  have openZ : n < D.stop z := by
    have perm := (Word.shuffle_perm π y le_rfl).take
      (List.Perm.of_eq (Word.shuffle_drop π y le_rfl))
    exact Nat.lt_of_not_ge fun early => Nat.not_le.mpr (by omega : n < D.stop y)
      (D.stop_of_perm early perm)
  rw [D.shuffle_stop] at late
  have sub := Word.shuffle_sublist π x (D.time_le x) same
  exact D.miss_of_sublist S sorted ((List.take_sublist_take_left
    (show (D.audit S e).greedy r (D.shuffle π x) ≤ D.stop x - 1 by omega)).trans sub) openZ

/-- To bound the tail on any permutation-closed support, it suffices to
check shuffles of open prefixes of length `n`. The common denominator
is `n!`. The bound need not be attained by a uniform full word. -/
theorem longest_open {s : Finset (Word α (n + 1))} (closed : PermutationClosed s)
    (sorted : S.Sorted (n + 1)) (e r cap : ℕ)
    (bound : ∀ y : Word α (n + 1), D.stop y = n + 1 →
      #{π : Equiv.Perm (Fin n) | let z := y.shufflePrefix π n le_rfl
        (D.audit S e).greedy r z < D.stop z} ≤ cap) :
    n.factorial * #{x ∈ s | (D.audit S e).greedy r x < D.stop x} ≤ #s * cap := by
  classical
  let f := fun y => if (D.audit S e).greedy r y < D.stop y then 1 else 0
  have avg (π : Equiv.Perm (Fin n)) : (∑ x ∈ s, f (D.shuffle π x)) = ∑ x ∈ s, f x :=
    closed.transport _ (D.shuffle_inj π) (fun x => Word.shuffle_perm π x (D.time_le x)) f
  calc
    _ = ∑ x ∈ s, ∑ π : Equiv.Perm (Fin n), f (D.shuffle π x) := by
      rw [sum_comm, card_filter]
      simp only [avg, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      rfl
    _ ≤ ∑ _x ∈ s, cap := by
      apply sum_le_sum
      intro x _
      by_cases pos : 0 < D.stop x
      · obtain ⟨y, same, last, _⟩ := D.tight_completion (by omega : D.stop x - 1 < D.stop x)
        apply le_trans _ (bound y last)
        rw [card_filter]
        apply sum_le_sum
        intro π _
        unfold f
        split
        · rename_i late
          rw [ite_eq_left (D.pad_late S π x sorted same last late)]
        · exact Nat.zero_le _
      · simp [f, D.shuffle_stop, Nat.eq_zero_of_not_pos pos]
    _ = #s * cap := by simp

end Decision
end SameVerdict
