module

public import SameVerdict.Schedule

/-!
# Inserting observations into an open prefix

A missed deadline has a certificate that survives insertions. The prefix
seen on the failing run can be embedded, in order, into any longer open
prefix. That run must miss the same deadline.
-/

public section

namespace SameVerdict.Decision

variable {α V : Type} {m e r t j : Nat}

/-- Even if all insertions occur first, the original `i` answers appear
within the first `i + d` positions. -/
private theorem take_shift {xs ys : List α} (sub : xs.Sublist ys) (i d : Nat)
    (len : ys.length ≤ xs.length + d) :
    (xs.take i).Sublist (ys.take (i + d)) := by
  induction sub generalizing i d with
  | slnil => simp
  | @cons xs ys x sub ih =>
    have := sub.length_le
    cases d with
    | zero => simp at len; omega
    | succ d =>
      rw [← Nat.add_assoc, List.take_succ_cons]
      exact (ih i d (by simp at len; omega)).cons x
  | cons_cons x _ ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons]
      exact (ih i d (by simp at len; omega)).cons_cons x

variable (D : Decision α V m) (S : Schedule) {x y : Word α m}

/-- Each extra observation in the open prefix can advance the greedy
endpoint by at most one position, even with varying batch capacities. -/
theorem greedy_shift (sorted : S.Sorted m)
    (sub : (x.val.take t).Sublist (y.val.take j)) (pending : j < D.stop y)
    (le : (D.audit S e).greedy r x ≤ t) :
    (D.audit S e).greedy r y ≤ (D.audit S e).greedy r x + (j - t) := by
  have openX : t < D.stop x := by
    obtain ⟨rest, perm⟩ := sub.exists_perm_append
    exact Nat.lt_of_not_ge fun done => Nat.not_le.mpr pending (D.certificate done perm).1
  have len := sub.length_le
  have hx := D.stop_le x
  have hy := D.stop_le y
  rw [List.length_take, List.length_take, x.property, y.property] at len
  induction r with
  | zero => simp [Audit.greedy]
  | succ r ih =>
    let i := (D.audit S e).greedy r x
    have before : i ≤ t := Nat.le_trans ((D.audit S e).greedy_advance r x) le
    have prev := ih before
    have align := take_shift sub i (j - t) (by
      rw [List.length_take, List.length_take, x.property, y.property]; omega)
    rw [List.take_take, List.take_take, Nat.min_eq_left before,
      Nat.min_eq_left (by omega : i + (j - t) ≤ j)] at align
    have base := D.earliest_of_sublist (Nat.lt_of_le_of_lt before openX) align
    have earlier := (D.staircase y prev).1
    rw [Audit.greedy, Audit.greedy, D.step_eq S (by omega), D.step_eq S (by omega)]
    exact S.endpoint_shift sorted (Nat.le_add_right _ _) prev (by unfold i at base; omega)

/-- Any open prefix containing all answers seen by greedy, in order,
also witnesses a missed deadline. -/
theorem miss_of_sublist (sorted : S.Sorted m)
    (sub : (x.val.take ((D.audit S e).greedy r x)).Sublist (y.val.take j))
    (pending : j < D.stop y) :
    (D.audit S e).greedy r y < D.stop y := by
  have shift := D.greedy_shift S sorted sub pending (Nat.le_refl _)
  have len := sub.length_le
  rw [List.length_take, List.length_take, x.property, y.property] at len
  have bound : (D.audit S e).greedy r x ≤ m := ((D.audit S e).greedy_bounds r x).1
  omega

end SameVerdict.Decision
