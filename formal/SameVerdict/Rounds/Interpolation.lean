module

public import SameVerdict.Schedule

/-!
# Round counts with a fixed stopped histogram

For any symmetric rule, the last answer has to be decisive. With it fixed,
every permutation of the preceding answers is admissible. Adjacent swaps
change at most one path height, so they cannot skip a round under a stable
schedule.
-/

@[expose] public section

namespace SameVerdict

/-- Propagate a property along the adjacent swaps generating a permutation. -/
private theorem move {α : Type} {l r : List α} (h : l.Perm r) (P : List α → Prop)
    (swap : ∀ (xs : List α) a b ys, P (xs ++ a :: b :: ys) → P (xs ++ b :: a :: ys)) :
    P l → P r := by
  suffices ∀ xs, P (xs ++ l) → P (xs ++ r) from this []
  induction h with
  | nil => exact fun _ h => h
  | cons a _ ih =>
    intro xs
    simpa using ih (xs ++ [a])
  | swap a b ys => exact fun xs => swap xs b a ys
  | trans _ _ ih jh => exact fun xs h => jh xs (ih xs h)

private theorem swap_take {α : Type} (xs : List α) (a b : α) (ys : List α)
    (t : Nat) (ne : t ≠ xs.length + 1) :
    ((xs ++ a :: b :: ys).take t).Perm ((xs ++ b :: a :: ys).take t) := by
  rw [List.take_append, List.take_append]
  refine List.Perm.append_left _ ?_
  match h : t - xs.length with
  | 0 => simp
  | 1 => omega
  | n + 2 => exact List.Perm.swap _ _ _

/-- Bring the two possible final answers together. The reordered lists
then agree up to their last two positions. -/
private theorem align {α : Type} {xs ys : List α} {a b : α}
    (same : (xs ++ [a]).Perm (ys ++ [b])) :
    ∃ u v, xs.Perm u ∧ ys.Perm v ∧ ∀ i < xs.length, u.take i = v.take i := by
  classical
  by_cases eq : a = b
  · subst b
    exact ⟨ys, ys, (List.perm_append_right_iff _).mp same, .refl _, fun _ _ => rfl⟩
  have ⟨hb, py⟩ : b ∈ xs ∧ ys.Perm (a :: xs.erase b) := by
    simpa [List.cons_perm_iff_perm_erase, eq, Ne.symm eq] using
      (List.perm_append_singleton b ys).symm.trans
        (same.symm.trans (List.perm_append_singleton a xs))
  refine ⟨_, _, (List.perm_cons_erase hb).trans (List.perm_append_singleton ..).symm,
    py.trans (List.perm_append_singleton ..).symm, fun i hi => ?_⟩
  have fit : i ≤ (xs.erase b).length := by rw [List.length_erase_of_mem hb]; omega
  rw [List.take_append_of_le_length fit, List.take_append_of_le_length fit]

/-- A shift to an earlier position never raises the marginal price, or
waiting one round never reduces capacity. -/
def Schedule.Stable (S : Schedule) (m : Nat) : Prop :=
  S.Sorted m ∨ ∀ i, S.width i ≤ S.width (i + 1)

namespace Decision

variable {α V : Type} {m t k : Nat} (D : Decision α V m) {x y : Word α m}

/-- On an open prefix only the multiset matters for the next request. -/
theorem earliest_le_of_perm (openX : t < D.stop x)
    (perm : (x.val.take t).Perm (y.val.take t)) :
    D.earliest y t ≤ D.earliest x t := by
  obtain ⟨z, eq, hit⟩ := D.earliest_attained x t
  obtain ⟨v, rfl⟩ := x.fill_of_prefix eq
  have le := D.open_earliest openX
  have both := perm.append_right (v.val.take (D.earliest x t - t))
  rw [← x.take_fill, ← y.take_fill, Nat.add_sub_of_le (Nat.le_of_lt le)] at both
  exact D.earliest_le_iff.mpr ⟨_, y.fill_prefix v, D.stop_of_perm (Nat.le_of_eq hit) both⟩

/-- If all but one open prefix agree as multisets, the round counts
differ by at most one. The statement also applies with x and y exchanged. -/
theorem rounds_one_change (stop : D.stop x = D.stop y)
    (S : Schedule) (stable : S.Stable m) (e i : Nat)
    (near : ∀ t < D.stop x, t ≠ i → (x.val.take t).Perm (y.val.take t)) :
    D.rounds S x e ≤ D.rounds S y e + 1 := by
  let X (j : Nat) := (D.audit S e).greedy j x
  let Y (j : Nat) := (D.audit S e).greedy j y
  let n := D.rounds S y e
  have hit : D.stop y ≤ Y n := (D.rounds_le_iff S).mp (Nat.le_refl _)
  rw [D.rounds_le_iff]
  apply Nat.le_of_not_gt
  intro late
  change X (n + 1) < D.stop x at late
  have openX (j : Nat) (le : j ≤ n) : X j < D.stop x :=
    Nat.lt_of_le_of_lt ((D.audit S e).greedy_mono (Nat.le_succ_of_le le) x) late
  have openY (j : Nat) (lt : j < n) : Y j < D.stop y :=
    Nat.lt_of_not_ge fun done => Nat.not_le.mpr lt ((D.rounds_le_iff S).mpr done)
  have grow (j : Nat) (le : j ≤ n) : X j < X (j + 1) :=
    (D.audit S e).step_progress j (mt (D.decided_iff S).mp (Nat.not_le.mpr (openX j le)))
  have same (t : Nat) (lt : t < D.stop x) (ne : t ≠ i) : D.earliest y t ≤ D.earliest x t :=
    D.earliest_le_of_perm lt (near t lt ne)
  have rise (w : Word α m) (a : Nat) : D.earliest w (a + 1) ≤ D.earliest w a + 1 := by
    simpa using (D.staircase w (Nat.le_succ a)).2
  rcases stable with prices | capacity
  · -- At nondecreasing prices, a one-position lead cannot grow.
    have ahead (j : Nat) (le : j ≤ n) : Y j ≤ X j + 1 := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have lt := openX j (by omega)
        specialize ih (by omega)
        have base : D.earliest y (Y j) ≤ D.earliest x (X j) + 1 := by
          refine Nat.le_trans (D.staircase y ih).1 ?_
          by_cases eq : X j = i
          · have := openX (j + 1) le
            have := grow j (by omega)
            exact Nat.le_trans (same _ (by omega) (by omega)) (rise x _)
          exact Nat.le_trans (rise y _) (Nat.add_le_add_right (same _ lt eq) _)
        unfold Y X
        rw [Audit.greedy, Audit.greedy, D.step_eq S (openY j le), D.step_eq S lt]
        exact S.endpoint_shift prices (Nat.le_succ _) ih base
    have := ahead n (Nat.le_refl _)
    have := grow n (Nat.le_refl _)
    omega
  · -- At nondecreasing capacities, replay the other run one round later.
    have before (j : Nat) (le : j ≤ n) (small : X j ≤ i) : Y j ≤ X j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have lt := openX j (by omega)
        have inc := grow j (by omega)
        specialize ih (by omega) (by omega)
        unfold Y X
        rw [Audit.greedy, Audit.greedy, D.step_eq S (openY j le), D.step_eq S lt]
        exact S.endpoint_mono ih (Nat.le_trans (D.staircase y ih).1
          (same _ lt (by omega))) (Nat.le_refl _)
    have ahead (j : Nat) (le : j ≤ n) : Y j ≤ X (j + 1) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        by_cases eq : X (j + 1) = i
        · exact Nat.le_trans (before _ le (Nat.le_of_eq eq)) (Nat.le_of_lt (grow _ le))
        have lt := openX (j + 1) le
        specialize ih (by omega)
        have base := Nat.le_trans (D.staircase y ih).1 (same _ lt eq)
        unfold Y X
        rw [Audit.greedy, Audit.greedy, D.step_eq S (openY j le), D.step_eq S lt]
        obtain ⟨fit, cap, bill⟩ := S.le_endpoint_iff.mp
          (Nat.le_refl (S.endpoint m e j (Y j) (D.earliest y (Y j))))
        exact S.le_endpoint_iff.mpr ⟨fit, Nat.le_trans cap (Nat.add_le_add ih (capacity j)),
          Nat.le_trans bill (Nat.add_le_add_right (S.mono base) _)⟩
    have := ahead n (Nat.le_refl _)
    omega

/-- With the serial stop fixed even the decisive answer can be omitted
from the prefix needed to reconstruct purchases. -/
theorem greedy_before_stop (stop : D.stop x = D.stop y)
    (same : x.val.take (D.stop x - 1) = y.val.take (D.stop x - 1))
    (S : Schedule) (e i : Nat) : (D.audit S e).greedy i x = (D.audit S e).greedy i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let A := D.audit S e
    by_cases done : D.stop x ≤ A.greedy i x
    · have other : D.stop y ≤ A.greedy i y := by rw [← stop, ← ih]; exact done
      rw [A.greedy_stops ((D.decided_iff S).mpr done),
        A.greedy_stops ((D.decided_iff S).mpr other), ih]
    · exact A.greedy_legal.causal i x y ih (prefix_eq (by omega) same)

/-- Any replacement of the unread suffix preserves the stop, verdict
and purchases, including the whole last order. -/
theorem replay_prefix (same : x.val.take (D.stop x) = y.val.take (D.stop x)) :
    D.stop x = D.stop y ∧ D.verdict x = D.verdict y ∧
      ∀ S e, D.rounds S x e = D.rounds S y e ∧
        (D.audit S e).greedy m x = (D.audit S e).greedy m y := by
  have le : D.stop y ≤ D.stop x := D.stop_of_perm (Nat.le_refl _) (List.Perm.of_eq same)
  have stop := Nat.le_antisymm
    (D.stop_of_perm (Nat.le_refl _) (List.Perm.of_eq (prefix_eq le same.symm))) le
  refine ⟨stop, D.stop_le_iff.mp (Nat.le_refl _) y same, fun S e => ?_⟩
  have trace := D.greedy_before_stop stop (prefix_eq (Nat.sub_le _ 1) same) S e
  exact ⟨by simp only [rounds, trace, stop], trace m⟩

/-- Every permutation before the decisive answer keeps that answer decisive. -/
private theorem reorder (stop : D.stop x = k + 1) {xs : List α}
    (perm : (x.val.take k).Perm xs) :
    ∃ y : Word α m, D.stop y = k + 1 ∧
      (y.val.take (k + 1)).Perm (x.val.take (k + 1)) ∧ y.val.take k = xs := by
  have fit := D.stop_le x
  have size : xs.length = k := perm.length_eq.symm.trans (List.length_take_of_le
    (by rw [x.property]; omega))
  let y : Word α m := ⟨xs ++ x.val.drop k, by simp [size, x.property]; omega⟩
  have first : y.val.take k = xs := List.take_left' size
  have tail : y.val.drop k = x.val.drop k := List.drop_left' size
  have last : (x.val.take (k + 1)).Perm (y.val.take (k + 1)) := by
    rw [List.take_add, List.take_add, first, tail]
    exact perm.append_right _
  have done := D.stop_of_perm (Nat.le_of_eq stop) last
  have back : D.stop y ≤ k → D.stop x ≤ k := fun h =>
    D.stop_of_perm h (by rw [first]; exact perm.symm)
  exact ⟨y, by omega, last.symm, first⟩

/-- For any symmetric rule, fixing the multiset through the serial stop
leaves an interval of possible round counts. The unread suffix can stay put. -/
theorem rounds_at_histogram
    (perm : (x.val.take (D.stop x)).Perm (y.val.take (D.stop y)))
    (S : Schedule) (stable : S.Stable m) (e r : Nat)
    (early : D.rounds S x e ≤ r) (late : r ≤ D.rounds S y e) :
    ∃ z : Word α m, D.stop z = D.stop x ∧ (z.val.take (D.stop x)).Perm (x.val.take (D.stop x)) ∧
      z.val.drop (D.stop x) = x.val.drop (D.stop x) ∧ D.rounds S z e = r := by
  have same : D.stop x = D.stop y := by
    simpa only [List.length_take, x.property, y.property, Nat.min_eq_left (D.stop_le x),
      Nat.min_eq_left (D.stop_le y)] using perm.length_eq
  by_cases zero : D.stop x = 0
  · have eq := (D.replay_prefix (x := x) (y := y) (by simp [zero])).2.2 S e
    exact ⟨x, rfl, .refl _, rfl, by omega⟩
  obtain ⟨k, stop⟩ := Nat.exists_eq_succ_of_ne_zero zero
  let record (a : Word α m) := D.stop a = k + 1 ∧ (a.val.take (k + 1)).Perm (x.val.take (k + 1))
  -- In the absence of r, no swap can cross from below r to above it.
  apply Classical.byContradiction
  intro none
  have skip {a : Word α m} (ha : record a) : D.rounds S a e ≠ r := by
    let tail : Word α (m - D.stop a) := ⟨x.val.drop (D.stop a), by simp [x.property]⟩
    obtain ⟨hit, _, cost⟩ := D.replay_prefix (a.fill_prefix tail)
    have eq := ha.1.trans stop.symm
    intro time
    refine none ⟨a.fill (D.stop a) tail, hit.symm.trans eq, ?_, ?_,
      (cost _ _).1.symm.trans time⟩
    · rw [← eq, ← a.fill_prefix, ha.1]
      exact ha.2
    · rw [← eq]
      exact List.drop_left' (List.length_take_of_le (by rw [a.property]; exact D.stop_le a))
  have close {a b : Word α m} (ha : record a) (hb : record b)
      (i : Nat) (near : ∀ t ≤ k, t ≠ i → ((a.val.take k).take t).Perm ((b.val.take k).take t)) :
      D.rounds S a e < r ↔ D.rounds S b e < r := by
    have h (t : Nat) (ht : t ≤ k) (ne : t ≠ i) : (a.val.take t).Perm (b.val.take t) := by
      simpa only [List.take_take, Nat.min_eq_left ht] using near t ht ne
    have := D.rounds_one_change (ha.1.trans hb.1.symm) S stable e i
      (fun t ht => h t (by rw [ha.1] at ht; omega))
    have := D.rounds_one_change (hb.1.trans ha.1.symm) S stable e i
      (fun t ht ne => (h t (by rw [hb.1] at ht; omega) ne).symm)
    have := skip ha
    have := skip hb
    omega
  -- Walk both prefixes up to the exchange of the two possible final answers.
  let linked (a : Word α m) (u : List α) := ∃ b : Word α m,
    record b ∧ b.val.take k = u ∧ (D.rounds S a e < r ↔ D.rounds S b e < r)
  have walk {a : Word α m} (ha : record a) {l : List α}
      (h : (a.val.take k).Perm l) : linked a l := by
    refine move h (linked a) ?_ ⟨a, ha, rfl, Iff.rfl⟩
    rintro xs v w ys ⟨b, hb, first, iff⟩
    obtain ⟨d, hit, same, second⟩ := D.reorder hb.1
      ((List.Perm.of_eq first).trans ((List.Perm.swap w v ys).append_left xs))
    have hd : record d := ⟨hit, same.trans hb.2⟩
    refine ⟨d, hd, second, iff.trans (close hb hd (xs.length + 1) ?_)⟩
    rw [first, second]
    exact fun t _ => swap_take xs v w ys t
  have fit := D.stop_le x
  rw [← same, stop] at perm
  have hx : record x := ⟨stop, .refl _⟩
  have hy : record y := ⟨same.symm.trans stop, perm.symm⟩
  rw [List.take_succ_eq_append_getElem (by rw [x.property]; omega),
    List.take_succ_eq_append_getElem (by rw [y.property]; omega)] at perm
  obtain ⟨u, v, p, q, common⟩ := align perm
  obtain ⟨a, ha, first, left⟩ := walk hx p
  obtain ⟨b, hb, second, right⟩ := walk hy q
  have middle : D.rounds S a e < r ↔ D.rounds S b e < r := by
    apply close ha hb k
    rw [first, second]
    exact fun t ht ne => .of_eq (common t (by rw [List.length_take, x.property]; omega))
  have := skip hx
  omega

end Decision
end SameVerdict
