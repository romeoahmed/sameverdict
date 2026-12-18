module

public import SameVerdict.Order

/-!
# When an exact buyer must buy the same IDs

Any departure from the serial set on one assignment forces the buyer to
buy a strict superset on some assignment. This is a statement about sets.
It applies to every strictly increasing cost of a set of IDs.
-/

@[expose] public section

namespace SameVerdict.Order

open Finset Word

variable {α V : Type} {m : ℕ}

variable (O : Order α m) (D : Decision α V m)

variable {x : Word α m} {k : ℕ}

/-! ## Number the queries inside a public prefix by arrival time -/

private def prior (j : Fin m) (π : Equiv.Perm (Fin m)) (i : Fin m) :=
  {a ∈ Iio i | π a ≤ j}

private theorem rank_lt {j i : Fin m} {π : Equiv.Perm (Fin m)} {s : Finset (Fin m)}
    (inside : π i ≤ j) (before : Iio i ⊆ s) (more : i ∈ s) :
    #(prior j π i) < #{a ∈ s | π a ≤ j} := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset_filter _ before)).mpr
    ⟨i, mem_filter.mpr ⟨more, inside⟩, by simp⟩

private theorem rank_le {j i : Fin m} {π : Equiv.Perm (Fin m)}
    (inside : π i ≤ j) : #(prior j π i) ≤ j.val := by
  have less := rank_lt inside (subset_univ _) (mem_univ i)
  have size : #{a | π a ≤ j} ≤ #(Iic j) :=
    card_le_card_of_injOn π (fun _ h => mem_Iic.mpr (mem_filter.mp h).2) π.injective.injOn
  rw [Fin.card_Iic] at size
  exact Nat.le_of_lt_succ (less.trans_le size)

/-- The first query inside [0,j] receives slot 0, the next slot 1,
and so on. Outside queries keep their own IDs. -/
private def slot (j : Fin m) (π : Equiv.Perm (Fin m)) (i : Fin m) : Fin m :=
  if h : π i ≤ j then ⟨#(prior j π i), (rank_le h).trans_lt j.isLt⟩ else π i

private theorem slot_le {j i : Fin m} {π : Equiv.Perm (Fin m)} :
    slot j π i ≤ j ↔ π i ≤ j := by
  unfold slot
  split
  · rename_i h
    exact iff_of_true (rank_le h) h
  · rfl

private theorem slot_lt {j i k : Fin m} {π : Equiv.Perm (Fin m)}
    (hi : π i ≤ j) (hk : π k ≤ j) (lt : i < k) : slot j π i < slot j π k := by
  rw [slot, slot, dite_eq_left hi, dite_eq_left hk]
  exact rank_lt hi (Iio_subset_Iio lt.le) (mem_Iio.mpr lt)

private theorem slot_injective (j : Fin m) (π : Equiv.Perm (Fin m)) :
    Function.Injective (slot j π) := by
  intro i k eq
  have same : π i ≤ j ↔ π k ≤ j := by rw [← slot_le, ← slot_le, eq]
  by_cases hi : π i ≤ j
  · have hk := same.mp hi
    exact le_antisymm (le_of_not_gt fun lt => (slot_lt hk hi lt).ne eq.symm)
      (le_of_not_gt fun lt => (slot_lt hi hk lt).ne eq)
  · rw [slot, slot, dite_eq_right hi, dite_eq_right (mt same.mpr hi)] at eq
    exact π.injective eq

/-- Relabelling is causal because each rank only counts earlier queries. -/
private noncomputable def ranked (j : Fin m) : Order α m where
  ids x := Equiv.ofBijective (slot j (O.ids x))
    (Finite.injective_iff_bijective.mp (slot_injective _ _))
  causal i x y eq := by
    have same : prior j (O.ids x) i = prior j (O.ids y) i := by
      apply filter_congr
      intro a ha
      rw [O.causal a x y (prefix_eq (mem_Iio.mp ha).le eq)]
    change slot j (O.ids x) i = slot j (O.ids y) i
    apply Fin.ext
    simp only [slot, O.causal i x y eq, same]

private theorem ranked_start {x : Word α m} {j i : Fin m}
    (early : ∀ a ≤ i, O.ids x a ≤ j) : (O.ranked j).ids x i = i := by
  have full : prior j (O.ids x) i = Iio i :=
    filter_eq_self.mpr fun a ha => early a (mem_Iio.mp ha).le
  change slot j (O.ids x) i = i
  rw [slot, dite_eq_left (early i le_rfl)]
  exact Fin.ext ((congrArg Finset.card full).trans (Fin.card_Iio i))

/-- At an open history, suppose the IDs bought so far are among the first
`s` public IDs, where `s` is attainable in query order. Some continuation
forces the buyer to purchase all those IDs while serial stops by `s`.
The last query inside that prefix receives the distinguishing letter. -/
theorem force_prefix (x : Word α m) {t s : ℕ} (pending : t < D.stop x)
    (lo : D.earliest x t ≤ s) (hi : s ≤ m) (past : O.purchases x t ⊆ initial m s) :
    ∃ y : Word α m, x.val.take t = y.val.take t ∧ D.stop (O.place y) ≤ s ∧
      initial m s ⊆ O.purchases y (D.stop y) := by
  obtain ⟨z, letter, _, history, _, diff, restore⟩ := D.pivotal_path pending
  have openX := D.open_earliest pending
  let j : Fin m := ⟨s - 1, by omega⟩
  have last : j.val + 1 = s := by dsimp [j]; omega
  let w := z.write j letter
  have pre : x.val.take t = w.val.take t :=
    history.trans (z.take_write j letter (by omega)).symm
  obtain ⟨hit, val⟩ := restore j (by omega)
  have distinct : D.verdict w ≠ D.verdict z := fun h => diff (h.symm.trans val)
  have small (a : Fin m) : a.val < s ↔ a ≤ j := by
    rw [← last, Nat.lt_succ_iff]
    rfl
  let B := O.ranked j
  -- Feed the certificate to requests inside the prefix in arrival order.
  obtain ⟨y, obs, play⟩ := Word.follow (fun y i => B.ids y i) B.causal x w (t := t) (by
    intro i hi
    have h : B.ids x i = i :=
      O.ranked_start fun a ha => (small _).mp
        (O.purchases_subset.mp past a (Nat.lt_of_le_of_lt ha hi))
    rw [h, Word.agree.mp pre i hi])
  have inside (i : Fin m) : (B.ids y i).val < s ↔
      (O.ids y i).val < s := by
    rw [small, small]
    exact slot_le
  refine ⟨y, obs, ?_, ?_⟩
  · refine D.stop_of_image (hit.trans last).le ((B.ids y).symm.trans (O.ids y)) ?_ ?_
    · intro i
      obtain ⟨a, rfl⟩ := (B.ids y).surjective i
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, O.placed] using (play a).symm
    · intro i hi
      obtain ⟨a, rfl⟩ := (B.ids y).surjective i
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (inside a).mp hi
  -- Missing even one prefix ID would leave its last slot unread.
  · intro a ha
    obtain ⟨i, rfl⟩ := (O.ids y).surjective a
    have hi := mem_initial.mp ha
    apply O.mem_purchases.mpr
    by_contra! missed
    apply distinct
    refine (D.certifies (le_refl (D.stop y)) (B.ids y) w (fun a _ => play a)).symm.trans
      (D.certifies (le_refl (D.stop y)) (B.ids y) z ?_)
    intro a ha
    have earlier := ha.trans_le missed
    have other : j.val ≠ (B.ids y a).val := by
      intro eq
      have lt : B.ids y a < B.ids y i := slot_lt
        ((small _).mp ((inside a).mp (by omega)))
        ((small _).mp hi) earlier
      have le := (inside i).mpr hi
      omega
    rw [← play]
    simp only [w, Word.read, Word.write, List.getElem_set_ne other]

/-! ## An exact characterization by inclusion -/

/-- Before the query stream decides, each next ID belongs to the public
prefix ending at the earliest stop still possible in query order. -/
def Within (x : Word α m) : Prop :=
  ∀ i : Fin m, i.val < D.stop x → (O.ids x i).val < D.earliest x i.val

/-- The local rule suffices on a single response stream. -/
theorem same_ids (rule : O.Within D x) :
    D.stop x = D.stop (O.place x) ∧
      O.purchases x (D.stop x) = initial m (D.stop (O.place x)) := by
  have back := D.stop_of_image (le_refl (D.stop x)) (O.ids x) (O.placed x)
    (fun i hi => (rule i hi).trans_le (D.earliest_le rfl))
  obtain ⟨le, inside⟩ := D.within_stop (O.ids x) (O.ids x).symm (O.ids x).symm_apply_apply
    (O.ids x).apply_symm_apply (O.placed x) rule
  refine ⟨le_antisymm le back, eq_of_subset_of_card_le (O.purchases_subset.mpr inside) ?_⟩
  rwa [card_initial (D.stop_le _), card_purchases _ (D.stop_le _)]

variable {t : Word α m → ℕ}

/-- The first violation of the local rule forces a strict superset of
the serial purchases on some completion, even with an infinite alphabet. -/
private theorem within_of_no_waste
    (exact : ∀ y, O.Forced D y (t y))
    (avoid : ∀ y, ¬ initial m (D.stop (O.place y)) ⊂ O.purchases y (t y)) :
    O.Within D x := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro pending
    have past (a : Fin m) (lt : a.val < i.val) : (O.ids x a).val < D.earliest x i.val :=
      (ih a lt (lt.trans pending)).trans_le (D.staircase x lt.le).1
    have fit := (D.earliest_le (x := x) (t := i.val) rfl).trans (D.stop_le x)
    obtain ⟨y, obs, serial, all⟩ := O.force_prefix D x pending le_rfl fit
      (O.purchases_subset.mpr past)
    have done := (O.forced_iff D).mp (exact y)
    have sub := (initial_mono m serial).trans (all.trans (O.purchases_mono y done))
    have openY := (D.open_earliest pending).trans_le (D.earliest_le obs)
    rw [O.causal i x y obs]
    by_contra outside
    exact avoid y ((ssubset_iff_of_subset sub).mpr
      ⟨O.ids y i, O.mem_purchases.mpr (openY.trans_le done),
        fun h => outside ((mem_initial.mp h).trans_le serial)⟩)

/-- Avoiding a strict superset on every input forces the exact ID set
on each input. No probability law or price order enters the proof. -/
theorem zero_ids (exact : ∀ y, O.Forced D y (t y))
    (avoid : ∀ y, ¬ initial m (D.stop (O.place y)) ⊂ O.purchases y (t y)) (x : Word α m) :
    O.Within D x ∧ O.purchases x (t x) = initial m (D.stop (O.place x)) := by
  have rule := O.within_of_no_waste D exact avoid (x := x)
  have sub := O.purchases_mono x ((O.forced_iff D).mp (exact x))
  rw [(O.same_ids D rule).2] at sub
  refine ⟨rule, ?_⟩
  by_contra ne
  exact avoid x (Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm ne⟩)

/-- A buyer whose purchases ever differ from the serial set must sometimes
buy a strict superset. The witness may be a different assignment. -/
theorem rigidity (exact : ∀ y, O.Forced D y (t y)) :
    (∀ y, O.purchases y (t y) = initial m (D.stop (O.place y))) ∨
      ∃ y, initial m (D.stop (O.place y)) ⊂ O.purchases y (t y) :=
  or_iff_not_imp_right.mpr fun h y => (O.zero_ids D exact (not_exists.mp h) y).2

/-- For a cost that strictly increases under inclusion, exactness and a
zero allowance on every assignment are equivalent to the local ID rule
`Within` and stopping at the first decisive answer in query order. -/
theorem zero_iff {β : Type} [Preorder β] {cost : Finset (Fin m) → β}
    (strict : StrictMono cost) (bound : ∀ x, t x ≤ m) :
    (∀ x, O.Forced D x (t x) ∧ cost (O.purchases x (t x)) ≤ cost (initial m (D.stop (O.place x)))) ↔
      ∀ x, t x = D.stop x ∧ O.Within D x := by
  constructor
  · intro h x
    obtain ⟨rule, same⟩ := O.zero_ids D (fun y => (h y).1)
      (fun y sub => (strict sub).not_ge (h y).2) x
    rw [← (O.same_ids D rule).2] at same
    refine ⟨?_, rule⟩
    simpa only [O.card_purchases (bound x), O.card_purchases (D.stop_le x)] using
      congrArg Finset.card same
  · intro h x
    obtain ⟨stop, rule⟩ := h x
    rw [stop, O.forced_iff, (O.same_ids D rule).2]
    exact ⟨le_rfl, le_rfl⟩

/-- In particular, positive prices in any order give the same local rule. -/
theorem zero_bill_iff {p : Fin m → ℕ} (pos : ∀ i, 0 < p i) (bound : ∀ x, t x ≤ m) :
    (∀ x, O.Forced D x (t x) ∧ bill (p ∘ O.ids x) (t x) ≤ bill p (D.stop (O.place x))) ↔
      ∀ x, t x = D.stop x ∧ O.Within D x := by
  have strict : StrictMono (fun s : Finset (Fin m) => ∑ i ∈ s, p i) := by
    intro s u sub
    obtain ⟨i, hi, missing⟩ := (ssubset_iff_of_subset sub.le).mp sub
    exact sum_lt_sum_of_subset sub.le hi missing (pos i) (fun _ _ _ => Nat.zero_le _)
  simpa only [bill_purchases, bill] using O.zero_iff D strict bound

/-! ## Whole orders and the same public assignment -/

/-- A block chosen before its answers are revealed must fit inside the
earliest possible serial prefix. The buyer can enumerate its IDs in any order. -/
theorem block_subset (rule : ∀ y, O.Within D y) (last : ∀ y, t y ≤ D.stop y)
    (committed : ∀ y : Word α m, x.val.take k = y.val.take k →
      O.purchases x (t x) = O.purchases y (t y)) :
    O.purchases x (t x) ⊆ initial m (D.earliest x k) := by
  obtain ⟨y, obs, hit⟩ := D.earliest_attained x k
  obtain ⟨stop, same⟩ := O.same_ids D (rule y)
  rw [committed y obs, ← hit, stop, ← same]
  exact O.purchases_mono y (last y)

/-- With zero allowance and unlimited capacity, the public greedy prefix
contains every ID the other buyer has purchased by round `r` on the same
assignment. Here `committed` fixes the next batch before its answers arrive. -/
theorem covers_ids (rule : ∀ y, O.Within D y)
    {q : ℕ → Word α m → ℕ} (start : ∀ y, q 0 y = 0) (last : ∀ n y, q n y ≤ D.stop y)
    (committed : ∀ n (x y : Word α m), x.val.take (q n x) = y.val.take (q n x) →
      O.purchases x (q (n + 1) x) = O.purchases y (q (n + 1) y))
    (x : Word α m) (r : ℕ) :
    O.purchases x (q r x) ⊆ initial m ((D.audit (Schedule.unit m) 0).greedy r (O.place x)) := by
  let A := D.audit (Schedule.unit m) 0
  let z := O.place x
  induction r with
  | zero => simp [purchases, initial, start]
  | succ n ih =>
    let g := A.greedy n z
    change O.purchases x (q n x) ⊆ initial m g at ih
    by_cases done : D.stop z ≤ g
    · apply (O.purchases_mono x (last (n + 1) x)).trans
      rw [(O.same_ids D (rule x)).2]
      exact initial_mono m (done.trans (A.greedy_advance n z))
    have pending := lt_of_not_ge done
    obtain ⟨y, eq, hit⟩ := D.earliest_attained z g
    have openY : g < D.stop y := hit ▸ D.open_earliest pending
    have size := card_le_card ih
    rw [card_purchases _ ((last _ _).trans (D.stop_le x)),
      card_initial (pending.le.trans (D.stop_le z))] at size
    have near : D.earliest x (q n x) ≤ D.stop y := by
      apply D.earliest_of_subset (O.ids x) (O.ids x).symm (O.ids x).symm_apply_apply
        (O.ids x).apply_symm_apply (size.trans openY.le)
      intro i hi
      have old := O.purchases_subset.mp ih i hi
      exact ⟨old.trans openY, (Word.agree.mp eq _ old).symm.trans (O.placed x i)⟩
    apply (O.block_subset D rule (last (n + 1)) (committed n x)).trans
    change initial m _ ⊆ initial m (A.step z n g)
    have step : A.step z n g = D.stop y := by
      rw [show A = D.audit (Schedule.unit m) 0 from rfl, D.step_eq _ pending,
        Schedule.unit_endpoint, ← hit, Nat.add_zero, Nat.min_eq_right (D.stop_le y)]
    rw [step]
    exact initial_mono m near

end SameVerdict.Order
