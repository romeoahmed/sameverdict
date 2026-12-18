module

public import SameVerdict.Rigidity

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The exact price of a prescribed first block

Let `B` be a required set of IDs. If an exact buyer can afford to buy `B`
on every input, it can buy `B` first and then request missing IDs in public
order. The comparison assumes a cost monotone under inclusion and a cap
nondecreasing in the public stopping position. It concerns the budget alone.
-/

@[expose] public section

namespace SameVerdict

open Finset

variable {α V β : Type} {m : ℕ} (B : Finset (Fin m))

namespace Order

private def priority (i : Fin m) : ℕ := if i ∈ B then 0 else i.val + 1

private def firstBlock : Order α m where
  ids _ := Tuple.sort (priority B)
  causal _ _ _ _ := rfl

/-- The IDs in B and the first s public IDs form an initial segment
when B has priority. -/
private theorem firstBlock_set (x : Word α m) (s : ℕ) :
    (firstBlock B).purchases x #(B ∪ initial m s) = B ∪ initial m s := by
  let π := (firstBlock B).ids x
  have key (i : Fin m) : priority B i ≤ s ↔ i ∈ B ∪ initial m s := by
    by_cases h : i ∈ B <;> simp [priority, h]
  have size : #{i | priority B (π i) ≤ s} = #(B ∪ initial m s) :=
    card_equiv π fun i => by simp [key]
  ext j
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [mem_purchases, ← size, ← key]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort (priority B))

/-- For each attainable stop `s`, the cap at `s` must cover `B` together
with the first `s` public IDs. The buyer may acquire `B` at any time.
The forcing witness can depend on `s`. -/
theorem required_union [Preorder β] (O : Order α m) (D : Decision α V m)
    {cost : Finset (Fin m) → β} {cap : ℕ → β} (mono : Monotone cost) (allow : Monotone cap)
    {t : Word α m → ℕ} (exact : ∀ x, O.Forced D x (t x))
    (must : ∀ x, B ⊆ O.purchases x (t x))
    (paid : ∀ x, cost (O.purchases x (t x)) ≤ cap (D.stop (O.place x))) (x : Word α m) :
    cost (B ∪ initial m (D.stop x)) ≤ cap (D.stop x) := by
  by_cases zero : D.stop x = 0
  · have done : D.stop (O.place x) ≤ 0 := D.stop_of_perm zero.le (by simp)
    simpa [zero, initial] using (mono (must x)).trans ((paid x).trans (allow done))
  obtain ⟨y, _, serial, all⟩ := O.force_prefix D x (Nat.pos_of_ne_zero zero)
    (D.earliest_le rfl) (D.stop_le x) (by simp [purchases, initial])
  have done := (O.forced_iff D).mp (exact y)
  exact (mono (union_subset (must y) (all.trans (O.purchases_mono y done)))).trans
    ((paid y).trans (allow serial))

end Order

namespace Decision

open SameVerdict.Order

variable (D : Decision α V m)

/-- Buy `B` first, then ask for one ID at a time. In query order the
first decisive response arrives after `max #B (D.stop x)` purchases.
Such a strategy exists exactly when the cap covers the union of `B`
with each possible public stopping prefix. -/
theorem first_block_iff [Preorder β] {cost : Finset (Fin m) → β} {cap : ℕ → β}
    (mono : Monotone cost) (allow : Monotone cap) :
    (∃ O : Order α m, ∀ x, O.purchases x #B = B ∧
      cost (O.purchases x (max #B (D.stop x))) ≤ cap (D.stop (O.place x))) ↔
    ∀ z, cost (B ∪ initial m (D.stop z)) ≤ cap (D.stop z) := by
  constructor
  · rintro ⟨O, h⟩
    apply O.required_union B D mono allow (t := fun x => max #B (D.stop x))
    · exact fun _ => (O.forced_iff D).mpr (le_max_right _ _)
    · exact fun x => (h x).1.symm.subset.trans (O.purchases_mono x (le_max_left _ _))
    · exact fun x => (h x).2
  · intro budget
    let O : Order α m := firstBlock B
    refine ⟨O, fun x => ⟨?_, ?_⟩⟩
    · simpa [initial] using firstBlock_set B x 0
    let s := D.stop (O.place x)
    have full := firstBlock_set B x s
    have done : O.Forced D x #(B ∪ initial m s) :=
      O.forced_of_subset D (by rw [full]; exact subset_union_right)
    have bound := max_le (card_le_card (subset_union_left (s₂ := initial m s)))
      ((O.forced_iff D).mp done)
    apply (mono (O.purchases_mono x bound)).trans
    rw [full]
    exact budget _

/-- For additive prices in any order, only the IDs in `B` beyond the first
`d` cost extra. The excess decreases as the public stopping prefix grows,
so the shortest possible prefix gives the binding constraint. -/
theorem first_bill_iff {d : ℕ} (least : D.Minimum d) (p : Fin m → ℕ) (e : ℕ) :
    (∃ O : Order α m, ∀ x, O.purchases x #B = B ∧
      bill (p ∘ O.ids x) (max #B (D.stop x)) ≤ bill p (D.stop (O.place x)) + e) ↔
    ∑ i ∈ B \ initial m d, p i ≤ e := by
  have split (s : ℕ) :
      ∑ i ∈ B ∪ initial m s, p i = ∑ i ∈ B \ initial m s, p i + bill p s := by
    rw [← sum_sdiff (subset_union_right (s₁ := B) (s₂ := initial m s)), union_sdiff_right]
    rfl
  have mono : Monotone (fun s => bill p s + e) :=
    fun _ _ le => Nat.add_le_add_right (bill_mono p le) e
  have criterion := D.first_block_iff B (sum_mono_set p) mono
  simp only [split, add_comm _ (bill p _), add_le_add_iff_left] at criterion
  simp only [bill_purchases] at criterion
  apply criterion.trans
  constructor
  · intro h
    obtain ⟨x, hit⟩ := least.2
    exact hit ▸ h x
  · exact fun h x => (sum_le_sum_of_subset
      (sdiff_subset_sdiff_right B (initial_mono m (least.1 x)))).trans h

/-- The familiar first endpoint is sharp even if all later requests
may choose arbitrary fresh IDs. Prices may be in any order. -/
theorem first_endpoint_iff {d : ℕ} (least : D.Minimum d) (S : Schedule) {p : Fin m → ℕ}
    (price : ∀ i ≤ m, S.price i = bill p i) (e j : ℕ) :
    j ≤ S.endpoint m e 0 0 d ↔ j ≤ m ∧ j ≤ S.width 0 ∧
      ∃ O : Order α m, ∀ x, O.purchases x j = initial m j ∧
        bill (p ∘ O.ids x) (max j (D.stop x)) ≤ bill p (D.stop (O.place x)) + e := by
  have excess : ∑ i ∈ initial m j \ initial m d, p i = bill p j - bill p d := by
    rcases le_total d j with le | le
    · exact Nat.eq_sub_of_add_eq (sum_sdiff (initial_mono m le))
    · rw [sdiff_eq_empty_iff_subset.mpr (initial_mono m le), sum_empty,
        Nat.sub_eq_zero_of_le (bill_mono p le)]
  rw [Schedule.le_endpoint_iff, zero_add]
  refine and_congr_right fun fit => and_congr_right fun _ => ?_
  obtain ⟨x, hit⟩ := least.2
  have criterion := D.first_bill_iff (initial m j) least p e
  rw [card_initial fit, excess, Nat.sub_le_iff_le_add', ← price j fit,
    ← price d (hit ▸ D.stop_le x)] at criterion
  exact criterion.symm

end Decision
end SameVerdict
