module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fintype.Fin
public import SameVerdict.Counting.Orbit
public import SameVerdict.Placement
public import SameVerdict.Price

import Mathlib.Algebra.BigOperators.Fin

/-!
# Coupling adaptive choices of fresh IDs

Read `x` in query order and `O.place x` in public order. The permutation
`O.ids x` sends query positions to public IDs. Its next ID can depend only
on earlier answers. List unused IDs after the buyer stops.

Placing and replaying are inverse operations, so each histogram has the
same uniform law in both orders. The two stopping times need not coincide.
-/

@[expose] public section

namespace SameVerdict

open Finset Word

variable {m : ℕ}

/-- First k IDs in public order. -/
def initial (m k : ℕ) : Finset (Fin m) := {i | i.val < k}

@[simp] theorem mem_initial {i : Fin m} {k : ℕ} : i ∈ initial m k ↔ i.val < k := by
  simp [initial]

theorem initial_mono (m : ℕ) : Monotone (initial m) :=
  fun _ _ le _ hi => mem_initial.mpr ((mem_initial.mp hi).trans_le le)

theorem card_initial {k : ℕ} (fit : k ≤ m) : #(initial m k) = k :=
  Fin.card_filter_val_lt.trans (min_eq_right fit)

/-- The cost of the first t positions of a given price list. -/
def bill (price : Fin m → ℕ) (t : ℕ) : ℕ := ∑ i ∈ initial m t, price i

theorem bill_eq (p : Fin m → ℕ) (t : ℕ) : bill p t = ((List.ofFn p).take t).sum :=
  (List.sum_take_ofFn p t).symm

theorem bill_mono (p : Fin m → ℕ) : Monotone (bill p) :=
  (sum_mono_set p).comp (initial_mono m)

theorem Schedule.price_eq_bill (p : Fin m → ℕ) (k : ℕ) (hk : 0 < k) :
    (Schedule.ofPrices (List.ofFn p) k hk).price = bill p :=
  funext fun t => (bill_eq p t).symm

theorem bill_one {t : ℕ} (le : t ≤ m) : bill (fun _ : Fin m => 1) t = t := by
  simp [bill, card_initial le]

theorem cheapest {price : Fin m → ℕ} (sorted : Monotone price) (π : Equiv.Perm (Fin m)) (t : ℕ) :
    bill price t ≤ bill (price ∘ π) t := by
  have indicator : Antitone (fun i : Fin m => if i.val < t then 1 else 0 : Fin m → ℕ) := by
    intro i j le
    dsimp only
    split <;> split <;> omega
  simpa only [bill, initial, sum_filter, ite_mul, one_mul, zero_mul, Function.comp_apply] using
    (indicator.antivary sorted).sum_mul_le_sum_mul_comp_perm (σ := π)

/-- Fresh-ID order as a function of answers, including unused positions. -/
structure Order (α : Type) (m : ℕ) where
  /-- Map query positions to public IDs. Unused IDs complete the permutation. -/
  ids : Word α m → Equiv.Perm (Fin m)
  causal : ∀ (i : Fin m) (x y : Word α m), x.val.take i = y.val.take i → ids x i = ids y i

/-- Read a fixed assignment in the specified order of IDs. -/
def Word.permute {α : Type} (x : Word α m) (π : Equiv.Perm (Fin m)) : Word α m :=
  ofFn (read x ∘ π)

theorem Word.permute_perm {α : Type} (x : Word α m) (π : Equiv.Perm (Fin m)) :
    (x.permute π).val.Perm x.val := by
  simpa only [permute, ofFn, list_read] using π.ofFn_comp_perm (read x)

/-- The answers of a certificate can be read at any distinct IDs. -/
theorem Decision.certifies {α V : Type} (D : Decision α V m) {x : Word α m} {t : ℕ}
    (done : D.stop x ≤ t) (π : Equiv.Perm (Fin m)) (z : Word α m)
    (same : ∀ i : Fin m, i.val < t → read z (π i) = read x i) : D.verdict x = D.verdict z := by
  refine (D.stop_le_iff.mp done (z.permute π) ?_).trans (D.invariant (z.permute_perm π))
  apply Word.agree.mpr
  intro i hi
  simp only [Word.permute, read_ofFn, Function.comp_apply, same i hi]

/-- A public prefix that contains the image of a certificate decides. -/
theorem Decision.stop_of_image {α V : Type} (D : Decision α V m)
    {x y : Word α m} {t k : ℕ} (done : D.stop x ≤ t) (π : Equiv.Perm (Fin m))
    (placed : ∀ i, read y (π i) = read x i) (inside : ∀ i : Fin m, i.val < t → (π i).val < k) :
    D.stop y ≤ k := by
  apply D.stop_le_iff.mpr
  intro z eq
  refine (D.certifies done π y (fun i _ => placed i)).symm.trans (D.certifies done π z ?_)
  intro i hi
  rw [← Word.agree.mp eq _ (inside i hi), placed]

namespace Order

variable {α V : Type} (O : Order α m)

/-- All IDs in the first k requests, independent of their order. -/
def purchases (x : Word α m) (k : ℕ) : Finset (Fin m) :=
  (initial m k).map (O.ids x).toEmbedding

section

variable {x : Word α m} {k l : ℕ}

@[simp] theorem mem_purchases {i : Fin m} :
    O.ids x i ∈ O.purchases x k ↔ i.val < k := by
  simp [purchases]

theorem purchases_mono (x : Word α m) : Monotone (O.purchases x) :=
  fun _ _ le => map_subset_map.mpr (initial_mono m le)

theorem card_purchases (fit : k ≤ m) : #(O.purchases x k) = k := by
  rw [purchases, card_map, card_initial fit]

theorem purchases_subset :
    O.purchases x k ⊆ initial m l ↔ ∀ i : Fin m, i.val < k → (O.ids x i).val < l := by
  constructor
  · exact fun sub i hi => mem_initial.mp (sub (O.mem_purchases.mpr hi))
  · intro inside j hj
    obtain ⟨i, rfl⟩ := (O.ids x).surjective j
    exact mem_initial.mpr (inside i (O.mem_purchases.mp hj))

theorem bill_purchases (p : Fin m → ℕ) (x : Word α m) (k : ℕ) :
    ∑ i ∈ O.purchases x k, p i = bill (p ∘ O.ids x) k := by
  simp only [purchases, sum_map, Equiv.toEmbedding_apply, bill, Function.comp_apply]

end

/-- Put each answer back at the queried ID. -/
def place (x : Word α m) : Word α m := x.permute (O.ids x).symm

theorem perm (x : Word α m) : (O.place x).val.Perm x.val :=
  x.permute_perm (O.ids x).symm

theorem placed (x : Word α m) (i : Fin m) : read (O.place x) (O.ids x i) = read x i := by
  simp [place, Word.permute, read_ofFn]

theorem injective : Function.Injective O.place := by
  intro x y eq
  have same : ∀ n, n ≤ m → x.val.take n = y.val.take n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have prev := ih (by omega)
      apply Word.agree.mpr
      intro i hi
      have pre := prefix_eq (show i.val ≤ n by omega) prev
      rw [← O.placed x i, ← O.placed y i, eq, O.causal i x y pre]
  exact Word.eq_of_take (same m le_rfl)

/-- A causal buyer gives a bijection between response streams and public
assignments. This holds on the full word space for any alphabet. -/
theorem bijective : Function.Bijective O.place := by
  refine ⟨O.injective, fun z => ?_⟩
  obtain ⟨x, _, play⟩ := Word.follow (fun y i => O.ids y i) O.causal z z
    (t := 0) (fun _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨x, Word.eq_of_take (Word.agree.mpr ?_)⟩
  intro j _
  obtain ⟨i, rfl⟩ := (O.ids x).surjective j
  rw [O.placed, play]

/-- Placing answers preserves sums over any finite set closed under
permutations, in particular all placements of a fixed histogram. -/
theorem uniform {s : Finset (Word α m)}
    (closed : PermutationClosed s)
    {M : Type} [AddCommMonoid M] (f : Word α m → M) :
    ∑ x ∈ s, f (O.place x) = ∑ x ∈ s, f x := by
  exact closed.transport O.place O.injective O.perm f

variable (D : Decision α V m) {S : Schedule} {p : Fin m → ℕ}
  {e t : ℕ} {q : ℕ → Word α m → ℕ}

/-- All public assignments consistent with the purchases give the same verdict. -/
def Forced (x : Word α m) (t : ℕ) : Prop :=
  ∀ z : Word α m, (∀ i : Fin m, i.val < t → read z (O.ids x i) = read x i) →
    D.verdict (O.place x) = D.verdict z

/-- Exactness can be tested in either coordinate system. A completion in
public order pulls back along the fixed IDs on this response stream. -/
theorem forced_iff {x : Word α m} : O.Forced D x t ↔ D.stop x ≤ t := by
  constructor
  · intro known
    apply D.stop_le_iff.mpr
    intro y eq
    have consistent (i : Fin m) (lt : i.val < t) : read (O.place y) (O.ids x i) = read x i := by
      rw [O.causal i x y (prefix_eq lt.le eq), O.placed, Word.agree.mp eq i lt]
    exact (D.invariant (O.perm x)).symm.trans
      ((known (O.place y) consistent).trans (D.invariant (O.perm y)))
  · exact fun done z same => (D.invariant (O.perm x)).trans (D.certifies done _ z same)

/-- Complete public certificates are sufficient in query order too. -/
theorem forced_of_subset {x : Word α m} {k : ℕ}
    (sub : initial m (D.stop (O.place x)) ⊆ O.purchases x k) : O.Forced D x k := by
  intro z same
  apply D.stop_le_iff.mp le_rfl z
  apply Word.agree.mpr
  intro j hj
  obtain ⟨i, rfl⟩ := (O.ids x).surjective j
  rw [O.placed, same i (O.mem_purchases.mp (sub (mem_initial.mpr hj)))]

/-- A serial-price lower bound, without any budget assumption. -/
theorem cost_lower (sorted : Monotone p) (x : Word α m) (known : O.Forced D x t) :
    bill p (D.stop x) ≤ bill (p ∘ O.ids x) t :=
  Nat.le_trans (bill_mono p ((O.forced_iff D).mp known)) (cheapest sorted _ _)

/-- With nondecreasing prices, if the buyer finishes on `O.place x` by
round `r`, public greedy finishes on `x` by that round. The comparison
matches response streams, so the public assignments can differ. -/
theorem deadline (sorted : Monotone p) (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (x : Word α m) (r : ℕ) (known : O.Forced D x (q r x)) :
    D.stop x ≤ (D.audit S e).greedy r x := by
  refine D.deadline_of_transfer S O.place ?_ policy ?_ x r ((O.forced_iff D).mp known)
  · intro y t k le fit
    exact Word.transfer (fun y i => O.ids y i) O.place (fun y => (O.ids y).injective)
      (fun y => (O.ids y).surjective) O.causal O.placed y le fit
  · intro n y
    rw [price _ (policy.bound n y)]
    exact (cheapest sorted (O.ids y) _).trans (paid n y)

/-- The same comparison on the *same* uniform distribution of placements. -/
theorem success_count {s : Finset (Word α m)} (closed : PermutationClosed s)
    (sorted : Monotone p) (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (r : ℕ) (success : Word α m → Bool)
    (exact : ∀ x, success (O.place x) = true → O.Forced D x (q r x)) :
    #{z ∈ s | success z = true} ≤ #{x ∈ s | D.stop x ≤ (D.audit S e).greedy r x} := by
  rw [card_filter, card_filter, ← O.uniform closed (fun z => if success z then 1 else 0)]
  apply sum_le_sum
  intro x _
  by_cases yes : success (O.place x) = true
  · simp [yes, O.deadline D sorted price policy paid x r (exact x yes)]
  · simp [yes]

/-- At nondecreasing prices, every buyer guaranteeing `r` rounds on all
assignments needs at least the optimal prefix allowance. -/
theorem hard_price {d r : ℕ} (least : D.Minimum d) (sorted : Monotone p)
    (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (exact : ∀ x, O.Forced D x (q r x)) :
    S.extraFor m d r ≤ e := by
  obtain ⟨x, hard⟩ := D.hard_word least
  rw [Schedule.extraFor_le_iff, ← hard]
  exact O.deadline D sorted price policy paid x r (exact x)

/-- On a permutation-closed support, sorted prices bound each bill below
in query order and the zero allowance bounds it above in public order.
The two bounds have equal sums, so equality holds on every word. -/
theorem zero_bill {s : Finset (Word α m)} (closed : PermutationClosed s)
    (sorted : Monotone p) (t : Word α m → ℕ)
    (exact : ∀ x ∈ s, O.Forced D x (t x))
    (paid : ∀ x ∈ s, bill (p ∘ O.ids x) (t x) ≤ bill p (D.stop (O.place x))) :
    ∀ x ∈ s, bill p (D.stop x) = bill (p ∘ O.ids x) (t x) ∧
      bill (p ∘ O.ids x) (t x) = bill p (D.stop (O.place x)) := by
  have lower (x) (hx : x ∈ s) := O.cost_lower D sorted x (exact x hx)
  have same := O.uniform closed (fun x => bill p (D.stop x))
  have eq := (sum_eq_sum_iff_of_le fun x hx => (lower x hx).trans (paid x hx)).mp same.symm
  intro x hx
  have back := (eq x hx).ge
  exact ⟨le_antisymm (lower x hx) ((paid x hx).trans back),
    le_antisymm (paid x hx) (back.trans (lower x hx))⟩

end Order
end SameVerdict
