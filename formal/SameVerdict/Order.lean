module

public import SameVerdict.Price
public import SameVerdict.Counting.Orbit
public import SameVerdict.Placement
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coupling adaptive choices of fresh IDs

Index a buyer by the answer word in query order. Its i-th ID can depend on
earlier answers. The ID order within a batch can be fixed in advance. Extend
a stopped run by listing unused IDs to obtain a full permutation.

The induced placement map is injective and preserves counts. Thus on a
uniform histogram it preserves the entire law, including rare deadlines.
-/

@[expose] public section

namespace SameVerdict

open Finset Word

variable {m : ℕ}

/-- The cost of the first t positions of a given price list. -/
def bill (price : Fin m → ℕ) (t : ℕ) : ℕ :=
  ∑ i : Fin m, (if i.val < t then 1 else 0) * price i

theorem bill_eq (p : Fin m → ℕ) (t : ℕ) : bill p t = ((List.ofFn p).take t).sum := by
  simp only [bill, List.sum_take_ofFn, sum_filter, ite_mul, zero_mul, one_mul]

theorem bill_mono (p : Fin m → ℕ) : Monotone (bill p) := by
  intro i j le
  rw [bill_eq, bill_eq]
  exact (Schedule.ofPrices (List.ofFn p) 1 (by decide)).mono le

theorem Schedule.price_eq_bill (p : Fin m → ℕ) (k : ℕ) (hk : 0 < k) :
    (Schedule.ofPrices (List.ofFn p) k hk).price = bill p :=
  funext fun t => (bill_eq p t).symm

theorem bill_one {t : ℕ} (le : t ≤ m) : bill (fun _ : Fin m => 1) t = t := by
  simp only [bill, mul_one, ← card_filter]
  conv_rhs => rw [← card_range t]
  refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ eq => Fin.ext eq) ?_
  intro i hi
  have lt := mem_range.mp hi
  exact ⟨⟨i, lt.trans_le le⟩, mem_filter.mpr ⟨mem_univ _, lt⟩, rfl⟩

theorem cheapest {price : Fin m → ℕ} (sorted : Monotone price) (π : Equiv.Perm (Fin m)) (t : ℕ) :
    bill price t ≤ bill (price ∘ π) t := by
  have initial : Antitone (fun i : Fin m => if i.val < t then 1 else 0 : Fin m → ℕ) := by
    intro i j le
    dsimp only
    split <;> split <;> omega
  exact (initial.antivary sorted).sum_mul_le_sum_mul_comp_perm (σ := π)

/-- Fresh-ID order as a function of answers, including unused positions. -/
structure Order (α : Type) (m : ℕ) where
  ids : Word α m → Equiv.Perm (Fin m)
  causal : ∀ (i : Fin m) (x y : Word α m), x.val.take i = y.val.take i → ids x i = ids y i

namespace Order

variable {α V : Type} (O : Order α m)

/-- Put each answer back at the queried ID. -/
def place (x : Word α m) : Word α m :=
  ⟨List.ofFn (read x ∘ (O.ids x).symm), List.length_ofFn⟩

theorem perm (x : Word α m) : (O.place x).val.Perm x.val := by
  simpa only [list_read, place] using Equiv.Perm.ofFn_comp_perm (O.ids x).symm (read x)

theorem placed (x : Word α m) (i : Fin m) : read (O.place x) (O.ids x i) = read x i := by
  simp [Word.read, place]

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
  exact Subtype.ext (by simpa [List.take_of_length_le (Nat.le_of_eq x.property),
    List.take_of_length_le (Nat.le_of_eq y.property)] using same m le_rfl)

/-- No side information about labels. The fixed support is closed under
reordering, e.g. all words with one specified histogram. -/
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

/-- Certainty on public IDs implies certainty in query order. -/
theorem stop_necessary (x : Word α m) (known : O.Forced D x t) : D.stop x ≤ t := by
  apply D.stop_le_iff.mpr
  intro y eq
  have consistent (i : Fin m) (lt : i.val < t) : read (O.place y) (O.ids x i) = read x i := by
    rw [O.causal i x y (prefix_eq (Nat.le_of_lt lt) eq), O.placed, Word.agree.mp eq i lt]
  exact (D.invariant (O.perm x)).symm.trans
    ((known (O.place y) consistent).trans (D.invariant (O.perm y)))

/-- A serial-price lower bound, without any budget assumption. -/
theorem cost_lower (sorted : Monotone p) (x : Word α m) (known : O.Forced D x t) :
    bill p (D.stop x) ≤ bill (p ∘ O.ids x) t :=
  Nat.le_trans (bill_mono p (O.stop_necessary D x known)) (cheapest sorted _ _)

/-- Under a common response stream, choosing arbitrary fresh IDs cannot
improve any deadline. The buyers may face different public assignments. -/
theorem deadline (sorted : Monotone p) (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (x : Word α m) (r : ℕ) (done : D.stop x ≤ q r x) :
    D.stop x ≤ (D.audit S e).greedy r x := by
  refine D.deadline_of_transfer S O.place ?_ policy ?_ x r done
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
  · have done := O.stop_necessary D x (exact x yes)
    simp [yes, O.deadline D sorted price policy paid x r done]
  · simp [yes]

/-- No buyer guaranteeing r rounds on every placement can pay less. -/
theorem hard_price {d r : ℕ} (least : D.Minimum d) (sorted : Monotone p)
    (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (exact : ∀ x, O.Forced D x (q r x)) :
    S.extraFor m d r ≤ e := by
  rw [D.extraFor_eq S least, iSup_le_iff]
  exact fun x => (D.required_iff S x).mpr
    (O.deadline D sorted price policy paid x r (O.stop_necessary D x (exact x)))

/-- With zero slack an exact buyer must pay the public serial bill on
*each* placement. The lower and upper bounds are permutations of one another. -/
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

/-- Positive prices and zero allowance force the same IDs as public serial
purchase. Even the next ID must lie inside the earliest possible stop. -/
theorem zero_ids (s : Finset (Word α m)) (full : ∀ x, x ∈ s)
    (sorted : Monotone p) (strict : ∀ i j, i < j → j ≤ m → bill p i < bill p j)
    (t : Word α m → ℕ) (bound : ∀ x, t x ≤ m)
    (exact : ∀ x, O.Forced D x (t x))
    (paid : ∀ x, bill (p ∘ O.ids x) (t x) ≤ bill p (D.stop (O.place x))) :
    ∀ x, D.stop x = t x ∧ t x = D.stop (O.place x) ∧
      ∀ i : Fin m, i.val < t x → (O.ids x i).val < D.earliest x i.val := by
  have both := O.zero_bill D (s := s) (fun _ _ y _ => full y) sorted t
    (fun x _ => exact x) (fun x _ => paid x)
  have early (x) : D.stop (O.place x) ≤ D.stop x := by
    obtain ⟨lo, hi⟩ := both x (full x)
    exact Nat.le_of_not_lt fun h => (strict _ _ h (D.stop_le _)).ne (lo.trans hi)
  intro x
  have le : t x ≤ D.stop (O.place x) := Nat.le_of_not_lt fun h =>
    Nat.not_le.mpr (strict _ _ h (bound x)) ((cheapest sorted (O.ids x) (t x)).trans (paid x))
  have done := O.stop_necessary D x (exact x)
  have back := early x
  refine ⟨Nat.le_antisymm done (le.trans back), Nat.le_antisymm le (back.trans done), fun i lt => ?_⟩
  have pending : i.val < D.stop x := Nat.lt_of_lt_of_le lt (le.trans (early x))
  refine D.id_bound O.place O.perm early x i (O.ids x i) (Nat.le_refl _) (D.open_earliest pending) ?_
  intro y eq
  rw [O.causal i x y eq, O.placed]

/-- The local ID rule suffices at zero allowance, even with unsorted
prices. Stop on the first certificate in query order. -/
theorem bill_of_ids (p : Fin m → ℕ) (x : Word α m)
    (rule : ∀ i : Fin m, i.val < D.stop x → (O.ids x i).val < D.earliest x i.val) :
    bill (p ∘ O.ids x) (D.stop x) ≤ bill p (D.stop (O.place x)) := by
  have inside := D.within_stop (O.ids x) (O.ids x).symm (O.ids x).symm_apply_apply
    (O.ids x).apply_symm_apply (O.placed x) rule
  let f := fun i : Fin m => (if i.val < D.stop (O.place x) then 1 else 0) * p i
  have sum : bill p (D.stop (O.place x)) = ∑ i, f (O.ids x i) :=
    (Equiv.sum_comp (O.ids x) f).symm
  rw [sum]
  unfold bill
  apply sum_le_sum
  intro i _
  by_cases h : i.val < D.stop x
  · simp [f, h, inside i h]
  · simp [h]

end Order
end SameVerdict
