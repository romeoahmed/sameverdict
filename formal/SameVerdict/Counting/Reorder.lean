module

public import Mathlib.Basic.Real.Basic
public import SameVerdict.Counting.Population

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp sensitivity to a change of order

A key records what the sampler must preserve, for example the unordered
set of IDs. Starting from any finite distribution, move mass only between
outcomes with the same key. The worst probability of an event is limited
both by total variation and by the keys on which the event is possible.
One mixture of the original law and a deterministic reordering attains
the smaller bound.
-/

@[expose] public section

noncomputable section

namespace SameVerdict.Reorder

open Finset

variable {Ω K : Type} [Fintype Ω]

/-- Total weight of an event. Normalization to one is optional. -/
def mass (p : Ω → ℝ) (A : Finset Ω) := ∑ x ∈ A, p x

open scoped Classical in
/-- Outcomes whose key permits the event. -/
def reachable (key : Ω → K) (A : Finset Ω) : Finset Ω :=
  {x | ∃ y ∈ A, key y = key x}

/-- Preserve all key events and increase no event's mass by more than `ε`.
Since this preserves total mass, complements give the reverse inequality. -/
structure Within (key : Ω → K) (p q : Ω → ℝ) (ε : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ q x
  fixed : ∀ B : Finset Ω, (∀ x y, key x = key y → x ∈ B → y ∈ B) → mass q B = mass p B
  close : ∀ B : Finset Ω, mass q B ≤ mass p B + ε

variable {p : Ω → ℝ} {ε : ℝ}

private theorem fraction (d : ℝ) (he : 0 ≤ ε) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * d = min ε d := by
  rcases le_or_gt d ε with le | lt
  · exact ⟨1, zero_le_one, le_rfl, by rw [min_eq_right le, one_mul]⟩
  have pos := he.trans_lt lt
  exact ⟨ε / d, div_nonneg he pos.le, (div_le_one pos).mpr lt.le,
    by rw [min_eq_left lt.le, div_mul_cancel₀ _ pos.ne']⟩

/-- Exact event bound under arbitrary changes inside each key. For
a uniform ordered draw, the key can forget the order while retaining
every selected ID. The attaining law may depend on the event. -/
theorem worst (key : Ω → K) (A : Finset Ω) (hp : ∀ x, 0 ≤ p x) (he : 0 ≤ ε) :
    IsGreatest {r | ∃ q, Within key p q ε ∧ mass q A = r}
      (min (mass p A + ε) (mass p (reachable key A))) := by
  classical
  let T := reachable key A
  have mem (x : Ω) : x ∈ T ↔ ∃ y ∈ A, key y = key x := by simp [T, reachable]
  have sub : A ⊆ T := fun x hx => (mem x).mpr ⟨x, hx, rfl⟩
  have stable (x y : Ω) (eq : key x = key y) : x ∈ T → y ∈ T := by
    rw [mem, mem, eq]
    exact id
  constructor
  case right =>
    rintro _ ⟨q, law, rfl⟩
    exact le_min (law.close A) ((sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => law.nonneg i)).trans_eq (law.fixed T stable))
  -- Only outcomes in the reachable set outside the event need to move.
  let D := T \ A
  have select (x : Ω) : ∃ y, key y = key x ∧ (y ∈ A ↔ x ∈ T) ∧ (x ∉ D → y = x) := by
    by_cases move : x ∈ D
    · obtain ⟨y, hy, eq⟩ := (mem x).mp (mem_sdiff.mp move).1
      exact ⟨y, eq, iff_of_true hy (mem_sdiff.mp move).1, fun no => (no move).elim⟩
    refine ⟨x, rfl, ⟨fun h => sub h, fun hx => ?_⟩, fun _ => rfl⟩
    exact Classical.byContradiction fun no => move (mem_sdiff.mpr ⟨hx, no⟩)
  choose f same hit stay using select
  obtain ⟨t, ht, le, amount⟩ := fraction (mass p D) he
  let q (y : Ω) := (1 - t) * p y + t * ∑ x, if f x = y then p x else 0
  let pre (B : Finset Ω) : Finset Ω := {x | f x ∈ B}
  have mix (B : Finset Ω) : mass q B =
      (1 - t) * mass p B + t * mass p (pre B) := by
    simp only [mass, q, pre, sum_add_distrib, ← mul_sum, sum_filter]
    rw [sum_comm (s := B)]
    simp
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr le) (hp y))
      (mul_nonneg ht (sum_nonneg fun x _ => by split <;> [exact hp x; exact le_rfl]))
  · intro B fixed
    have eq : pre B = B := by
      ext x
      simp only [pre, mem_filter, mem_univ, true_and]
      exact ⟨fixed _ _ (same x), fixed _ _ (same x).symm⟩
    rw [mix, eq]
    ring
  · intro B
    have inc : pre B ⊆ B ∪ D := by
      intro x hx
      by_cases move : x ∈ D
      · exact mem_union_right _ move
      have mem : f x ∈ B := (mem_filter.mp hx).2
      exact mem_union_left _ (stay x move ▸ mem)
    have cap : mass p (pre B) ≤ mass p B + mass p D := by
      unfold mass
      rw [← sum_union_inter]
      exact (sum_le_sum_of_subset_of_nonneg inc (fun x _ _ => hp x)).trans
        (le_add_of_nonneg_right (sum_nonneg fun x _ => hp x))
    rw [mix]
    linarith only [mul_le_mul_of_nonneg_left cap ht, amount.trans_le (min_le_left ..)]
  · have eq : pre A = T := by ext x; simp [pre, hit]
    have total : mass p T = mass p A + mass p D := by
      rw [add_comm]
      exact (sum_sdiff sub).symm
    change mass q A = min _ (mass p T)
    rw [mix, eq, total, min_add_add_left, ← amount]
    ring

variable {α : Type} {N m : ℕ}

/-- The first `m` IDs in a population permutation, forgetting their order. -/
def selected (m : ℕ) (π : Equiv.Perm (Fin N)) : Multiset (Fin N) :=
  (List.ofFn π).take m

/-- A fixed subset can produce a bad order exactly when its vote histogram
has one. Repeated values cause no problem. Lift the target word back to
the sampled IDs, then put the unselected IDs back in their old positions. -/
theorem reachable_sample (x : Word α N) (fit : m ≤ N) (bad : Word α m → Prop)
    (π : Equiv.Perm (Fin N)) [DecidablePred bad] :
    π ∈ reachable (selected m) {σ | bad ((x.permute σ).sample fit)} ↔
      ∃ y ∈ ((x.permute π).sample fit).orbit, bad y := by
  classical
  have draw (σ : Equiv.Perm (Fin N)) :
      ((x.permute σ).sample fit).val = ((List.ofFn σ).take m).map x.read := by
    rw [List.map_take, List.map_ofFn]
    rfl
  simp only [reachable, mem_filter, mem_univ, true_and, selected, Multiset.coe_eq_coe,
    Word.mem_orbit, draw]
  constructor
  · rintro ⟨σ, yes, perm⟩
    exact ⟨_, by rw [draw]; exact perm.map _, yes⟩
  rintro ⟨y, perm, yes⟩
  obtain ⟨ids, eq, reorder⟩ :=
    (congrFun (congrFun (List.eq_map_comp_perm x.read) y.val) _).mpr perm
  have len : ids.length = m := by
    rw [reorder.length_eq, List.length_take, List.length_ofFn, min_eq_left fit]
  let z : Word (Fin N) N :=
    ⟨ids ++ (List.ofFn π).drop m, by simp [len, Nat.add_sub_of_le fit]⟩
  obtain ⟨σ, h⟩ := Word.reindex (x := Word.ofFn π) (y := z)
    ((reorder.append_right _).trans (by rw [List.take_append_drop]; exact List.Perm.refl _))
  have read : z.read = (π * σ : Equiv.Perm _) := by
    funext i
    rw [h, Function.comp_apply, Word.read_ofFn]
    rfl
  have full : List.ofFn (π * σ) = ids ++ (List.ofFn π).drop m := by
    rw [← read, Word.list_read]
  have pre : (List.ofFn (π * σ)).take m = ids := by
    rw [full, ← len, List.take_left]
  refine ⟨π * σ, ?_, pre ▸ reorder⟩
  rwa [show (x.permute (π * σ)).sample fit = y from Subtype.ext (by rw [draw, pre, eq])]

end SameVerdict.Reorder
