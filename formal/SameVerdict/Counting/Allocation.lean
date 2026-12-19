module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Fitting a law to partially observed records

Each record can split its weight over a finite set of outcomes. The same
fit minimizes every sum of positive excesses above a common threshold.
For equal total masses the zero threshold gives the distance in total
variation. The argument applies to arbitrary finite choice sets.
-/

public section

namespace SameVerdict

open Finset

variable {ι κ : Type} [Fintype κ]
variable {X : ι → Finset κ} {p : ι → ℝ} {q : κ → ℝ} {w : ι → κ → ℝ}

/-- A nonnegative transport plan from records to their allowed outcomes.
Only the row sums are prescribed. -/
@[mk_iff]
structure Allocation (X : ι → Finset κ) (p : ι → ℝ) (w : ι → κ → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  supported : ∀ i j, j ∉ X i → w i j = 0
  rows : ∀ i, ∑ j, w i j = p i

namespace Allocation

private theorem compact (X : ι → Finset κ) (p : ι → ℝ) :
    IsCompact {w | Allocation X p w} := by
  have box : IsCompact (Set.Icc (0 : ι → κ → ℝ) (fun i _ => p i)) := isCompact_Icc
  apply box.of_isClosed_subset
  · simp only [allocation_iff, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    · apply isClosed_le <;> fun_prop
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_eq <;> fun_prop
  · intro w hw
    refine ⟨hw.nonneg, fun i j => ?_⟩
    exact (single_le_sum (s := univ) (fun k _ => hw.nonneg i k) (mem_univ j)).trans_eq
      (hw.rows i)

private theorem initial (hp : ∀ i, 0 ≤ p i) (live : ∀ i, 0 < p i → (X i).Nonempty) :
    {w | Allocation X p w}.Nonempty := by
  classical
  have row (i : ι) : ∃ v : κ → ℝ, (∀ j, 0 ≤ v j) ∧
      (∀ j, j ∉ X i → v j = 0) ∧ ∑ j, v j = p i := by
    rcases (hp i).eq_or_lt with zero | pos
    · exact ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp [← zero]⟩
    obtain ⟨k, hk⟩ := live i pos
    exact ⟨fun j => if k = j then p i else 0,
      fun _ => iteInduction (fun _ => pos.le) (fun _ => le_rfl),
      fun j hj => ite_eq_right (ne_of_mem_of_not_mem hk hj), by simp⟩
  choose w nonneg supported rows using row
  exact ⟨w, nonneg, supported, rows⟩

private theorem spent (h : Allocation X p w) {i : ι} {B : Finset κ} (sub : X i ⊆ B) :
    ∑ j ∈ B, w i j = p i :=
  (sum_subset (subset_univ B) fun j _ out => h.supported i j fun hj => out (sub hj)).trans
    (h.rows i)

variable [Fintype ι]

/-- Move mass inside one record. No other record's budget changes. -/
private theorem transfer [DecidableEq κ] (h : Allocation X p w) {i : ι} {x y : κ} {d : ℝ}
    (hy : y ∈ X i) (hd : 0 < d) (le : d ≤ w i x) :
    ∃ v, Allocation X p v ∧ ∀ j, ∑ k, v k j =
      (∑ k, w k j) + ((if y = j then d else 0) - if x = j then d else 0) := by
  classical
  let Δ (j : κ) := (if y = j then d else 0) - if x = j then d else 0
  let v (k : ι) (j : κ) := w k j + if i = k then Δ j else 0
  refine ⟨v, ⟨?_, ?_, ?_⟩, fun j => by simp [v, sum_add_distrib, Δ]⟩
  · intro k j
    by_cases eq : i = k
    · subst k
      have sub : (if x = j then d else 0) ≤ w i j := by
        split
        · subst j; exact le
        · exact h.nonneg i j
      simp only [v, ite_true, Δ, ← add_sub_assoc]
      exact sub_nonneg.mpr (sub.trans (le_add_of_nonneg_right
        (by split <;> [exact hd.le; exact le_rfl])))
    · simp [v, eq, h.nonneg]
  · intro k j out
    have hx : x ∈ X i := by
      by_contra no
      exact (hd.trans_le le).ne' (h.supported _ _ no)
    by_cases eq : i = k
    · subst k
      simp [v, Δ, h.supported _ _ out, ne_of_mem_of_not_mem hx out, ne_of_mem_of_not_mem hy out]
    · simp [v, eq, h.supported _ _ out]
  · intro k
    simp [v, Δ, sum_add_distrib, sum_ite_irrel, sum_sub_distrib, h.rows]

/-- At a least-squares fit every record spends only on columns of
minimum residual among the choices open to it. -/
private theorem balanced (X : ι → Finset κ) (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (live : ∀ i, 0 < p i → (X i).Nonempty) :
    ∃ w, Allocation X p w ∧ ∀ i x, 0 < w i x → ∀ y ∈ X i,
      (∑ k, w k x) - q x ≤ (∑ k, w k y) - q y := by
  classical
  let loss (v : ι → κ → ℝ) := ∑ j, ((∑ i, v i j) - q j) ^ 2
  have cont : Continuous loss := by unfold loss; fun_prop
  obtain ⟨w, hw, best⟩ := (compact X p).exists_isMinOn (initial hp live) cont.continuousOn
  refine ⟨w, hw, fun i x pos y hy => ?_⟩
  let r (j : κ) := (∑ k, w k j) - q j
  change r x ≤ r y
  by_contra! bad
  have ne : x ≠ y := fun eq => bad.ne (congrArg r eq.symm)
  let d := min (w i x) ((r x - r y) / 2)
  have hd : 0 < d := lt_min pos (half_pos (sub_pos.mpr bad))
  have small : d < r x - r y := (min_le_right ..).trans_lt (half_lt_self (sub_pos.mpr bad))
  obtain ⟨v, hv, col⟩ := transfer hw hy hd (show d ≤ w i x from min_le_left ..)
  have diff (j : κ) : ((∑ k, v k j) - q j) ^ 2 =
      (r j ^ 2 + if x = j then d ^ 2 - 2 * r x * d else 0) +
        if y = j then d ^ 2 + 2 * r y * d else 0 := by
    rw [col]
    unfold r
    by_cases a : x = j
    · subst j; simp [Ne.symm ne]; ring
    by_cases b : y = j
    · subst j; simp [ne]; ring
    simp [a, b]
  have le : (∑ j, r j ^ 2) ≤ loss v := best hv
  simp only [loss, diff, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at le
  linarith only [le, mul_pos hd (sub_pos.mpr small)]

variable [DecidableEq κ]

/-- A set of outcomes must absorb all mass confined to it. Its excess
over a target is a lower bound on the total positive excess. -/
theorem excess_le (h : Allocation X p w) (q : κ → ℝ) (B : Finset κ) :
    (∑ i with X i ⊆ B, p i) - ∑ j ∈ B, q j ≤
      ∑ j, max ((∑ i, w i j) - q j) 0 := by
  have lower : (∑ i with X i ⊆ B, p i) ≤ ∑ j ∈ B, ∑ i, w i j := by
    rw [sum_filter, sum_comm]
    apply sum_le_sum
    intro i _
    split
    · rename_i sub
      exact (h.spent sub).ge
    · exact sum_nonneg fun _ _ => h.nonneg _ _
  refine (sub_le_sub_right lower (∑ j ∈ B, q j)).trans ?_
  rw [← sum_sub_distrib]
  exact (sum_le_sum fun _ _ => le_max_left _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => le_max_right ..)

/-- One allocation minimizes total positive excess at *every* threshold.
The worst set of outcomes certifies the optimum. For equal total masses,
threshold zero gives the least total variation from the target. -/
theorem optimal (q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (live : ∀ i, 0 < p i → (X i).Nonempty) :
    ∃ w, Allocation X p w ∧ ∀ c : ℝ,
      IsGreatest (Set.range fun B : Finset κ =>
        (∑ i with X i ⊆ B, p i) - ∑ j ∈ B, (q j + c))
        (∑ j, max ((∑ i, w i j) - (q j + c)) 0) := by
  obtain ⟨w, h, best⟩ := balanced X p q hp live
  refine ⟨w, h, fun c => ⟨?_, ?_⟩⟩
  · let B := univ.filter fun j => q j + c < ∑ i, w i j
    have sat : (∑ i with X i ⊆ B, p i) = ∑ j ∈ B, ∑ i, w i j := by
      rw [sum_filter, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      split
      · rename_i sub
        exact (h.spent sub).symm
      · rename_i no
        symm
        apply sum_eq_zero
        intro j hj
        by_contra! pos
        have high := (mem_filter.mp hj).2
        apply no
        intro k hk
        have := best i j ((h.nonneg i j).lt_of_ne pos.symm) k hk
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
    refine ⟨B, ?_⟩
    dsimp only
    rw [sat, ← sum_sub_distrib, sum_filter]
    simp only [max_def, sub_nonpos, ← not_le, ite_not]
  · rintro _ ⟨B, rfl⟩
    exact h.excess_le (fun j => q j + c) B

/-- Upper bounds on the outcome masses are attainable exactly when
every set of outcomes has room for the records forced into it. -/
theorem within_iff (hp : ∀ i, 0 ≤ p i) :
    (∃ w, Allocation X p w ∧ ∀ j, ∑ i, w i j ≤ q j) ↔
    ∀ B : Finset κ, (∑ i with X i ⊆ B, p i) ≤ ∑ j ∈ B, q j := by
  constructor
  · rintro ⟨w, h, cols⟩ B
    exact sub_nonpos.mp (by
      simpa [fun j => max_eq_right (sub_nonpos.mpr (cols j))] using h.excess_le q B)
  intro fit
  have live (i : ι) (pos : 0 < p i) : (X i).Nonempty := by
    by_contra! empty
    have mem : i ∈ univ.filter (fun a => X a ⊆ (∅ : Finset κ)) :=
      mem_filter.mpr ⟨mem_univ _, by simp [empty]⟩
    exact pos.not_ge ((single_le_sum (fun a _ => hp a) mem).trans
      ((fit ∅).trans_eq sum_empty))
  obtain ⟨w, h, best⟩ := optimal q hp live
  obtain ⟨B, eq⟩ := (best 0).1
  simp only [add_zero] at eq
  have bound := eq.ge.trans (sub_nonpos.mpr (fit B))
  refine ⟨w, h, fun j => ?_⟩
  have one := single_le_sum (fun k _ => le_max_right ((∑ i, w i k) - q k) 0) (mem_univ j)
  exact sub_nonpos.mp ((le_max_left _ _).trans (one.trans bound))

/-- Equal totals turn all the upper bounds into equalities. -/
theorem exists_iff (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = ∑ j, q j) :
    (∃ w, Allocation X p w ∧ ∀ j, ∑ i, w i j = q j) ↔
    ∀ B : Finset κ, (∑ i with X i ⊆ B, p i) ≤ ∑ j ∈ B, q j := by
  rw [← within_iff hp]
  constructor
  · exact fun ⟨w, h, cols⟩ => ⟨w, h, fun j => (cols j).le⟩
  rintro ⟨w, h, le⟩
  have sum : (∑ j, ∑ i, w i j) = ∑ j, q j := by
    rw [sum_comm]
    simp only [h.rows, total]
  exact ⟨w, h, fun j => (sum_eq_sum_iff_of_le (fun j _ => le j)).mp sum j (mem_univ _)⟩

end Allocation

end SameVerdict
