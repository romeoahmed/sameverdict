module

public import SameVerdict.Counting.Allocation
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-!
# Matching records to rounds

An interval must have room for every record confined to it. This condition
is sufficient both for whole records and for divisible weights. If the
target is infeasible, adding the least missing mass at each successive
round minimizes positive excess simultaneously on every prefix.
-/

public section

namespace SameVerdict

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Checking intervals suffices. Split a disconnected set at a missing
round. Each interval contained in it lies on one side of the gap. -/
private theorem cover_intervals {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (X : ι → Finset ℕ) (t : κ → ℕ) {p : ι → M} {q : κ → M}
    (hp : ∀ i, 0 ≤ p i) (fill : ∀ i, ∀ a ∈ X i, ∀ b ∈ X i, Icc a b ⊆ X i)
    (check : ∀ a b, (∑ i with X i ⊆ Icc a b, p i) ≤ ∑ j with t j ∈ Icc a b, q j)
    (B : Finset ℕ) :
    (∑ i with X i ⊆ B, p i) ≤ ∑ j with t j ∈ B, q j := by
  classical
  let confined (B : Finset ℕ) := univ.filter fun i => X i ⊆ B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | h
    · simpa using check 1 0
    let a := B.min' h
    let b := B.max' h
    by_cases whole : Icc a b ⊆ B
    · have eq : B = Icc a b := Subset.antisymm (fun r hr =>
        mem_Icc.mpr ⟨min'_le _ _ hr, le_max' _ _ hr⟩) whole
      rw [eq]
      exact check a b
    obtain ⟨k, bounds, hole⟩ := not_subset.mp whole
    obtain ⟨lo, hi⟩ := mem_Icc.mp bounds
    let L := B.filter (· < k)
    let R := B.filter (¬ · < k)
    have left : L ⊂ B := filter_ssubset.mpr ⟨b, max'_mem _ h, by omega⟩
    have right : R ⊂ B := filter_ssubset.mpr ⟨a, min'_mem _ h, by
      have : a ≠ k := ne_of_mem_of_not_mem (min'_mem _ h) hole
      omega⟩
    have split : confined B ⊆ confined L ∪ confined R := by
      intro i inside
      have sub := (mem_filter.mp inside).2
      simp only [confined, mem_union, mem_filter, mem_univ, true_and]
      by_cases fit : X i ⊆ L
      · exact .inl fit
      obtain ⟨y, hy, outside⟩ := not_subset.mp fit
      have big : k ≤ y := le_of_not_gt fun lt => outside (mem_filter.mpr ⟨sub hy, lt⟩)
      exact .inr fun x hx => mem_filter.mpr ⟨sub hx,
        fun lt => hole (sub (fill i x hx y hy (mem_Icc.mpr ⟨lt.le, big⟩)))⟩
    have bound : ∑ i ∈ confined B, p i ≤
        (∑ i ∈ confined L, p i) + ∑ i ∈ confined R, p i := by
      rw [← sum_union_inter]
      exact (sum_le_sum_of_subset_of_nonneg split (fun i _ _ => hp i)).trans
        (le_add_of_nonneg_right (sum_nonneg fun i _ => hp i))
    refine bound.trans ((add_le_add (ih L left) (ih R right)).trans ?_)
    simpa only [L, R, filter_filter, mem_filter] using
      (sum_filter_add_sum_filter_not {j ∈ univ | t j ∈ B} (fun j => t j < k) q).le

private theorem interval_cuts_iff [DecidableEq κ]
    {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (X : ι → Finset ℕ) (t : κ → ℕ)
    {p : ι → M} {q : κ → M} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (fill : ∀ i, ∀ a ∈ X i, ∀ b ∈ X i, Icc a b ⊆ X i) :
    (∀ B : Finset κ, (∑ i with (univ.filter fun j => t j ∈ X i) ⊆ B, p i) ≤ ∑ j ∈ B, q j) ↔
    ∀ a b, (∑ i with X i ⊆ Icc a b, p i) ≤ ∑ j with t j ∈ Icc a b, q j := by
  classical
  constructor
  · intro fit a b
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hp i)).trans (fit _)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun j hj =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩⟩
  intro check B
  let A := univ.filter fun i => (univ.filter fun j => t j ∈ X i) ⊆ B
  have cover := cover_intervals X t hp fill check (A.biUnion X)
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hp i)).trans
    (cover.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hq j)))
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, subset_biUnion_of_mem X hi⟩
  · intro j hj
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp (mem_filter.mp hj).2
    exact (mem_filter.mp hi).2 (mem_filter.mpr ⟨mem_univ _, ht⟩)

/-- An interval of rounds must have at least as many slots as records
confined to it. These inequalities suffice even for a mixture of rules. -/
theorem match_intervals_iff (X : ι → Finset ℕ) (t : ι → ℕ)
    (fill : ∀ i, ∀ a ∈ X i, ∀ b ∈ X i, Icc a b ⊆ X i) :
    (∃ π : Equiv.Perm ι, ∀ i, t (π i) ∈ X i) ↔
      ∀ a b, #{i | X i ⊆ Icc a b} ≤ #{j | t j ∈ Icc a b} := by
  classical
  constructor
  · rintro ⟨π, ok⟩ a b
    refine card_le_card_of_injOn π (fun i hi => ?_) π.injective.injOn
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 (ok i)⟩
  intro check
  -- Apply finite Hall to the proposed slots, retaining their multiplicities.
  let slots (i : ι) : Finset ι := {j | t j ∈ X i}
  have cover (B : Finset ι) : #{i | slots i ⊆ B} ≤ #B := by
    simpa [slots] using (interval_cuts_iff X t (p := fun _ => 1) (q := fun _ => 1)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) fill).mpr (by simpa using check) B
  have hall (A : Finset ι) : #A ≤ #(A.biUnion slots) := by
    refine le_trans (card_le_card ?_) (cover (A.biUnion slots))
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, subset_biUnion_of_mem slots hi⟩
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => (mem_filter.mp (ok i)).2⟩

/-- With divisible mass the same interval cuts test an arbitrary
weighted log. Output slots may repeat and need not cover every round. -/
theorem allocate_intervals_iff (X : ι → Finset ℕ) (t : κ → ℕ)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (total : ∑ i, p i = ∑ j, q j)
    (fill : ∀ i, ∀ a ∈ X i, ∀ b ∈ X i, Icc a b ⊆ X i) :
    (∃ w, Allocation (fun i => univ.filter fun j => t j ∈ X i) p w ∧
      ∀ j, ∑ i, w i j = q j) ↔
    ∀ a b, (∑ i with X i ⊆ Icc a b, p i) ≤ ∑ j with t j ∈ Icc a b, q j := by
  classical
  rw [Allocation.exists_iff hp total, interval_cuts_iff X t hp hq fill]

/-- On each prefix ending at b it suffices to compare a single suffix
of that prefix. The suffix can depend on b. -/
private theorem prefix_le (t : κ → ℕ) (z u : κ → ℝ)
    (last : ∀ b, ∃ a ≤ b,
      (∑ j with t j ∈ Icc a b, z j) ≤ ∑ j with t j ∈ Icc a b, u j) (n : ℕ) :
    (∑ j with t j < n, z j) ≤ ∑ j with t j < n, u j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ b =>
      obtain ⟨a, ha, le⟩ := last b
      have split (f : κ → ℝ) : (∑ j with t j < b + 1, f j) =
          (∑ j with t j < a, f j) + ∑ j with t j ∈ Icc a b, f j := by
        rw [← sum_filter_add_sum_filter_not _ (fun j => t j < a)]
        congr 1 <;> apply sum_congr _ (fun _ _ => rfl) <;> ext j <;> simp <;> omega
      rw [split, split]
      exact add_le_add (ih a (by omega)) le

/-- A nonnegative slack schedule is optimal for every prefix if each
positive increment makes some interval ending there tight. This is
the certificate computed by the interval recurrence. -/
theorem tight_intervals_optimal (X : ι → Finset ℕ) (t : κ → ℕ)
    {p : ι → ℝ} {q z : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hz : ∀ j, 0 ≤ z j)
    (fill : ∀ i, ∀ a ∈ X i, ∀ b ∈ X i, Icc a b ⊆ X i)
    (fits : ∀ a b, (∑ i with X i ⊆ Icc a b, p i) ≤ ∑ j with t j ∈ Icc a b, (q j + z j))
    (tight : ∀ b, (∀ j, t j = b → z j = 0) ∨ ∃ a ≤ b,
      (∑ i with X i ⊆ Icc a b, p i) = ∑ j with t j ∈ Icc a b, (q j + z j)) :
    ∃ w, Allocation (fun i => univ.filter fun j => t j ∈ X i) p w ∧
      (∀ j, max ((∑ i, w i j) - q j) 0 = z j) ∧
      ∀ (v : ι → κ → ℝ), Allocation (fun i => univ.filter fun j => t j ∈ X i) p v →
        ∀ n, (∑ j with t j < n, z j) ≤ ∑ j with t j < n, max ((∑ i, v i j) - q j) 0 := by
  classical
  have caps (u : κ → ℝ) (hu : ∀ j, 0 ≤ u j) :=
    (Allocation.within_iff hp).trans
      (interval_cuts_iff X t hp (fun j => add_nonneg (hq j) (hu j)) fill)
  obtain ⟨w, hw, cols⟩ := (caps z hz).mpr fits
  have best (v : ι → κ → ℝ) (hv : Allocation (fun i => univ.filter fun j => t j ∈ X i) p v)
      (n : ℕ) : (∑ j with t j < n, z j) ≤ ∑ j with t j < n, max ((∑ i, v i j) - q j) 0 := by
    let u (j : κ) := max ((∑ i, v i j) - q j) 0
    have hu (j : κ) : 0 ≤ u j := le_max_right ..
    have ok := (caps u hu).mp ⟨v, hv, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩
    apply prefix_le t z u
    intro b
    rcases tight b with zero | ⟨a, ha, eq⟩
    · exact ⟨b, le_rfl, sum_le_sum fun j hj => by
        rw [zero j (by simpa using (mem_filter.mp hj).2)]; exact hu j⟩
    refine ⟨a, ha, ?_⟩
    simpa only [sum_add_distrib, add_le_add_iff_left] using eq.ge.trans (ok a b)
  refine ⟨w, hw, fun j => ?_, best⟩
  have le (k : κ) : max ((∑ i, w i k) - q k) 0 ≤ z k :=
    max_le (sub_le_iff_le_add'.mpr (cols k)) (hz k)
  exact (sum_eq_sum_iff_of_le (fun k _ => le k)).mp
    (le_antisymm (sum_le_sum fun k _ => le k) (best w hw (t j + 1))) j
      (mem_filter.mpr ⟨mem_univ j, Nat.lt_succ_self _⟩)

end SameVerdict
