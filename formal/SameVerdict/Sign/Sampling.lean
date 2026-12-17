module

public import SameVerdict.Dispatch
public import SameVerdict.Sign.Test

/-!
# Exact type I error on a fixed batch

A draw is a uniform subset of a fixed set of IDs. First split the draw into
non-ties and ties. Inside the non-ties, split it into wins and losses. Both
steps use the same bijection and count actual subsets, including empty ones.
-/

public section

namespace SameVerdict

open Finset

variable {ι : Type} [DecidableEq ι] {s t : Finset ι} {n i : ℕ}

private theorem recover_left {a b : Finset ι} (dis : Disjoint s t) (ha : a ⊆ s) (hb : b ⊆ t) :
    (a ∪ b) ∩ s = a := by
  rw [union_inter_distrib_right, inter_eq_left.mpr ha,
    disjoint_iff_inter_eq_empty.mp (dis.symm.mono_left hb), union_empty]

/-- Uniform sampling from a disjoint union. At a fixed count from the first
part, every selected subset there has the same number of completions. -/
theorem fiber_card (dis : Disjoint s t) (le : i ≤ n)
    (p : Finset ι → Prop) [DecidablePred p] :
    #{u ∈ (s ∪ t).powersetCard n | #(u ∩ s) = i ∧ p (u ∩ s)} =
      #{a ∈ s.powersetCard i | p a} * (#t).choose (n - i) := by
  rw [← card_powersetCard, ← card_product]
  refine card_bij' (fun u _ => (u ∩ s, u ∩ t)) (fun pair _ => pair.1 ∪ pair.2) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨⟨sub, size⟩, count, holds⟩ := by
      simpa only [mem_filter, mem_powersetCard] using hu
    have split : u ∩ s ∪ u ∩ t = u := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
    have sum := card_union_of_disjoint
      (dis.mono (inter_subset_right (s₁ := u)) (inter_subset_right (s₁ := u)))
    rw [split, size, count] at sum
    simp only [mem_product, mem_filter, mem_powersetCard]
    exact ⟨⟨⟨inter_subset_right, count⟩, holds⟩, inter_subset_right, by omega⟩
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_filter, mem_powersetCard] at hab ⊢
    obtain ⟨⟨⟨ha, ca⟩, holds⟩, hb, cb⟩ := hab
    rw [recover_left dis ha hb, card_union_of_disjoint (dis.mono ha hb)]
    exact ⟨⟨union_subset_union ha hb, by omega⟩, ca, holds⟩
  · intro u hu
    have sub := (mem_powersetCard.mp (mem_filter.mp hu).1).1
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr sub)
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_filter, mem_powersetCard] at hab
    obtain ⟨⟨⟨ha, _⟩, _⟩, hb, _⟩ := hab
    simp only [recover_left dis ha hb, show (a ∪ b) ∩ t = b by
      rw [union_comm, recover_left dis.symm hb ha]]

theorem sample_split (dis : Disjoint s t) (n : ℕ)
    (p : Finset ι → Prop) [DecidablePred p] :
    #{u ∈ (s ∪ t).powersetCard n | p (u ∩ s)} =
      ∑ i ∈ range (n + 1), #{a ∈ s.powersetCard i | p a} * (#t).choose (n - i) := by
  rw [card_eq_sum_card_fiberwise (f := fun u => #(u ∩ s)) (t := range (n + 1)) (by
    intro u hu
    have len := (mem_powersetCard.mp (mem_filter.mp hu).1).2
    exact mem_range_succ_iff.mpr (len ▸ card_le_card inter_subset_left))]
  apply sum_congr rfl
  intro i hi
  rw [← fiber_card dis (mem_range_succ_iff.mp hi) p]
  simp only [filter_filter, and_comm]

theorem urn_count (dis : Disjoint s t) (h a : ℕ) :
    #{u ∈ (s ∪ t).powersetCard h | a ≤ #(u ∩ s)} = Urn.tail #s #t h a := by
  rw [sample_split dis h (fun x => a ≤ #x)]
  have rangeEq : Ico a (h + 1) = {i ∈ range (h + 1) | a ≤ i} := by
    ext i
    simp [and_comm]
  rw [Urn.tail, rangeEq, sum_filter]
  apply sum_congr rfl
  intro i hi
  have select : {x ∈ s.powersetCard i | a ≤ #x} =
      if a ≤ i then s.powersetCard i else ∅ := by
    ext x
    simp only [mem_filter]
    split <;> simp [mem_powersetCard] <;> omega
  rw [select, Urn.mass, ite_eq_left (mem_range_succ_iff.mp hi)]
  split <;> simp [card_powersetCard]

namespace Level

variable (α : Level) {wins losses ties : Finset ι} {m u : ℕ}

/-- The approval count on actual sampled IDs, split by number of non-ties. -/
theorem approvals (signs : Disjoint wins losses) (other : Disjoint (wins ∪ losses) ties) :
    #{x ∈ (wins ∪ losses ∪ ties).powersetCard m |
      α.critical u #(x ∩ (wins ∪ losses)) ≤ #(x ∩ wins)} =
    ∑ h ∈ range (m + 1), Urn.tail #wins #losses h (α.critical u h) * (#ties).choose (m - h) := by
  have proj (x : Finset ι) : x ∩ (wins ∪ losses) ∩ wins = x ∩ wins := by
    rw [inter_assoc, inter_eq_right.mpr subset_union_left]
  have split := sample_split other m (fun v => α.critical u #v ≤ #(v ∩ wins))
  simp only [proj] at split
  rw [split]
  apply sum_congr rfl
  intro h _
  rw [← urn_count signs]
  congr 2
  ext x
  simp only [mem_filter, mem_powersetCard]
  exact and_congr_right fun hx => by rw [hx.2]

/-- At most α of the uniform m-subsets approve under the finite-batch null.
The inequality is multiplied by the denominator of α, with no rounding. -/
theorem size_control (signs : Disjoint wins losses) (other : Disjoint (wins ∪ losses) ties)
    (null : #wins ≤ #losses) (size : #wins + #losses + #ties = m + u) :
    α.den * #{x ∈ (wins ∪ losses ∪ ties).powersetCard m |
      α.critical u #(x ∩ (wins ∪ losses)) ≤ #(x ∩ wins)} ≤
    α.num * #((wins ∪ losses ∪ ties).powersetCard m) := by
  rw [α.approvals signs other, card_powersetCard, card_union_of_disjoint other,
    card_union_of_disjoint signs, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, mul_sum]
  apply sum_le_sum
  intro h hh
  have fit := mem_range_succ_iff.mp hh
  dsimp only
  by_cases tooMany : #wins + #losses < h
  · have zero := Urn.tail_le #wins #losses h (α.critical u h)
    rw [Nat.choose_eq_zero_of_lt tooMany] at zero
    simp [Nat.eq_zero_of_le_zero zero]
  by_cases tooFew : #ties < m - h
  · simp [Nat.choose_eq_zero_of_lt tooFew]
  rw [← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (α.critical_valid u h _ _ null (by omega) (by omega))

open Vote

/-- Translate each sampled ID to a vote. No label outside the panel enters. -/
@[expose] def sign (wins losses : Finset ι) (x : ι) : Vote :=
  if x ∈ wins then win else if x ∈ losses then loss else tie

private theorem count_sign {xs : List ι} (nd : xs.Nodup) (v : Vote) (s : Finset ι)
    (iff : ∀ i, sign wins losses i = v ↔ i ∈ s) :
    (xs.map (sign wins losses)).count v = #(xs.toFinset ∩ s) := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter]
  congr 1
  ext i
  simp [iff]

/-- The verdict returned by the scheduled purchases in the supplied order.
Padding with empty orders lets us evaluate at a fixed round index. -/
@[expose] def outcome (S : Schedule) (u e : ℕ) (observe : ι → Vote) (xs : List ι) : Bool :=
  let panel : Panel xs.length := ⟨xs.map observe, List.length_map _⟩
  let c := α.rule u
  c.report xs.length (panel.val.take (c.trace S e xs.length panel))

theorem outcome_iff (S : Schedule) (u e : ℕ) (signs : Disjoint wins losses)
    {xs : List ι} (nd : xs.Nodup) {observe : ι → Vote}
    (agree : ∀ i ∈ xs, observe i = sign wins losses i) :
    α.outcome S u e observe xs = true ↔
      α.critical u #(xs.toFinset ∩ (wins ∪ losses)) ≤ #(xs.toFinset ∩ wins) := by
  have hw := count_sign (wins := wins) (losses := losses) nd win wins (by
    intro i
    grind [sign])
  have hl := count_sign (wins := wins) (losses := losses) nd loss losses (by
    intro i
    by_cases h : i ∈ wins
    · simp [sign, h, disjoint_left.mp signs h]
    · simp [sign, h])
  unfold outcome
  dsimp only
  rw [Cutoff.trace_verdict, Cutoff.approve, decide_eq_true_eq, inter_union_distrib_left,
    card_union_of_disjoint (signs.mono inter_subset_right inter_subset_right)]
  simp only [List.map_congr_left agree, rule, hw, hl]

/-- Size control survives *every* ordering of each sampled set, the choice of
prices, capacities and the batching allowance. Randomize the order freely. -/
theorem audit_size (S : Schedule) (e : ℕ) (order : Finset ι → List ι)
    (perm : ∀ x, (order x).Perm x.toList)
    (signs : Disjoint wins losses) (other : Disjoint (wins ∪ losses) ties)
    (null : #wins ≤ #losses) (size : #wins + #losses + #ties = m + u)
    {observe : ι → Vote} (agree : ∀ i ∈ wins ∪ losses ∪ ties, observe i = sign wins losses i) :
    α.den * #{x ∈ (wins ∪ losses ∪ ties).powersetCard m |
      α.outcome S u e observe (order x) = true} ≤
    α.num * #((wins ∪ losses ∪ ties).powersetCard m) := by
  refine le_of_eq_of_le ?_ (α.size_control signs other null size)
  refine congrArg (fun s : Finset (Finset ι) => α.den * #s) (filter_congr ?_)
  intro x hx
  have mem (i : ι) : i ∈ order x ↔ i ∈ x := (perm x).mem_iff.trans mem_toList
  have same : (order x).toFinset = x := by ext; simp [mem]
  rw [α.outcome_iff S u e signs ((perm x).nodup_iff.mpr (nodup_toList x))
    (fun i hi => agree i ((mem_powersetCard.mp hx).1 ((mem i).mp hi))), same]

end Level
end SameVerdict
