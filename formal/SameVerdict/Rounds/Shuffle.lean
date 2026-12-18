module

public import SameVerdict.Counting.Orbit
public import SameVerdict.Panel
public import SameVerdict.Rounds.Exchange

/-!
# Which positions can still be shuffled at the serial stop?

For a given first crossing T, permutations of the first T−1 votes preserve
both the open prefix at T−1 and the decision at T. Centering separately on
each word lets us condition on T alone.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

variable {m n t i j : ℕ}

namespace Panel

private def swap (x : Panel m) (i j : ℕ) : Panel m :=
  ⟨(x.val.set i (x.val[j]?.getD .tie)).set j (x.val[i]?.getD .tie), by simp [x.property]⟩

private theorem get_swap (x : Panel m) (hi : i < m) (hj : j < m) (k : ℕ) :
    (x.swap i j).val[k]? = x.val[(Equiv.swap i j) k]? := by
  simp only [swap, List.getElem?_set, List.length_set, x.property, ite_eq_left hi,
    ite_eq_left hj, List.getElem?_eq_getElem (show i < x.val.length by rwa [x.property]),
    List.getElem?_eq_getElem (show j < x.val.length by rwa [x.property]), Option.getD_some,
    Equiv.swap_apply_def]
  have a := List.getElem?_eq_getElem (l := x.val) (i := i) (by rwa [x.property])
  have b := List.getElem?_eq_getElem (l := x.val) (i := j) (by rwa [x.property])
  grind

private theorem swap_twice (hi : i < m) (hj : j < m) (x : Panel m) :
    (x.swap i j).swap i j = x := by
  apply Subtype.ext
  apply List.ext_getElem?
  intro k
  rw [get_swap _ hi hj, get_swap _ hi hj, Equiv.swap_apply_self]

private theorem take_swap (x : Panel m) (hi : i < n) (hj : j < n) (le : n ≤ m) :
    ((x.swap i j).val.take n).Perm (x.val.take n) := by
  have len := x.property
  have a : i < (x.val.take n).length := by simp; omega
  have b : j < (x.val.take n).length := by simp; omega
  simpa only [swap, List.take_set, List.getElem_take,
    List.getElem?_eq_getElem (show i < x.val.length by omega),
    List.getElem?_eq_getElem (show j < x.val.length by omega), Option.getD_some] using
    List.set_set_perm a b

/-- Sum of a real score over the first n votes. -/
def score (w : Vote → ℝ) (x : Panel m) (n : ℕ) := ((x.val.take n).map w).sum

private def centered (w : Vote → ℝ) (n : ℕ) (x : Panel m) (i : ℕ) :=
  w (x.val[i]?.getD .tie) - x.score w n / n

private theorem sum_raw (w : Vote → ℝ) (x : Panel m) (le : t ≤ m) :
    ∑ i ∈ range t, w (x.val[i]?.getD .tie) = x.score w t := by
  induction t with
  | zero => simp [score]
  | succ t ih =>
    have lt : t < x.val.length := by rwa [x.property]
    rw [sum_range_succ, ih (by omega), score, score, List.take_succ_eq_append_getElem lt,
      List.getElem?_eq_getElem lt]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Option.getD_some]

private theorem sum_centered (w : Vote → ℝ) (x : Panel m) (n : ℕ) (le : t ≤ m) :
    ∑ i ∈ range t, centered w n x i = x.score w t - t / (n : ℝ) * x.score w n := by
  simp only [centered, sum_sub_distrib, sum_raw w x le, sum_const, card_range, nsmul_eq_mul]
  ring

variable {s : Finset (Panel m)} {w : Vote → ℝ} {b : ℝ}

private theorem exchange (le : n ≤ m)
    (closed : ∀ x ∈ s, ∀ i < n, ∀ j < n, x.swap i j ∈ s)
    (bounded : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) :
    Exchange s (range n) (centered w n) where
  swap i hi j hj f := by
    obtain hi := mem_range.mp hi
    obtain hj := mem_range.mp hj
    have bij := swap_twice (hi.trans_le le) (hj.trans_le le)
    have maps := fun x hx => closed x hx i hi j hj
    refine sum_nbij' (fun x => x.swap i j) (fun x => x.swap i j) maps maps
      (fun x _ => bij x) (fun x _ => bij x) ?_
    intro x _
    congr 1
    funext k
    simp only [Function.comp_apply, centered, get_swap x (hi.trans_le le) (hj.trans_le le),
      score, ((take_swap x hi hj le).map w).sum_eq]
  center x _ := by
    rw [sum_centered w x n le]
    by_cases hn : n = 0
    · simp [score, hn]
    · rw [div_self (by positivity), one_mul, sub_self]
  width x _ := by
    refine ⟨-(x.score w n / n), fun i _ => ?_⟩
    obtain ⟨lo, up⟩ := bounded (x.val[i]?.getD .tie)
    unfold centered
    constructor <;> linarith

/-- Every prefix tracks its linear interpolation. The error is measured
in the length still to be read, even at a random checkpoint. -/
def Tracks (w : Vote → ℝ) (n : ℕ) (b : ℝ) (x : Panel m) : Prop :=
  ∀ t < n, |x.score w t - t / (n : ℝ) * x.score w n| ≤ b * root (n - t : ℕ) ^ 3

private theorem deviations (le : n ≤ m)
    (closed : ∀ x ∈ s, ∀ i < n, ∀ j < n, x.swap i j ∈ s)
    (bounded : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (hb : 1 ≤ b)
    {bad : Finset (Panel m)} (within : bad ⊆ s) (fails : ∀ x ∈ bad, ¬x.Tracks w n b) :
    (bad.card : ℝ) ≤ s.card * (2 * exp (-(b ^ 4))) := by
  apply (exchange le closed bounded).simultaneous hb n (fun k => Ico (n - (k + 1)) n)
    (fun _ _ _ hx => mem_range.mpr (mem_Ico.mp hx).2)
    (fun _ h => by rw [Nat.card_Ico]; omega) within
  intro x hx
  have no := fails x hx
  simp only [Tracks, not_forall, not_le] at no
  obtain ⟨t, lt, shift⟩ := no
  refine ⟨n - t - 1, by omega, ?_⟩
  rw [show n - t - 1 + 1 = n - t by omega, Nat.sub_sub_self lt.le, sum_Ico_eq_sub _ lt.le,
    (exchange le closed bounded).center x (within hx), zero_sub, abs_neg,
    sum_centered w x n (lt.le.trans le)]
  exact shift

private theorem swap_perm (x : Panel m) (hi : i < m) (hj : j < m) :
    (x.swap i j).val.Perm x.val := by
  simpa only [List.take_of_length_le (Nat.le_of_eq x.property),
    List.take_of_length_le (Nat.le_of_eq (x.swap i j).property)] using
    take_swap x hi hj le_rfl

/-- One deterministic prefix. Use its complement as the sampled block
so the variance scale is the length of the unread suffix. -/
theorem prefix_deviation (closed : PermutationClosed s)
    (bounded : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (lt : t < m) (hb : 0 ≤ b) :
    (#{x ∈ s | b < |x.score w t - t / (m : ℝ) * x.score w m|} : ℝ) ≤
      s.card * (2 * exp (-(2 * b ^ 2 / (m - t : ℕ)))) := by
  have sym := exchange le_rfl (fun x hx _ hi _ hj => closed x hx _ (swap_perm x hi hj)) bounded
  have len : #(Ico t m) = m - t := Nat.card_Ico ..
  have bound := sym.deviation (a := Ico t m) (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
    (by rw [len]; omega) hb
  rw [len] at bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨mem, high⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem, ?_⟩
  rw [sum_Ico_eq_sub _ lt.le, sym.center x mem, zero_sub, abs_neg, sum_centered w x m lt.le]
  exact high

/-- All suffixes of the entire panel at once. -/
theorem full_deviations (closed : PermutationClosed s)
    (bounded : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (hb : 1 ≤ b)
    {bad : Finset (Panel m)} (within : bad ⊆ s) (fails : ∀ x ∈ bad, ¬x.Tracks w m b) :
    (bad.card : ℝ) ≤ s.card * (2 * exp (-(b ^ 4))) :=
  deviations le_rfl (fun x hx _ hi _ hj => closed x hx _ (swap_perm x hi hj))
    bounded hb within fails

variable (c : Cutoff)

private theorem swap_stop (x : Panel m) (hi : i < c.stop x - 1) (hj : j < c.stop x - 1) :
    c.stop (x.swap i j) = c.stop x := by
  have le := c.stop_le x
  have same (t : ℕ) (lo : c.stop x - 1 ≤ t) (hi' : t ≤ m) :
      c.stop (x.swap i j) ≤ t ↔ c.stop x ≤ t := by
    have p := take_swap x (hi.trans_le lo) (hj.trans_le lo) hi'
    simp only [Cutoff.stop_le_iff, Cutoff.known_iff, Cutoff.gap, p.count_eq]
  have := same (c.stop x - 1) le_rfl (by omega)
  have := same (c.stop x) (by omega) le
  omega

/-- Condition on the length of the last open prefix. Swaps inside that
prefix preserve the stopping position, so the same deviation bound
applies in each class. Summing the class sizes avoids a factor of `m`. -/
theorem stopped_deviations (closed : PermutationClosed s)
    (bounded : ∀ v, w v ∈ Set.Icc (0 : ℝ) 1) (hb : 1 ≤ b)
    {bad : Finset (Panel m)} (within : bad ⊆ s)
    (fails : ∀ x ∈ bad, ¬x.Tracks w (c.stop x - 1) b) :
    (bad.card : ℝ) ≤ s.card * (2 * exp (-(b ^ 4))) := by
  let g (x : Panel m) := c.stop x - 1
  have split (a : Finset (Panel m)) :
      (a.card : ℝ) = ∑ k ∈ range (m + 1), (#{x ∈ a | g x = k} : ℝ) := by
    simpa using (sum_fiberwise_of_maps_to (s := a) (t := range (m + 1)) (g := g)
      (fun x _ => mem_range_succ_iff.mpr ((Nat.sub_le _ _).trans (c.stop_le x)))
      (fun _ => (1 : ℝ))).symm
  rw [split bad, split s, sum_mul]
  apply sum_le_sum
  intro n hn
  have le := mem_range_succ_iff.mp hn
  apply deviations le _ bounded hb
  · exact filter_subset_filter _ within
  · intro x hx
    obtain ⟨mem, eq⟩ := mem_filter.mp hx
    rw [← eq]
    exact fails x mem
  · intro x hx i hi j hj
    obtain ⟨mem, eq⟩ := mem_filter.mp hx
    subst n
    refine mem_filter.mpr ⟨closed x mem _ (swap_perm x (hi.trans_le le) (hj.trans_le le)), ?_⟩
    unfold g
    rw [swap_stop c x hi hj]

end Panel
end SameVerdict
