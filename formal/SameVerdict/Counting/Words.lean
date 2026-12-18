module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import SameVerdict.Panel

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.GroupWithZero.Nat

/-!
# Counting ternary words

Splitting at a prefix is a bijection. Splitting off the last vote propagates
a panel statistic to a larger population, while splitting off an order groups
all its answers by their histogram.
-/

@[expose] public section

namespace SameVerdict

open Vote Finset

/-- All ordered vote lists of a given length, before fixing any histogram. -/
def words : ℕ → Finset (List Vote)
  | 0 => {[]}
  | n + 1 => (words n).image (win :: ·) ∪ (words n).image (tie :: ·) ∪ (words n).image (loss :: ·)

@[simp] theorem mem_words {xs : List Vote} {n : ℕ} : xs ∈ words n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons v xs => cases v <;> simp [words, ih]

/-- The same enumeration with the panel size recorded in the type. -/
def panels (m : ℕ) : Finset (Panel m) := (words m).subtype fun xs => xs.length = m

@[simp] theorem mem_panels {m : ℕ} (x : Panel m) : x ∈ panels m := by
  simp [panels, x.property]

theorem panels_nonempty (m : ℕ) : (panels m).Nonempty :=
  ⟨⟨List.replicate m tie, by simp⟩, mem_panels _⟩

namespace Words

theorem split_sum {M : Type} [AddCommMonoid M] (f : List Vote → M) (j n : ℕ) :
    ∑ xs ∈ words (j + n), f xs = ∑ a ∈ words j, ∑ b ∈ words n, f (a ++ b) := by
  rw [← sum_product' _ _ (fun a b => f (a ++ b))]
  refine sum_bij' (fun xs _ => (xs.take j, xs.drop j)) (fun p _ => p.1 ++ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro xs h
    simp only [mem_product, mem_words, List.length_take, List.length_drop, mem_words.mp h]
    omega
  · rintro ⟨a, b⟩ h
    simp only [mem_product, mem_words] at h
    simp [h]
  · exact fun xs _ => List.take_append_drop _ _
  · rintro ⟨a, b⟩ h
    simp only [mem_product, mem_words] at h
    simp only [← h.1, List.take_left, List.drop_left]
  · intro xs _
    simp only [List.take_append_drop]

/-- Weighted number of words ending with w wins and z ties in total. -/
def total (f : List Vote → ℕ) (n w z : ℕ) : ℕ :=
  ∑ xs ∈ words n, if xs.count win = w ∧ xs.count tie = z then f xs else 0

/-- Contribution of the predecessor reached by deleting one win. -/
def previous (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else f (i - 1)

/-- The three predecessors of a histogram. The statistic has already been
fixed before the last vote, for example by a sampled panel. -/
theorem extend (f : List Vote → ℕ) (n w z : ℕ)
    (fixed : ∀ xs ∈ words n, ∀ v, f (xs ++ [v]) = f xs) :
    total f (n + 1) w z = previous (fun i => total f n i z) w +
      previous (fun i => total f n w i) z + total f n w z := by
  unfold total previous
  rw [split_sum _ n 1]
  have one : words 1 = {[win], [tie], [loss]} := by decide
  rw [one]
  cases w <;> cases z <;>
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, zero_add, ← sum_add_distrib] <;>
    apply sum_congr rfl <;> intro xs hx <;> simp [fixed xs hx, Nat.add_assoc]

/-- Numbers of possible orderings of the three counts. -/
def ways (n w z : ℕ) : ℕ := n.choose w * (n - w).choose z

theorem ways_next (n w z : ℕ) :
    ways (n + 1) w z = previous (fun i => ways n i z) w +
      previous (fun i => ways n w i) z + ways n w z := by
  cases w with
  | zero => cases z <;> simp [ways, previous, Nat.choose_succ_succ']
  | succ w =>
    simp only [previous, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ways,
      Nat.choose_succ_succ', Nat.add_sub_add_right, Nat.add_mul, Nat.add_assoc]
    by_cases fit : w < n
    · have eq : n - w = n - (w + 1) + 1 := by omega
      cases z <;> simp [eq, Nat.choose_succ_succ', Nat.mul_add]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < w + 1)]

theorem count (n w z : ℕ) :
    #{xs ∈ words n | xs.count win = w ∧ xs.count tie = z} = ways n w z := by
  rw [card_filter]
  change total (fun _ => 1) n w z = _
  induction n generalizing w z with
  | zero => cases w <;> cases z <;> rw [total, words, sum_singleton] <;> simp [ways]
  | succ n ih =>
    rw [extend (fun _ => 1) n w z (by simp), ways_next]
    simp only [previous, ih]

/-- Number of binary words with a given count of either non-tie sign. -/
theorem marked_words {v : Vote} (hv : v ≠ tie) (t d : ℕ) :
    #{xs ∈ words t | xs.count v = d ∧ xs.count tie = 0} = t.choose d := by
  by_cases le : d ≤ t
  · cases v with
    | win => simpa [Words.ways] using Words.count t d 0
    | tie => contradiction
    | loss =>
      have eq : {xs ∈ words t | xs.count loss = d ∧ xs.count tie = 0} =
          {xs ∈ words t | xs.count win = t - d ∧ xs.count tie = 0} := by
        ext xs
        have h := counts xs
        simp only [mem_filter, mem_words]
        omega
      rw [eq, Words.count, Words.ways, Nat.choose_symm le, Nat.choose_zero_right, mul_one]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le), card_eq_zero, filter_eq_empty_iff]
    intro xs hx h
    exact le (by rw [← h.1, ← mem_words.mp hx]; exact List.count_le_length)

/-- A representative of all words with the same two independent counts. -/
def block (n w z : ℕ) : List Vote :=
  List.replicate w win ++ List.replicate z tie ++ List.replicate (n - w - z) loss

theorem block_perm (xs : List Vote) :
    xs.Perm (block xs.length (xs.count win) (xs.count tie)) := by
  have := Vote.counts xs
  apply List.perm_iff_count.mpr
  intro v
  cases v <;> simp [block, List.count_replicate]
  omega

/-- Group all j-answer orders by their histogram. The result applies to a
path count, a label sum or any other permutation-invariant contribution. -/
theorem group (f : List Vote → ℕ) (j : ℕ)
    (sym : ∀ a ∈ words j, ∀ b : List Vote, a.Perm b → f a = f b) :
    ∑ a ∈ words j, f a = ∑ w ∈ range (j + 1), ∑ z ∈ range (j - w + 1),
      ways j w z * f (block j w z) := by
  rw [← sum_fiberwise_of_maps_to (t := range (j + 1)) (g := List.count win)
    (fun xs h => mem_range_succ_iff.mpr (by
      simpa only [mem_words.mp h] using List.count_le_length (l := xs) (a := win))) f]
  apply sum_congr rfl
  intro w _
  rw [← sum_fiberwise_of_maps_to (t := range (j - w + 1)) (g := List.count tie)
    (fun xs hx => mem_range_succ_iff.mpr (by
      have := Vote.counts xs
      simp only [mem_filter, mem_words] at hx
      omega)) f]
  apply sum_congr rfl
  intro z _
  rw [filter_filter, ← count, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro xs hx
  obtain ⟨len, a, b⟩ := mem_filter.mp hx
  apply sym xs len
  simpa only [mem_words.mp len, a, b] using block_perm xs

/-- Split the first dispatch off each complete word and aggregate it exactly. -/
theorem batch (f : List Vote → ℕ) (j n : ℕ)
    (sym : ∀ a ∈ words j, ∀ b : List Vote, a.Perm b →
      ∀ xs ∈ words n, f (a ++ xs) = f (b ++ xs)) :
    ∑ xs ∈ words (j + n), f xs =
      ∑ w ∈ range (j + 1), ∑ z ∈ range (j - w + 1),
        ways j w z * ∑ xs ∈ words n, f (block j w z ++ xs) := by
  rw [split_sum f j n]
  exact group (fun a => ∑ xs ∈ words n, f (a ++ xs)) j fun a ha b perm =>
    sum_congr rfl (sym a ha b perm)

/-- Appending an unpaid suffix leaves any fixed panel statistic unchanged. -/
theorem population (f : List Vote → ℕ) {m n : ℕ} (le : m ≤ n) (w z : ℕ) :
    let score := fun xs : List Vote => f (xs.take m)
    total score (n + 1) w z = previous (fun i => total score n i z) w +
      previous (fun i => total score n w i) z + total score n w z := by
  apply extend
  intro xs hx _
  rw [List.take_append_of_le_length (show m ≤ xs.length by rwa [mem_words.mp hx])]

end Words
end SameVerdict
