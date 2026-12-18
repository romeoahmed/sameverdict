module

public import SameVerdict.Counting.Binary

import Mathlib.Data.Nat.Choose.Sum

/-!
# A binary suffix under two sampling laws

Fix the number of marks in a shuffled word. Each suffix occurs once for
every compatible prefix. Counting those prefixes gives both the exact
recursion and a comparison with independent fair signs. The latter holds
for every nonnegative integer score, including a tail indicator or the
excess number of rounds. Squaring clears the square root in the bound.
-/

@[expose] public section

namespace SameVerdict.Words

open Finset Vote

variable {v : Vote} {m n u p : ℕ}

/-- Total score on the `2 ^ u` equally likely fair-bit words. -/
def fairTotal (u : ℕ) (f : List Vote → ℕ) :=
  ∑ xs ∈ words u with xs.count tie = 0, f xs

theorem fairTotal_eq (v : Vote) (u : ℕ) (f : List Vote → ℕ) :
    fairTotal u f = ∑ p ∈ range (u + 1), binaryTotal v u p f := by
  unfold fairTotal
  rw [← sum_fiberwise_of_maps_to (t := range (u + 1)) (g := List.count v)
    (fun xs h => mem_range_succ_iff.mpr (by
      rw [← mem_words.mp (mem_filter.mp h).1]
      exact List.count_le_length)) f]
  simp only [binaryTotal, filter_filter, and_comm]

theorem fairTotal_one (u : ℕ) : fairTotal u (fun _ => 1) = 2 ^ u := by
  rw [fairTotal_eq win]
  simp only [binaryTotal, sum_const, Nat.nsmul_eq_mul, mul_one,
    marked_words (by decide : win ≠ tie)]
  exact Nat.sum_range_choose u

/-- Prepending `n` fair bits multiplies every suffix count by `2 ^ n`. -/
theorem fairTotal_drop (n u : ℕ) (f : List Vote → ℕ) :
    fairTotal (n + u) (fun xs => f (xs.drop n)) = 2 ^ n * fairTotal u f := by
  rw [fairTotal, sum_filter, split_sum, ← fairTotal_one, fairTotal, sum_mul, sum_filter]
  apply sum_congr rfl
  intro xs hx
  rw [← mem_words.mp hx]
  by_cases binary : xs.count tie = 0
  · simp only [List.count_append, binary, zero_add, List.drop_left, ↓reduceIte, one_mul,
      fairTotal, sum_filter]
  · simp [List.count_append, binary]

/-- With `p` marks in all, a suffix with `z` marks has `n.choose (p - z)`
compatible prefixes of length `n` if `z ≤ p`, and none otherwise. -/
theorem binaryTotal_drop (side : v ≠ tie) (n u p : ℕ) (f : List Vote → ℕ) :
    binaryTotal v (n + u) p (fun xs => f (xs.drop n)) =
      ∑ z ∈ range (u + 1),
        (if z ≤ p then n.choose (p - z) else 0) * binaryTotal v u z f := by
  rw [binaryTotal, sum_filter, split_sum _ n u, sum_comm]
  rw [← sum_fiberwise_of_maps_to (t := range (u + 1)) (g := List.count v)
    (fun xs h => mem_range_succ_iff.mpr (by
      rw [← mem_words.mp h]
      exact List.count_le_length))]
  apply sum_congr rfl
  intro z _
  conv => rhs; rw [binaryTotal, ← filter_filter, sum_filter, mul_sum]
  apply sum_congr rfl
  intro ys hy
  have mark := (mem_filter.mp hy).2
  rw [← marked_words side, ← Nat.nsmul_eq_mul]
  by_cases le : z ≤ p
  · rw [ite_eq_left le, ← sum_const, sum_filter]
    apply sum_congr rfl
    intro xs hx
    rw [← mem_words.mp hx, List.drop_left]
    simp only [List.count_append, mark]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right le, Nat.nsmul_eq_mul, zero_mul]
    apply sum_eq_zero
    intro xs _
    simp only [List.count_append, mark]
    exact ite_eq_right (by omega)

/-- The central binomial mass `p(n)` satisfies
`(4⌈n/2⌉ + 1) p(n)² ≤ (4⌈(n+1)/2⌉ + 1) p(n+1)²`.
After an even length the cleared inequality has a one-unit slack. -/
private theorem central_step (n : ℕ) :
    4 * ((4 * ((n + 1) / 2) + 1) * (n.choose (n / 2)) ^ 2) ≤
      (4 * ((n + 2) / 2) + 1) * ((n + 1).choose ((n + 1) / 2)) ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
      show (2 * k + 2) / 2 = k + 1 by omega]
    have eq := Nat.choose_mul_succ_eq (2 * k) k
    rw [show 2 * k + 1 - k = k + 1 by omega] at eq
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (k + 1) ^ 2)
    rw [mul_assoc (4 * (k + 1) + 1), ← mul_pow, ← eq]
    exact (Nat.le_add_right _ ((2 * k).choose k ^ 2)).trans_eq (by ring)
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1 + 2) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      Nat.choose_succ_succ', Nat.choose_symm_of_eq_add (by omega : 2 * k + 1 = k + 1 + k)]
    exact le_of_eq (by ring)

private theorem central_le (n u : ℕ) :
    (4 * ((n + 1) / 2) + 1) * (2 ^ u * n.choose (n / 2)) ^ 2 ≤
      (4 * ((n + u + 1) / 2) + 1) * ((n + u).choose ((n + u) / 2)) ^ 2 := by
  induction u with
  | zero => simp
  | succ u ih =>
    apply le_trans _ (central_step (n + u))
    rw [pow_succ' 2 u, mul_assoc, mul_pow 2, mul_left_comm _ (2 ^ 2)]
    exact Nat.mul_le_mul_left 4 ih

/-- Twice the length rounded up to even, plus one. -/
def wallis (n : ℕ) : ℕ := 4 * ((n + 1) / 2) + 1

/-- A nonnegative score of the last `u` signs under a central tally has mean
at most `√(wallis m / wallis (m - u))` times its mean under fair bits. -/
theorem central_suffix (side : v ≠ tie) (fit : u ≤ m)
    (central : p = m / 2 ∨ p = (m + 1) / 2) (f : List Vote → ℕ) :
    wallis (m - u) * (2 ^ u * binaryTotal v m p (fun xs => f (xs.drop (m - u)))) ^ 2 ≤
      wallis m * (m.choose p * fairTotal u f) ^ 2 := by
  unfold wallis
  let n := m - u
  have count : binaryTotal v m p (fun xs => f (xs.drop n)) ≤
      n.choose (n / 2) * fairTotal u f := by
    conv => lhs; arg 2; rw [show m = n + u by omega]
    rw [binaryTotal_drop side, fairTotal_eq v, mul_sum]
    apply sum_le_sum
    intro z _
    apply Nat.mul_le_mul_right
    split
    · exact Nat.choose_le_middle ..
    · exact Nat.zero_le _
  have cmp := central_le n u
  rw [show n + u = m by omega] at cmp
  have row : m.choose p = m.choose (m / 2) := by
    rcases central with eq | eq
    · rw [eq]
    · exact Nat.choose_symm_of_eq_add (by omega)
  apply le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2 ^ u) count) 2))
  rw [row, ← mul_assoc (2 ^ u), mul_pow _ (fairTotal u f), mul_pow _ (fairTotal u f),
    ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ cmp

/-- For a suffix covering at most half the panel the factor is at most `√2`. -/
theorem suffix_le (side : v ≠ tie) (short : 2 * u ≤ m)
    (central : p = m / 2 ∨ p = (m + 1) / 2) (f : List Vote → ℕ) :
    (2 ^ u * binaryTotal v m p (fun xs => f (xs.drop (m - u)))) ^ 2 ≤
      2 * (m.choose p * fairTotal u f) ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4 * ((m - u + 1) / 2) + 1)
  rw [← mul_assoc]
  exact (central_suffix side (by omega : u ≤ m) central f).trans
    (Nat.mul_le_mul_right _ (by unfold wallis; omega))

/-- Bound the fair-bit average times `√(p/q)` by `a/b`, with integer
arithmetic throughout. For a central tally use the Wallis ratio. -/
def FairBound (p q u a b : ℕ) (f : List Vote → ℕ) : Prop :=
  p * (b * fairTotal u f) ^ 2 ≤ q * (a * 2 ^ u) ^ 2

theorem FairBound.transfer {a b : ℕ} {f : List Vote → ℕ}
    (cap : FairBound (wallis m) (wallis (m - u)) u a b f) (fit : u ≤ m)
    (x : Panel m) (side : v ≠ tie) (binary : x.val.count tie = 0)
    (central : 2 * x.val.count v = m + 1) :
    b * ∑ y ∈ x.orbit, f (y.val.drop (m - u)) ≤ a * #x.orbit := by
  rw [x.binary_card side binary, x.binary_sum side binary (fun xs => f (xs.drop (m - u)))]
  have cmp := central_suffix side fit
    (Or.inr (by omega : x.val.count v = (m + 1) / 2)) f
  let d := wallis (m - u)
  let c := m.choose (x.val.count v)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ (by unfold d wallis; positivity : 0 < d * (2 ^ u) ^ 2)
  unfold FairBound at cap
  calc
    _ = b ^ 2 * (d * (2 ^ u * binaryTotal v m (x.val.count v)
        (fun xs => f (xs.drop (m - u)))) ^ 2) := by ring
    _ ≤ b ^ 2 * _ := Nat.mul_le_mul_left _ cmp
    _ = c ^ 2 * (wallis m * (b * fairTotal u f) ^ 2) := by unfold c; ring
    _ ≤ c ^ 2 * _ := Nat.mul_le_mul_left _ cap
    _ = _ := by unfold c d; ring

end SameVerdict.Words
