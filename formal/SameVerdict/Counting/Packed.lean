module

public import SameVerdict.Counting.Suffix

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq

/-!
# Counting by mark count in one natural number

Evaluate the generating function of a word score at `B = 2 ^ bits`.
Prepending free signs multiplies by a power of `B + 1`. If the whole
score fits below `B - 1`, reduction modulo `B - 1` recovers its sum,
and truncation modulo `B ^ j` keeps precisely the terms below degree `j`.
-/

@[expose] public section

namespace SameVerdict.Words

open Finset Vote

/-- A score that depends only on the number of marks is constant on each tally. -/
theorem binaryTotal_count {v : Vote} (side : v ≠ tie) (u x : ℕ) (f : ℕ → ℕ) :
    binaryTotal v u x (fun xs => f (xs.count v)) = u.choose x * f x := by
  rw [binaryTotal]
  calc
    _ = ∑ _xs ∈ words u with _xs.count v = x ∧ _xs.count tie = 0, f x :=
      sum_congr rfl fun xs hx => by rw [(mem_filter.mp hx).2.1]
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, marked_words side]

namespace Packed

variable {bits u : ℕ} {f g : List Vote → ℕ}

/-- The coefficient of `B ^ x` counts the score on words with `x` wins. -/
def pack (bits u : ℕ) (f : List Vote → ℕ) :=
  fairTotal u fun xs => f xs * (2 ^ bits) ^ xs.count win

theorem congr (eq : ∀ xs : List Vote, xs.length = u → f xs = g xs) :
    pack bits u f = pack bits u g :=
  sum_congr rfl fun xs hx =>
    congrArg (· * _) (eq xs (mem_words.mp (mem_filter.mp hx).1))

theorem add (bits u : ℕ) (f g : List Vote → ℕ) :
    pack bits u (fun xs => f xs + g xs) = pack bits u f + pack bits u g := by
  simp only [pack, fairTotal, add_mul, sum_add_distrib]

theorem const (bits u k : ℕ) :
    pack bits u (fun _ => k) = (2 ^ bits + 1) ^ u * k := by
  rw [pack, fairTotal_eq win, add_pow, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [binaryTotal_count (by decide : win ≠ tie) u x (fun i => k * (2 ^ bits) ^ i),
    one_pow, Nat.cast_id]
  ac_rfl

/-- The binomial convolution for dropping a prefix, at the evaluation point. -/
theorem drop (bits n u : ℕ) (f : List Vote → ℕ) :
    pack bits (n + u) (fun xs => f (xs.drop n)) =
      (2 ^ bits + 1) ^ n * pack bits u f := by
  have one := const bits n 1
  rw [mul_one] at one
  rw [← one, pack, fairTotal, sum_filter, split_sum, pack, fairTotal, sum_filter, sum_mul]
  apply sum_congr rfl
  intro xs hx
  rw [← mem_words.mp hx]
  by_cases binary : xs.count tie = 0
  · simp only [List.count_append, binary, zero_add, List.drop_left, ↓reduceIte, one_mul,
      pack, fairTotal, sum_filter, mul_sum, pow_add]
    apply sum_congr rfl
    intro ys _
    split <;> simp [mul_left_comm]
  · simp [List.count_append, binary]

/-- The bound is on the entire score, so no individual digit can carry. -/
def Fits (bits u : ℕ) (f : List Vote → ℕ) := fairTotal u f < 2 ^ bits - 1

theorem total (fit : Fits bits u f) :
    pack bits u f % (2 ^ bits - 1) = fairTotal u f := by
  have h : 2 ^ bits ≡ 1 [MOD 2 ^ bits - 1] := by
    have h := Nat.modEq_zero_iff_dvd.mpr (dvd_refl (2 ^ bits - 1))
    have one : 1 ≤ (2 : ℕ) ^ bits := Nat.two_pow_pos _
    simpa only [Nat.sub_add_cancel one, zero_add] using h.add_right 1
  refine Eq.trans ?_ (Nat.mod_eq_of_lt fit)
  rw [pack, fairTotal, fairTotal, sum_nat_mod, sum_nat_mod _ _ f]
  congr 1
  apply sum_congr rfl
  intro xs _
  simpa only [Nat.ModEq, one_pow, mul_one] using (h.pow (xs.count win)).mul_left (f xs)

/-- Discard the digits of degree `j` and higher. -/
theorem trunc (fit : Fits bits u f) (j : ℕ) :
    pack bits u f % (1 <<< (bits * j)) =
      pack bits u (fun xs => if xs.count win < j then f xs else 0) := by
  rw [Nat.one_shiftLeft, pow_mul]
  have small : pack bits u (fun xs => if xs.count win < j then f xs else 0) <
      (2 ^ bits) ^ j := by
    cases j with
    | zero => simp [pack, fairTotal]
    | succ j =>
      rw [pow_succ']
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right
        (show fairTotal u f < 2 ^ bits from by unfold Fits at fit; omega) (by positivity))
      rw [fairTotal, sum_mul]
      apply sum_le_sum
      intro xs _
      dsimp only
      split
      · rename_i lt
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
      · simp
  refine Eq.trans ?_ (Nat.mod_eq_of_lt small)
  simp only [pack, fairTotal]
  conv => lhs; rw [sum_nat_mod]
  conv => rhs; rw [sum_nat_mod]
  congr 1
  apply sum_congr rfl
  intro xs _
  split
  · rfl
  · rename_i h
    rw [zero_mul, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (not_lt.mp h)) _)

/-- Keep the digits in the half-open interval `[lo, hi)` in place. -/
def slice (bits n lo hi : ℕ) := n % (1 <<< (bits * hi)) - n % (1 <<< (bits * lo))

theorem slice_pack (fit : Fits bits u f) {lo hi : ℕ} (le : lo ≤ hi) :
    slice bits (pack bits u f) lo hi =
      pack bits u (fun xs => if lo ≤ xs.count win ∧ xs.count win < hi then f xs else 0) := by
  rw [slice, trunc fit, trunc fit]
  apply Nat.sub_eq_of_eq_add
  rw [← add]
  apply congr
  intro xs _
  split_ifs <;> omega

/-- Recover a single count, for a fixed tally instead of a fair-bit average. -/
def digit (bits n x : ℕ) := slice bits n x (x + 1) >>> (bits * x)

theorem digit_pack (fit : Fits bits u f) (x : ℕ) :
    digit bits (pack bits u f) x = binaryTotal win u x f := by
  rw [digit, slice_pack fit (by omega), Nat.shiftRight_eq_div_pow, pow_mul]
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [pack, fairTotal, binaryTotal, sum_mul, sum_filter, sum_filter]
  apply sum_congr rfl
  intro xs _
  by_cases h : xs.count win = x
  · simp [h]
  · split_ifs <;> omega

end Packed
end SameVerdict.Words
