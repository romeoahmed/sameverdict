module

public import SameVerdict.Rounds.Suffix

/-!
# Finite checks for all odd majorities

A check bounds two scores on fair bit strings. Both inequalities are
integer comparisons. Decreasing the length, increasing the allowance or
decreasing the likelihood ratio preserves a check. `MajorityTable` lists
the resulting finite set of numerical hypotheses.
-/

@[expose] public section

namespace SameVerdict.Words

open Finset Vote

/-- The allowed miss probability is `93 / 10000`. For the mean, charge
`b + a` rounds outright and allow `49 / 20 - a` more for the excess. -/
def SuffixCheck (u e b p q : ℕ) : Prop :=
  ∃ a ≤ 2,
    FairBound p q u 93 10000 (fun xs => if b + 7 < suffixRounds win e xs then 1 else 0) ∧
    FairBound p q u (49 - 20 * a) 20 (fun xs => suffixRounds win e xs - (b + a))

/-- The five rows of the finite certificate. Only the final row has
two varying parameters. They satisfy `3 ≤ b ≤ 5` and `1 ≤ e ≤ 7`. -/
structure MajorityTable : Prop where
  first : ∀ b, 3 ≤ b → b ≤ 10 → SuffixCheck (2 ^ b) 0 b 2 1
  near : SuffixCheck 1225 0 10 3 2
  far : SuffixCheck 1428 0 10 9 8
  positive : ∀ b, 1 ≤ b → b ≤ 6 → SuffixCheck 292 (64 / 2 ^ b) b 2 1
  small : ∀ e b, 0 < e → 3 ≤ b → 2 ^ b * (e + 1) ≤ 64 →
    SuffixCheck (2 ^ b * (e + 1)) e b 2 1

variable {p q P Q h u e a b : ℕ}

/-- Extend a suffix to a longer fair word. The old bound is still valid
for a smaller likelihood ratio and a larger allowance. -/
private theorem FairBound.restrict {c d : ℕ} {score : ℕ → ℕ}
    (cap : FairBound p q u c d (fun xs => score (suffixRounds win e xs)))
    (mono : Monotone score) (short : h ≤ u) (more : e ≤ a)
    (pos : 0 < q) (ratio : P * q ≤ p * Q) :
    FairBound P Q h c d (fun xs => score (suffixRounds win a xs)) := by
  let H := fairTotal h (fun xs => score (suffixRounds win a xs))
  let U := fairTotal u (fun xs => score (suffixRounds win e xs))
  have le : 2 ^ (u - h) * H ≤ U := fair_mono win short more mono
  have pow : 2 ^ (u - h) * 2 ^ h = (2 : ℕ) ^ u := by rw [← pow_add, Nat.sub_add_cancel short]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q * (2 ^ (u - h)) ^ 2 by positivity)
  calc
    _ = P * q * (d * (2 ^ (u - h) * H)) ^ 2 := by unfold H; ring
    _ ≤ p * Q * (d * U) ^ 2 :=
      Nat.mul_le_mul ratio (Nat.pow_le_pow_left (Nat.mul_le_mul_left d le) _)
    _ = Q * (p * (d * U) ^ 2) := by ring
    _ ≤ Q * (q * (c * 2 ^ u) ^ 2) := Nat.mul_le_mul_left Q cap
    _ = _ := by rw [← pow]; ring

theorem SuffixCheck.restrict (cap : SuffixCheck u e b p q)
    (short : h ≤ u) (more : e ≤ a) (pos : 0 < q) (ratio : P * q ≤ p * Q) :
    SuffixCheck h a b P Q := by
  obtain ⟨k, hk, risk, mean⟩ := cap
  refine ⟨k, hk, ?_, ?_⟩
  · exact FairBound.restrict (score := fun n => if b + 7 < n then 1 else 0)
      risk (by intro i j le; dsimp only; split_ifs <;> omega) short more pos ratio
  · exact FairBound.restrict (score := fun n => n - (b + k))
      mean (fun _ _ le => Nat.sub_le_sub_right le _) short more pos ratio

/-- A short suffix needs no numerical calculation. -/
theorem SuffixCheck.short (fit : h ≤ (b + 2) * (e + 1)) (p q : ℕ) :
    SuffixCheck h e b p q := by
  have low (xs : List Vote) (mem : xs ∈ words h) : suffixRounds win e xs ≤ b + 2 :=
    suffixRounds_le win xs (by rwa [mem_words.mp mem])
  refine ⟨2, le_rfl, ?_, ?_⟩ <;> unfold FairBound fairTotal
  · rw [sum_eq_zero (fun xs hx => ite_eq_right (by
      have := low xs (mem_filter.mp hx).1
      omega))]
    simp
  · rw [sum_eq_zero (fun xs hx => Nat.sub_eq_zero_of_le (low xs (mem_filter.mp hx).1))]
    simp

end SameVerdict.Words
