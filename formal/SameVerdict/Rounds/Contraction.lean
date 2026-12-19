module

public import SameVerdict.Rounds.Layers

/-!
# Deterministic envelopes for adaptive rounds

Control one deterministic length at each stage. A step with `t` stages left
gets exponent `z + t`. The geometric loss of probability stays bounded
independently of the number of rounds. The same induction covers
both orientations of the residual inequality and the finite majority bound.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Finset Real

/-- Total probability factor from testing one suffix per step with
successive exponents `z, z + 1, …`. -/
def envelopeFactor := 2 / (1 - exp (-1))

theorem envelopeFactor_bounds : 1 ≤ envelopeFactor ∧ envelopeFactor ≤ 4 := by
  have pos : 0 < 1 - exp (-1) := by linarith [exp_neg_one_le_half]
  rw [envelopeFactor, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith [exp_pos (-1), exp_neg_one_le_half]

private theorem envelopeFactor_step (z : ℝ) :
    envelopeFactor * exp (-(z + 1)) + 2 * exp (-z) = envelopeFactor * exp (-z) := by
  have pos : 0 < 1 - exp (-1) := by linarith [exp_neg_one_le_half]
  rw [neg_add, exp_add, envelopeFactor]
  field_simp
  ring

/-- Spend one level of the error budget. The exceptional set from the
previous level can be arbitrary, including orders with no next round. -/
theorem envelope_step {Ω : Type} {s : Finset Ω} {z : ℝ} {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q]
    (prior : (#{x ∈ s | P x} : ℝ) ≤ s.card * (envelopeFactor * exp (-(z + 1))))
    (step : ∀ bad ⊆ s, (∀ x ∈ bad, ¬ P x ∧ Q x) →
      (bad.card : ℝ) ≤ s.card * (2 * exp (-z))) :
    (#{x ∈ s | Q x} : ℝ) ≤ s.card * (envelopeFactor * exp (-z)) := by
  classical
  let late := {x ∈ s | P x}
  let bad := {x ∈ s | Q x}
  have rare := step (bad \ late) (sdiff_subset.trans (filter_subset _ _)) fun x hx => by
    obtain ⟨h, no⟩ := mem_sdiff.mp hx
    obtain ⟨mem, high⟩ := mem_filter.mp h
    exact ⟨fun h => no (mem_filter.mpr ⟨mem, h⟩), high⟩
  have total : bad.card ≤ late.card + (bad \ late).card :=
    (card_le_card (show bad ⊆ late ∪ (bad \ late) from by grind)).trans (card_union_le ..)
  refine (Nat.cast_le.mpr total).trans ?_
  rw [Nat.cast_add]
  apply (add_le_add prior rare).trans_eq
  rw [← mul_add, envelopeFactor_step]

/-- Control a family of failure events at a prescribed round. Each step
tests the original sample space, regardless of what happened earlier. -/
theorem envelope_tail {Ω : Type} (s : Finset Ω) (P : ℕ → ℕ → Ω → Prop)
    [∀ i t, DecidablePred (P i t)] (z : ℝ) {k r : ℕ}
    (start : ∀ t x, x ∈ s → ¬P k t x)
    (step : ∀ i ≥ k, ∀ t : ℕ, ∀ bad ⊆ s,
      (∀ x ∈ bad, ¬P i (t + 1) x ∧ P (i + 1) t x) →
      (bad.card : ℝ) ≤ s.card * (2 * exp (-(z + t))))
    (hr : k ≤ r) (t : ℕ) :
    (#{x ∈ s | P r t x} : ℝ) ≤ s.card * (envelopeFactor * exp (-(z + t))) := by
  induction r, hr using Nat.le_induction generalizing t with
  | base =>
    rw [filter_eq_empty_iff.mpr (start t), card_empty, Nat.cast_zero]
    have := zero_lt_one.trans_le envelopeFactor_bounds.1
    positivity
  | succ i hi ih =>
    have prior := ih (t + 1)
    rw [Nat.cast_add_one, ← add_assoc] at prior
    exact envelope_step prior (step i hi t)

variable {a u v b z : ℝ}

/-- Linearize a one-step upper bound at the square-root scale. -/
theorem sqrt_step (ha : 0 < a) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (step : v ≤ a ^ 2 * u + b * √u) : √v ≤ a * √u + b / (2 * a) := by
  apply (sqrt_le_left (by positivity)).mpr
  rw [add_sq, mul_pow, sq_sqrt hu, show 2 * (a * √u) * (b / (2 * a)) = b * √u by field_simp]
  exact step.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- In reverse the first-order error is at most twice as large. -/
theorem sqrt_step_rev (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (step : a ^ 2 * u ≤ v + b * √u) : a * √u ≤ √v + b / a := by
  rcases le_or_gt (a * √u) (√v) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have eq : (a * √u) ^ 2 = a ^ 2 * u := by rw [mul_pow, sq_sqrt hu]
  apply le_of_mul_le_mul_right _ ((sqrt_nonneg _).trans_lt h)
  have le := mul_le_mul_of_nonneg_left h.le (sqrt_nonneg v)
  rw [mul_self_sqrt hv] at le
  rw [add_mul, show b / a * (a * √u) = b * √u by field_simp]
  linarith only [eq, le, step]

/-- Fixed radius for a contraction with additive error `b + √(z/2)`. -/
def contractionRadius (a b z : ℝ) := (b + √((z + a / (1 - a)) / 2)) / (1 - a)

theorem contractionRadius_nonneg (lt : a < 1) (hb : 0 ≤ b) (z : ℝ) : 0 ≤ contractionRadius a b z :=
  div_nonneg (by positivity) (sub_nonneg.mpr lt.le)

/-- The geometric average of the shifted exponents is `z + a/(1-a)`.
Concavity of square root gives the entire estimate in one step. -/
theorem contractionRadius_step (ha : 0 ≤ a) (lt : a < 1) (b : ℝ) (hz : 0 ≤ z) :
    a * contractionRadius a b (z + 1) + b + √(z / 2) ≤ contractionRadius a b z := by
  have pos := sub_pos.mpr lt
  let x := √((z + 1 + a / (1 - a)) / 2)
  let y := √(z / 2)
  have jensen : a * x + (1 - a) * y ≤ √((z + a / (1 - a)) / 2) := by
    apply le_sqrt_of_sq_le
    have hx : x ^ 2 = (z + 1 + a / (1 - a)) / 2 := sq_sqrt (by positivity)
    have hy : y ^ 2 = z / 2 := sq_sqrt (by positivity)
    linarith only [mul_nonneg (mul_nonneg ha pos.le) (sq_nonneg (x - y)),
      congrArg (a * ·) hx, congrArg ((1 - a) * ·) hy, div_mul_cancel₀ a pos.ne']
  change a * ((b + x) / (1 - a)) + b + y ≤ _
  rw [contractionRadius, le_div_iff₀ pos]
  linarith only [jensen, congrArg (a * ·) (div_mul_cancel₀ (b + x) pos.ne')]

end SameVerdict
