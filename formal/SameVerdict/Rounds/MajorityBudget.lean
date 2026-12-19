module

public import SameVerdict.Rounds.Budget

import Mathlib.Tactic.Inclusion.Core.Elab
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Core.Init
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses

/-!
# Seven rounds on 1,000,001 votes

Specialize the two threshold tests to an odd majority. Only closed
real inequalities are delegated to interval arithmetic.
-/

public section

namespace SameVerdict.Cutoff

open Finset Real Vote

variable (c : Cutoff) (majority : c.atCount 1000001 = 500001)

include majority

private theorem million_rate :
    0 < c.minimum 1000001 ∧ c.rate 1000001 = 1 / 2 := by
  rw [rate, minimum_eq, majority]
  norm_num

/-- At least 99% coverage at every binary tally has a least allowance.
One critical tally suffices to exclude all allowances below 3309. -/
theorem million_budget :
    ∃ b : ℕ, b ∈ Set.Icc 3309 4386 ∧ ∀ e, b ≤ e ↔
      c.MeetsDeadline {x ∈ panels 1000001 | x.val.count tie = 0} 7 e (1 / 100) := by
  obtain ⟨pos, half⟩ := c.million_rate majority
  -- Keep the panel size symbolic while counting orders.
  generalize size : 1000001 = n at pos half ⊢
  obtain ⟨x, hx⟩ := c.critical_nonempty n
  have crit := (c.mem_criticalSet x).mp hx
  have late : envelopeFactor * exp (-5.76) ≤ 1 / 100 := by
    unfold envelopeFactor
    dyadic_interval +kernel [prec := 24]
  have early : envelopeFactor * exp (-1.17) < 1 - 1 / 100 := by
    unfold envelopeFactor
    dyadic_interval +kernel [prec := 24]
  obtain ⟨b, least, tests⟩ := c.budget_bracket (s := {y ∈ panels n | y.val.count tie = 0})
    (r := 7) pos (by decide) (by simp : (0 : ℝ) ∈ Set.Icc 0 1) le_rfl
    (fun _ hy => c.binary_regular (mem_filter.mp hy).2) (mem_filter.mpr ⟨mem_panels x, crit.1⟩)
    crit (by norm_num) (by norm_num) late early
  refine ⟨b, ⟨(tests 3308).2 ?_, (tests 4386).1 ?_⟩, least⟩
  · simp only [pendingThreshold, residualCenter, lowerError, contractionRadius, shift, ratio, half]
    rw [← size]
    dyadic_interval +kernel [prec := 24]
  · simp only [finishThreshold, residualCenter, upperError, contractionRadius, shift, ratio, half]
    rw [← size]
    dyadic_interval +kernel [prec := 24]

open scoped Classical in
/-- The exception bound is simultaneous over the entire allowance interval.
On all other central orders, every one of these allowances takes exactly seven rounds. -/
theorem million_window :
    (#{x ∈ c.criticalSet 1000001 | ∃ e ∈ Set.Icc 4995 5280, c.rounds x e ≠ 7} : ℝ) <
      #(c.criticalSet 1000001) * (3 / 10 ^ 17 : ℝ) := by
  obtain ⟨pos, half⟩ := c.million_rate majority
  have early : c.pendingThreshold 1000001 5280 40 <
      c.residualCenter 1000001 6 (c.shift 1000001 5281) := by
    simp only [pendingThreshold, residualCenter, lowerError, contractionRadius, shift, ratio, half]
    dyadic_interval +kernel [prec := 24]
  have late : c.residualCenter 1000001 7 (c.shift 1000001 4995) <
      c.finishThreshold 1000001 4995 0 40 := by
    simp only [finishThreshold, residualCenter, upperError, contractionRadius, shift, ratio, half]
    dyadic_interval +kernel [prec := 24]
  have risk : 2 * envelopeFactor * exp (-40) < 3 / 10 ^ 17 := by
    unfold envelopeFactor
    dyadic_interval +kernel [prec := 70]
  generalize size : 1000001 = n at pos early late ⊢
  have bound := c.critical_window (k := 7) (f := 5280) pos (c.critical_closed _)
    (fun x hx => (c.mem_criticalSet x).mp hx) (by norm_num) (Or.inr early) late
  have mass : 0 < (#(c.criticalSet n) : ℝ) := by
    exact_mod_cast card_pos.mpr (c.critical_nonempty _)
  simpa only [ne_iff_lt_or_gt] using
    bound.trans_lt (mul_lt_mul_of_pos_left risk mass)

/-- One order in the same critical histogram needs 100 rounds at 5000,
and meets the seven-round deadline exactly from 71428 onwards. -/
theorem million_hard :
    ∃ x ∈ c.criticalSet 1000001, c.rounds x 5000 = 100 ∧
      ∀ e, c.rounds x e ≤ 7 ↔ 71428 ≤ e := by
  have pos := (c.million_rate majority).1
  have d : c.minimum 1000001 = 500001 := by rw [minimum_eq, majority]; decide
  generalize size : 1000001 = n at pos d ⊢
  obtain ⟨x, hx, hard⟩ := c.critical_hard pos
  have limit (e r : ℕ) : c.rounds x e ≤ r ↔ 500001 ≤ r * (e + 1) := by
    rw [hard, Schedule.unit_reaches pos (c.minimum_le_size _) le_rfl, d]
    rw [show n + 1 - 500001 = 500001 by omega]
  refine ⟨x, hx, ?_, fun e => by rw [limit]; omega⟩
  have upper := (limit 5000 100).mpr (by decide)
  have lower := mt (limit 5000 99).mp (by decide)
  omega

end SameVerdict.Cutoff
