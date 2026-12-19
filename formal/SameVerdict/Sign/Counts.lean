module

public import SameVerdict.Sign.Sampling

/-!
# Counting approvals in a single pass

The cutoff rises by zero or one. Each step updates a hypergeometric
tail using one boundary mass and adds the contribution of the new row.
-/

@[expose] public section

namespace SameVerdict.Cutoff

open Finset

variable (c : Cutoff)

namespace panelCount

/-- Update the approving count when one more non-tie is drawn.
The cutoff stays fixed or moves up one win. -/
def step (w l h t : ℕ) :=
  let a := c.atCount h
  let term := Urn.mass w l (h + 1) a
  let v := (w + l) * t
  let x := if c.atCount (h + 1) = a then v + a * term else v - (h + 1 - a) * term
  (x - h * t) / (h + 1)

private theorem step_eq (w l h : ℕ) :
    step c w l h (Urn.tail w l h (c.atCount h)) =
      Urn.tail w l (h + 1) (c.atCount (h + 1)) := by
  simp only [step]
  apply Nat.div_eq_of_eq_mul_right (by omega)
  split
  · rename_i eq
    rw [eq]
    exact Nat.sub_eq_of_eq_add (Urn.extend w l h _).symm
  · have step : c.atCount (h + 1) = c.atCount h + 1 := by have := c.slope h; omega
    rw [step]
    have := Urn.delete w l h (c.atCount h)
    omega

/-- Tail on row `h` and total approvals through row `h`, with ties included. -/
def rows (m w z l : ℕ) : ℕ → ℕ × ℕ
  | 0 =>
    let v := if c.atCount 0 = 0 then 1 else 0
    (v, v * z.choose m)
  | h + 1 =>
    let (t, s) := rows m w z l h
    let v := step c w l h t
    (v, s + v * z.choose (m - (h + 1)))

private theorem rows_eq (m w z l h : ℕ) :
    rows c m w z l h = (Urn.tail w l h (c.atCount h),
      ∑ i ∈ range (h + 1), Urn.tail w l i (c.atCount i) * z.choose (m - i)) := by
  induction h with
  | zero =>
    by_cases h : c.atCount 0 = 0
    · simp [rows, h, Urn.tail_zero]
    · simp [rows, h, Urn.tail_empty (show 0 < c.atCount 0 by omega)]
  | succ h ih =>
    rw [rows, sum_range_succ, ih]
    simp only [step_eq]

end panelCount

/-- Evaluate the whole sum in one pass over the non-tie counts. -/
def panelCount (m w z l : ℕ) := (panelCount.rows c m w z l m).2

theorem panelCount_eq (m w z l : ℕ) : c.panelCount m w z l = c.approvals m w z l := by
  rw [panelCount, panelCount.rows_eq, approvals]

end SameVerdict.Cutoff
