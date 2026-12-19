module

public import SameVerdict.Counting.Packed
public import SameVerdict.Sign.Sampling

/-!
# Exact counts for kernel evaluation

Use the coefficients of a single product for isolated hypergeometric
tails. For a whole panel, move between neighboring tails with one
boundary mass per row.
-/

@[expose] public section

namespace SameVerdict

open Finset

namespace Urn

open Words Words.Packed Vote

/-- Evaluate the hypergeometric tail at a radix larger than all subset counts.
The first factor selects losses and the second selects at least `a` wins. -/
def tailCount (w l h a : ℕ) :=
  let bits := w + l + 2
  let v := (2 ^ bits + 1) ^ w
  digit bits ((2 ^ bits + 1) ^ l * (v - v % (1 <<< (bits * a)))) h

private theorem fits {n bits : ℕ} (room : n + 2 ≤ bits) {f : List Vote → ℕ}
    (le : ∀ xs, f xs ≤ 1) : Fits bits n f := by
  have tot : fairTotal n f ≤ fairTotal n (fun _ => 1) :=
    sum_le_sum fun xs _ => le xs
  rw [fairTotal_one] at tot
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) room
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 from rfl] at cap
  have := Nat.two_pow_pos n
  unfold Fits
  omega

theorem tailCount_eq (w l h a : ℕ) : tailCount w l h a = tail w l h a := by
  let b := w + l + 2
  let f (xs : List Vote) := if a ≤ xs.count win then 1 else 0
  have fit : Fits b w (fun _ => 1) := fits (by unfold b; omega) (fun _ => le_rfl)
  have top : (2 ^ b + 1) ^ w - (2 ^ b + 1) ^ w % (1 <<< (b * a)) = pack b w f := by
    have one := const b w 1
    rw [mul_one] at one
    rw [← one, trunc fit]
    apply Nat.sub_eq_of_eq_add
    rw [← Packed.add]
    apply Packed.congr
    intro xs _
    unfold f
    split_ifs <;> omega
  have room : Fits b (l + w) (fun xs => f (xs.drop l)) :=
    fits (by unfold b; omega) fun _ => by unfold f; split <;> decide
  have coeff (x : ℕ) : binaryTotal win w x f = if a ≤ x then w.choose x else 0 := by
    rw [binaryTotal_count (by decide : win ≠ tie) w x (fun i => if a ≤ i then 1 else 0)]
    split <;> simp
  dsimp only [tailCount]
  rw [top, ← Packed.drop, digit_pack room,
    binaryTotal_drop (by decide : win ≠ tie) l w h f, tail]
  simp only [coeff]
  apply sum_congr_of_eq_on_inter
  · intro x _ hx
    rw [mem_Ico] at hx
    split_ifs <;> omega
  · intro x _ hx
    rw [mem_range] at hx
    simp [mass, Nat.choose_eq_zero_of_lt (by omega : w < x)]
  · intro x _ hx
    rw [mem_Ico] at hx
    simp [mass, hx.1, Nat.le_of_lt_succ hx.2, mul_comm]

end Urn

namespace Cutoff

variable (c : Cutoff)

namespace panelCount

/-- Update the approving count when one more non-tie is drawn.
The cutoff stays fixed or moves up one win. -/
def step (w l h t : ℕ) :=
  let a := c.atCount h
  let term := if a ≤ h + 1 then Nat.fast_choose w a * Nat.fast_choose l (h + 1 - a) else 0
  let v := (w + l) * t
  let x := if c.atCount (h + 1) = a then v + a * term else v - (h + 1 - a) * term
  (x - h * t) / (h + 1)

private theorem step_eq (w l h : ℕ) :
    step c w l h (Urn.tail w l h (c.atCount h)) =
      Urn.tail w l (h + 1) (c.atCount (h + 1)) := by
  simp only [step, ← Nat.choose_eq_fast_choose]
  rw [← Urn.mass]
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
    (v, v * Nat.fast_choose z m)
  | h + 1 =>
    let (t, s) := rows m w z l h
    let v := step c w l h t
    (v, s + v * Nat.fast_choose z (m - (h + 1)))

private theorem rows_eq (m w z l h : ℕ) :
    rows c m w z l h = (Urn.tail w l h (c.atCount h),
      ∑ i ∈ range (h + 1), Urn.tail w l i (c.atCount i) * z.choose (m - i)) := by
  induction h with
  | zero =>
    by_cases h : c.atCount 0 = 0
    · simp [rows, ← Nat.choose_eq_fast_choose, h, Urn.tail_zero]
    · simp [rows, h, Urn.tail_empty (show 0 < c.atCount 0 by omega)]
  | succ h ih =>
    rw [rows, sum_range_succ, ih]
    simp only [step_eq, ← Nat.choose_eq_fast_choose]

end panelCount

/-- Evaluate the whole sum in one pass over the non-tie counts. -/
def panelCount (m w z l : ℕ) := (panelCount.rows c m w z l m).2

theorem panelCount_eq (m w z l : ℕ) : c.panelCount m w z l = c.approvals m w z l := by
  rw [panelCount, panelCount.rows_eq, approvals]

end Cutoff

end SameVerdict
