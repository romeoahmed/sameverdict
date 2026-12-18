module

public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Counting upper tails without replacement

`tail w l h a` counts h-subsets with at least a wins among w wins and l losses.
All identities are in natural numbers. In particular, no ratios are taken
outside the support of the hypergeometric mass.
-/

@[expose] public section

open Finset

namespace SameVerdict.Urn

/-- Number of subsets with exactly a wins. -/
def mass (w l h a : ℕ) : ℕ :=
  if a ≤ h then w.choose a * l.choose (h - a) else 0

/-- Number of subsets with at least a wins. -/
def tail (w l h a : ℕ) : ℕ := ∑ i ∈ Ico a (h + 1), mass w l h i

variable {w l h a b : ℕ}

theorem tail_zero (w l h : ℕ) : tail w l h 0 = (w + l).choose h := by
  rw [tail, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.Ico_zero_eq_range]
  apply sum_congr rfl
  intro i hi
  exact ite_eq_left (mem_range_succ_iff.mp hi)

theorem tail_empty (ha : h < a) : tail w l h a = 0 := by
  simp [tail, Ico_eq_empty_of_le (show h + 1 ≤ a from ha)]

theorem tail_split (w l h a : ℕ) :
    tail w l h a = mass w l h a + tail w l h (a + 1) := by
  by_cases ha : a ≤ h
  · exact sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le ha) _
  · rw [tail_empty (by omega), tail_empty (by omega), mass, ite_eq_right ha, add_zero]

theorem tail_anti (hab : a ≤ b) : tail w l h b ≤ tail w l h a := by
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih =>
    rw [tail_split w l h b] at ih
    exact Nat.le_trans (Nat.le_add_left _ _) ih

theorem tail_le (w l h a : ℕ) : tail w l h a ≤ (w + l).choose h := by
  rw [← tail_zero]
  exact tail_anti (Nat.zero_le _)

theorem mass_add_win (w l h a : ℕ) :
    mass (w + 1) l (h + 1) (a + 1) = mass w l h a + mass w l (h + 1) (a + 1) := by
  simp only [mass, Nat.succ_le_succ_iff, Nat.add_sub_add_right]
  split
  · rw [Nat.choose_succ_succ', add_mul]
  · simp

theorem mass_add_loss (w l h a : ℕ) :
    mass w (l + 1) (h + 1) a = mass w l h a + mass w l (h + 1) a := by
  by_cases ha : a ≤ h
  · simp only [mass, ite_eq_left ha, ite_eq_left (show a ≤ h + 1 by omega),
      show h + 1 - a = h - a + 1 by omega]
    rw [Nat.choose_succ_succ', mul_add]
  · simp [mass, ha, show h + 1 - a = 0 by omega]

/-- Split by whether the new win is selected. -/
theorem add_win (w l h a : ℕ) :
    tail (w + 1) l (h + 1) (a + 1) = tail w l h a + tail w l (h + 1) (a + 1) := by
  by_cases ha : h < a
  · simp only [tail_empty ha, tail_empty (Nat.succ_lt_succ ha), add_zero]
  have le : a ≤ h + 1 := by omega
  clear ha
  induction le using Nat.decreasingInduction with
  | self => simp only [tail_empty (by omega : h < h + 1),
      tail_empty (by omega : h + 1 < h + 1 + 1), add_zero]
  | of_succ a ha ih =>
    rw [tail_split, mass_add_win, ih, tail_split w l h a, tail_split w l (h + 1) (a + 1)]
    omega

/-- Split by whether the new loss is selected. -/
theorem add_loss (w l h a : ℕ) :
    tail w (l + 1) (h + 1) a = tail w l h a + tail w l (h + 1) a := by
  by_cases ha : h + 1 < a
  · rw [tail_empty ha, tail_empty (by omega), tail_empty ha, add_zero]
  have le : a ≤ h + 2 := by omega
  clear ha
  induction le using Nat.decreasingInduction with
  | self => rw [tail_empty (by omega), tail_empty (by omega), tail_empty (by omega), add_zero]
  | of_succ a ha ih =>
    rw [tail_split, mass_add_loss, ih, tail_split w l h a, tail_split w l (h + 1) a]
    omega

theorem tail_of_too_few_wins (few : w < a) : tail w l h a = 0 := by
  apply sum_eq_zero
  intro i hi
  have : w < i := Nat.lt_of_lt_of_le few (mem_Ico.mp hi).1
  simp [mass, Nat.choose_eq_zero_of_lt this]

private theorem choose_step (w a : ℕ) :
    (a + 1) * w.choose (a + 1) + a * w.choose a = w * w.choose a := by
  by_cases fit : a ≤ w
  · rw [Nat.mul_comm, Nat.choose_succ_right_eq, Nat.mul_comm (w.choose a),
      ← Nat.add_mul, Nat.sub_add_cancel fit]
  · rw [Nat.choose_eq_zero_of_lt (by omega : w < a + 1),
      Nat.choose_eq_zero_of_lt (by omega : w < a)]
    simp

theorem extend_win (w l h a : ℕ) :
    (a + 1) * mass w l (h + 1) (a + 1) + a * mass w l h a = w * mass w l h a := by
  simp only [mass, Nat.succ_le_succ_iff, Nat.add_sub_add_right]
  split
  · simpa only [Nat.add_mul, Nat.mul_assoc] using
      congrArg (· * l.choose (h - a)) (choose_step w a)
  · simp

private theorem extend_loss (w l h a : ℕ) :
    (h + 1) * mass w l (h + 1) a + h * mass w l h a =
      a * mass w l (h + 1) a + (l + a) * mass w l h a := by
  by_cases le : a ≤ h
  · simp only [mass, ite_eq_left le, ite_eq_left (by omega : a ≤ h + 1),
      show h + 1 - a = h - a + 1 by omega]
    have eq := congrArg (fun z => w.choose a * z) (choose_step l (h - a))
    have sum : h = (h - a) + a := by omega
    generalize h - a = b at *
    rw [sum] at *
    ring_nf at eq ⊢
    omega
  · by_cases top : a = h + 1
    · simp [mass, top]
    · simp [mass, le, show ¬a ≤ h + 1 by omega]

/-- Mark a selected item and delete it. The only boundary correction counts
wins removed from panels with exactly a wins. -/
theorem extend (w l h a : ℕ) :
    (h + 1) * tail w l (h + 1) a + h * tail w l h a =
      (w + l) * tail w l h a + a * mass w l (h + 1) a := by
  by_cases ha : h + 1 < a
  · simp [tail_empty ha, tail_empty (by omega : h < a), mass, Nat.not_le.mpr ha]
  have le : a ≤ h + 2 := by omega
  clear ha
  induction le using Nat.decreasingInduction with
  | self =>
    simp [tail_empty (by omega : h < h + 2), tail_empty (by omega : h + 1 < h + 2),
      mass, show ¬h + 2 ≤ h + 1 by omega]
  | of_succ a _ ih =>
    have win := extend_win w l h a
    have loss := extend_loss w l h a
    rw [tail_split w l (h + 1) a, tail_split w l h a]
    ring_nf at win loss ih ⊢
    omega

/-- Delete an item while retaining at least a wins. -/
theorem delete (w l h a : ℕ) :
    (h + 1) * tail w l (h + 1) (a + 1) + (h + 1 - a) * mass w l (h + 1) a +
      h * tail w l h a = (w + l) * tail w l h a := by
  by_cases le : a ≤ h + 1
  · have ex := extend w l h a
    rw [tail_split w l (h + 1) a] at ex
    have eq := congrArg (· * mass w l (h + 1) a) (Nat.sub_add_cancel le)
    ring_nf at ex eq ⊢
    omega
  · have := Nat.lt_of_not_ge le
    simp [tail_empty (by omega : h + 1 < a + 1), tail_empty (by omega : h < a),
      Nat.sub_eq_zero_of_le (by omega : h + 1 ≤ a)]

/-- Insert a loss and draw one more item. -/
theorem draw_loss (w l h a : ℕ) :
    (h + 1) * tail w (l + 1) (h + 1) a =
      (w + l + 1) * tail w l h a + a * mass w l (h + 1) a := by
  rw [add_loss]
  have ex := extend w l h a
  ring_nf at ex ⊢
  omega

/-- Insert a win and raise both the draw size and threshold by one. -/
theorem draw_win (w l h a : ℕ) :
    (h + 1) * tail (w + 1) l (h + 1) (a + 1) + (h + 1 - a) * mass w l (h + 1) a =
      (w + l + 1) * tail w l h a := by
  rw [add_win]
  have ex := delete w l h a
  ring_nf at ex ⊢
  omega

/-- Add a loss without changing the draw size. -/
theorem insert_loss (fit : h ≤ w + l + 1) (a : ℕ) :
    (w + l + 1 - h) * tail w (l + 1) h a + a * mass w l h a =
      (w + l + 1) * tail w l h a := by
  cases h with
  | zero =>
    cases a with
    | zero => simp [tail_zero]
    | succ a => simp [tail_empty (Nat.zero_lt_succ a), mass]
  | succ h =>
    rw [add_loss]
    have ex := extend w l h a
    have sub := Nat.sub_add_cancel fit
    have eq := congrArg (· * (tail w l h a + tail w l (h + 1) a)) sub
    ring_nf at ex eq ⊢
    omega

/-- Add a win without changing the draw size. -/
theorem insert_win (fit : h ≤ w + l + 1) (a : ℕ) :
    (w + l + 1 - h) * tail (w + 1) l h (a + 1) =
      (w + l + 1) * tail w l h (a + 1) + (h - a) * mass w l h a := by
  cases h with
  | zero => simp [tail_empty (Nat.zero_lt_succ a)]
  | succ h =>
    rw [add_win]
    have ex := delete w l h a
    have sub := Nat.sub_add_cancel fit
    have eq := congrArg (· * (tail w l h a + tail w l (h + 1) (a + 1))) sub
    ring_nf at ex eq ⊢
    omega

private theorem boundary (w l h a : ℕ) :
    (w + 1) * ((h - a) * mass w l h a) =
      (l + 1 - (h - a)) * ((a + 1) * mass (w + 1) l h (a + 1)) := by
  by_cases ha : a < h
  · let b := h - (a + 1)
    have hb : h - a = b + 1 := by omega
    simp only [mass, ite_eq_left (Nat.le_of_lt ha), ite_eq_left (show a + 1 ≤ h from ha), hb,
      Nat.add_sub_add_right]
    calc
      _ = ((w + 1) * w.choose a) * (l.choose (b + 1) * (b + 1)) := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq w a, Nat.choose_succ_right_eq l b]; ring
  · simp [Nat.sub_eq_zero_of_le (by omega : h ≤ a), mass, show ¬a + 1 ≤ h by omega]

private theorem eliminate {A B C D E F G H x y z v u : ℕ}
    (win : A * y = B * x + v) (loss : C * z + u = D * y)
    (edge : E * v = F * u) (coeff : D * F + G = E * A + H) :
    E * (C * A * z) + G * u = E * (D * B * x) + H * u := by
  have left := congrArg (E * A * ·) loss
  have right := congrArg (E * D * ·) win
  have term := congrArg (D * ·) edge
  have diff := congrArg (· * u) coeff
  ring_nf at left right term diff ⊢
  omega

/-- Add a win and a loss at fixed excess `k`. Cross-multiply the tails
to avoid dividing by a vanishing boundary mass. The two coefficients of
`a * mass` give the sign of the change, affine in the loss count `r`. -/
theorem pair_drift {r k : ℕ} (fit : h ≤ r + k + r) (high : h + k < 2 * a) :
    let w := r + k
    let n := w + r
    let edge := a * mass (w + 1) r h a
    (w + 1) * ((n + 2 - h) * (n + 1 - h) * tail (w + 1) (r + 1) h a) +
        ((r + 1) * (h + 1 + 2 * k) + k * k) * edge =
      (w + 1) * ((n + 2) * (n + 1) * tail w r h a) +
        ((2 * (r + 1) + k) * a) * edge := by
  obtain _ | a := a
  · omega
  by_cases le : a < h
  · let w := r + k
    let n := w + r
    have win := insert_win (w := w) (l := r) (h := h) (by omega) a
    have loss := insert_loss (w := w + 1) (l := r) (h := h) (by omega) (a + 1)
    rw [show w + 1 + r + 1 = n + 2 by omega] at loss
    have coeff :
        (n + 2) * (r + 1 - (h - a)) + ((r + 1) * (h + 1 + 2 * k) + k * k) =
        (w + 1) * (n + 1 - h) + (2 * (r + 1) + k) * (a + 1) := by
      have p := congrArg ((n + 2) * ·)
        (show r + 1 - (h - a) + h = r + 1 + a by omega)
      have q := congrArg ((w + 1) * ·) (Nat.sub_add_cancel (by omega : h ≤ n + 1))
      unfold n w at *
      ring_nf at p q ⊢
      omega
    exact eliminate win loss (boundary w r h a) coeff
  · simp [tail_empty (by omega : h < a + 1), mass, show ¬a + 1 ≤ h by omega]

end SameVerdict.Urn
