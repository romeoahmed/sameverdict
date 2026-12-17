module

public import SameVerdict.Sign.Test

/-!
# Moving the draw and population together

Increasing the number of non-ties by two adds one win and one loss to
the largest balanced urn. At fixed distance from the center the change in
the tail is a single boundary term. Controlling that term by the atom in
the new urn gives a finite bound on the motion of a critical value.
-/

@[expose] public section

namespace SameVerdict.Urn

variable {r a h : ℕ}

private theorem mark_loss (r a h : ℕ) :
    (h + 2 - a) * mass r (r + 1) (h + 2) a = (r + 1) * mass r r (h + 1) a := by
  by_cases le : a ≤ h + 1
  · simp only [mass, ite_eq_left le, ite_eq_left (by omega : a ≤ h + 2),
      show h + 2 - a = h + 1 - a + 1 by omega]
    rw [← mul_assoc, mul_comm (h + 1 - a + 1), mul_assoc, mul_comm (h + 1 - a + 1),
      ← Nat.add_one_mul_choose_eq]
    ring
  · simp [mass, le, show h + 2 - a = 0 by omega]

/-- Exact same-parity comparison, with the distance from the center held fixed. -/
theorem shift (r : ℕ) (high : h < 2 * a) :
    (h + 2) * (h + 1) * tail (r + 1) (r + 1) (h + 2) (a + 1) =
      (r + r + 2) * (r + r + 1) * tail r r h a +
        (2 * a - h - 1) * ((r + 1) * mass r r (h + 1) a) := by
  have loss := draw_loss r r h a
  have win := draw_win r (r + 1) (h + 1) a
  rw [show r + (r + 1) + 1 = r + r + 2 by omega, mark_loss] at win
  have diff : 2 * a = h + 1 + (2 * a - h - 1) := by omega
  have eq := congrArg (· * ((r + 1) * mass r r (h + 1) a)) diff
  have left := congrArg ((h + 1) * ·) win
  have right := congrArg ((r + r + 2) * ·) loss
  ring_nf at eq left right ⊢
  omega

theorem shift_total (r h : ℕ) :
    (h + 2) * (h + 1) * (r + 1 + (r + 1)).choose (h + 2) =
      (r + r + 2) * (r + r + 1) * (r + r).choose h := by
  rw [show r + 1 + (r + 1) = r + r + 1 + 1 by omega,
    mul_assoc (r + r + 2), Nat.add_one_mul_choose_eq]
  calc
    _ = ((r + r + 1 + 1).choose (h + 2) * (h + 2)) * (h + 1) := by ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring

theorem shift_boundary (r h a : ℕ) :
    (r + 1) * mass r r (h + 1) a ≤ (h + 2) * mass (r + 1) (r + 1) (h + 2) (a + 1) := by
  by_cases le : a ≤ h + 1
  · simp only [mass, Nat.succ_le_succ_iff, ite_eq_left le,
      show h + 2 - (a + 1) = h + 1 - a by omega]
    rw [← mul_assoc, Nat.add_one_mul_choose_eq]
    calc
      _ = (a + 1) * ((r + 1).choose (a + 1) * r.choose (h + 1 - a)) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  · simp [mass, le]

/-- The normalized mass of the shifted boundary decreases by a factor no
worse than (h+1)/(h+2). The count form includes points off the support. -/
theorem shift_mass (r h a : ℕ) :
    (r + r + 2) * (r + r + 1) * mass r r h a ≤
      (h + 2) ^ 2 * mass (r + 1) (r + 1) (h + 2) (a + 1) := by
  by_cases le : a ≤ h
  · simp only [mass, ite_eq_left le, ite_eq_left (by omega : a + 1 ≤ h + 2),
      show h + 2 - (a + 1) = h - a + 1 by omega]
    have am : 4 * ((a + 1) * (h - a + 1)) ≤ (h + 2) ^ 2 := by
      rw [show h + 2 = (a + 1) + (h - a + 1) by omega]
      rw [← mul_assoc]
      exact four_mul_le_sq_add _ _
    calc
      _ ≤ 4 * (r + 1) ^ 2 * (r.choose a * r.choose (h - a)) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4 * (((r + 1) * r.choose a) * ((r + 1) * r.choose (h - a))) := by ring
      _ = 4 * ((a + 1) * (h - a + 1)) *
          ((r + 1).choose (a + 1) * (r + 1).choose (h - a + 1)) := by
        rw [Nat.add_one_mul_choose_eq, Nat.add_one_mul_choose_eq]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ am
  · simp [mass, le]

end SameVerdict.Urn

namespace SameVerdict.Level

open Urn

variable (α : Level) {r h a k u : ℕ}

/-- The drift across k shifts in units of the *last* boundary atom.
The coefficient L is fixed at the initial draw size. -/
private theorem drift_step {L : ℕ} (scale : L ≤ (h + 1) ^ 2) (high : h < 2 * a)
    (bound : L * (α.den * tail r r h a) ≤ L * (α.num * (r + r).choose h) +
      k * (2 * a - h - 1) * (h + 1) * (α.den * mass r r h a)) :
    L * (α.den * tail (r + 1) (r + 1) (h + 2) (a + 1)) ≤
      L * (α.num * (r + 1 + (r + 1)).choose (h + 2)) +
      (k + 1) * (2 * a - h - 1) * (h + 3) * (α.den * mass (r + 1) (r + 1) (h + 2) (a + 1)) := by
  let X := (h + 2) * (h + 1)
  let Y := (r + r + 2) * (r + r + 1)
  let M := mass (r + 1) (r + 1) (h + 2) (a + 1)
  let D := 2 * a - h - 1
  have old : (h + 1) * (Y * mass r r h a) ≤ X * (h + 3) * M := calc
    _ ≤ (h + 1) * ((h + 2) ^ 2 * M) := Nat.mul_le_mul_left _ (shift_mass _ _ _)
    _ = X * (h + 2) * M := by unfold X; ring
    _ ≤ _ := by gcongr; omega
  have fresh : L * ((r + 1) * mass r r (h + 1) a) ≤ X * (h + 3) * M := calc
    _ ≤ (h + 1) ^ 2 * ((h + 2) * M) := Nat.mul_le_mul scale (shift_boundary _ _ _)
    _ = X * (h + 1) * M := by unfold X; ring
    _ ≤ _ := by gcongr; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X by unfold X; positivity)
  have inc := Nat.add_le_add (Nat.mul_le_mul_left (k * D * α.den) old)
    (Nat.mul_le_mul_left (D * α.den) fresh)
  have step := shift r high
  have total := shift_total r h
  change X * _ = Y * _ + D * _ at step
  change X * _ = Y * _ at total
  change X * (L * (α.den * _)) ≤ X * (L * (α.num * _) + (k + 1) * D * (h + 3) * (α.den * M))
  calc
    _ = L * (α.den * (X * tail (r + 1) (r + 1) (h + 2) (a + 1))) := by ring
    _ ≤ L * (α.num * (X * (r + 1 + (r + 1)).choose (h + 2))) +
          (k + 1) * D * α.den * (X * (h + 3) * M) := by
      rw [step, total]
      change L * _ ≤ L * _ + k * D * (h + 1) * _ at bound
      linarith only [inc, Nat.mul_le_mul_left Y bound]
    _ = _ := by ring

private theorem drift_bound (high : h < 2 * a) (pass : α.Pass r r h a) (k : ℕ) :
    let i := h + 2 * k
    let j := a + k
    let s := r + k
    (h + 1) ^ 2 * (α.den * tail s s i j) ≤ (h + 1) ^ 2 * (α.num * (s + s).choose i) +
      k * (2 * a - h - 1) * (i + 1) * (α.den * mass s s i j) := by
  induction k with
  | zero => simpa [Pass] using pass
  | succ k ih =>
    dsimp only at ih ⊢
    have same : 2 * a - h - 1 = 2 * (a + k) - (h + 2 * k) - 1 := by omega
    rw [same] at ih ⊢
    rw [show h + 2 * (k + 1) = h + 2 * k + 2 by omega]
    exact α.drift_step (h := h + 2 * k) (a := a + k) (r := r + k)
      (Nat.pow_le_pow_left (by omega) 2) (by omega) ih

/-- A short block of 2k extra draws can increase the centered cutoff by
at most one atom. -/
theorem short (high : h < 2 * a) (pass : α.Pass r r h a)
    (small : 2 * k * (2 * a - h) ≤ h + 1) :
    α.Pass (r + k) (r + k) (h + 2 * k) (a + k + 1) := by
  have bound := α.drift_bound high pass k
  dsimp only at bound
  have few : 2 * k ≤ h + 1 := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * a - h)).trans small
  have coeff : k * (2 * a - h - 1) * (h + 2 * k + 1) ≤ (h + 1) ^ 2 := calc
    _ ≤ k * (2 * a - h) * (2 * (h + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = 2 * k * (2 * a - h) * (h + 1) := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ small
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (h + 1) ^ 2 by positivity)
  rw [tail_split] at bound
  linarith only [bound, Nat.mul_le_mul_right
    (α.den * mass (r + k) (r + k) (h + 2 * k) (a + k)) coeff]

/-- The centered critical value is nondecreasing within each parity. -/
theorem critical_shift (u h : ℕ) : α.critical u h + 1 ≤ α.critical u (h + 2) := by
  have ⟨high, pass⟩ := α.valid_iff.mp (α.critical_valid u (h + 2))
  generalize α.critical u (h + 2) = a at *
  obtain _ | a := a
  · omega
  rw [Nat.succ_le_succ_iff, critical_le_iff, valid_iff]
  have ht : h < 2 * a := by omega
  let r := (h + u) / 2
  rw [show (h + 2 + u) / 2 = r + 1 by omega, Pass] at pass
  refine ⟨ht, ?_⟩
  change α.den * tail r r h a ≤ α.num * (r + r).choose h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (r + r + 2) * (r + r + 1) by positivity)
  calc
    _ = α.den * ((r + r + 2) * (r + r + 1) * tail r r h a) := by ring
    _ ≤ α.den * ((h + 2) * (h + 1) * tail (r + 1) (r + 1) (h + 2) (a + 1)) := by
      rw [shift r ht]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = (h + 2) * (h + 1) * (α.den * tail (r + 1) (r + 1) (h + 2) (a + 1)) := by ring
    _ ≤ _ := by
      have eq := congrArg (α.num * ·) (shift_total r h)
      linarith only [eq, Nat.mul_le_mul_left ((h + 2) * (h + 1)) pass]

theorem critical_short (small : 2 * k * (2 * α.critical u h - h) ≤ h + 1) :
    α.critical u (h + 2 * k) ≤ α.critical u h + k + 1 := by
  have ⟨high, pass⟩ := α.valid_iff.mp (α.critical_valid u h)
  rw [critical_le_iff, valid_iff, show (h + 2 * k + u) / 2 = (h + u) / 2 + k by omega]
  exact ⟨by omega, α.short high pass small⟩

end SameVerdict.Level
