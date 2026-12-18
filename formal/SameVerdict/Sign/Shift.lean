module

public import SameVerdict.Sign.Urn

/-!
# Adding a pair to both the population and the draw

Move from `h` draws and a threshold of `a` wins to `h + 2` draws and
`a + 1` wins. The net-win margin `k` and the number of unsampled items
stay fixed. `shift` expresses the entire change in the normalized tail
through one boundary mass. The other identities compare this mass and
the old boundary mass to the new one without dividing by either.
-/

public section

namespace SameVerdict.Urn

variable {w r k h a : ℕ}

private theorem mark_loss (w r a h : ℕ) :
    (h + 2 - a) * mass w (r + 1) (h + 2) a = (r + 1) * mass w r (h + 1) a := by
  by_cases le : a ≤ h + 1
  · simp only [mass, ite_eq_left le, ite_eq_left (by omega : a ≤ h + 2),
      show h + 2 - a = h + 1 - a + 1 by omega]
    rw [← mul_assoc, mul_comm (h + 1 - a + 1), mul_assoc, mul_comm (h + 1 - a + 1),
      ← Nat.add_one_mul_choose_eq]
    ring
  · simp [mass, le, show h + 2 - a = 0 by omega]

/-- The excess `2 * a - h - k` is constant along a shift. Above the null
census threshold the correction term is nonnegative, even at a positive margin. -/
theorem shift (balance : w = r + k) (high : h + k < 2 * a) :
    (h + 2) * (h + 1) * tail (w + 1) (r + 1) (h + 2) (a + 1) =
      (w + r + 2) * (w + r + 1) * tail w r h a +
      ((r + 1) * (2 * a - h - k - 1) + k * (r + 1 + a)) * mass w r (h + 1) a := by
  have loss := draw_loss w r h a
  have win := draw_win w (r + 1) (h + 1) a
  rw [show w + (r + 1) + 1 = w + r + 2 by omega, mark_loss] at win
  have coeff : (w + r + 2) * a = (h + 1) * (r + 1) +
      ((r + 1) * (2 * a - h - k - 1) + k * (r + 1 + a)) := by
    subst w
    have eq : 2 * a = h + k + 1 + (2 * a - h - k - 1) := by omega
    linarith only [congrArg ((r + 1) * ·) eq]
  linarith only [congrArg ((h + 1) * ·) win, congrArg ((w + r + 2) * ·) loss,
    congrArg (· * mass w r (h + 1) a) coeff]

theorem shift_total (w r h : ℕ) :
    (h + 2) * (h + 1) * (w + 1 + (r + 1)).choose (h + 2) =
      (w + r + 2) * (w + r + 1) * (w + r).choose h := by
  rw [show w + 1 + (r + 1) = w + r + 1 + 1 by omega,
    mul_assoc (w + r + 2), Nat.add_one_mul_choose_eq]
  calc
    _ = ((w + r + 1 + 1).choose (h + 2) * (h + 2)) * (h + 1) := by ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring

/-- Mark an available loss and a selected win. The count still works
when the original threshold was the sentinel `h + 1`. -/
theorem shift_boundary (le : a ≤ h + 1) (fit : a ≤ w) (high : h + k < 2 * a)
    (balance : w = r + k) :
    (w + 1) * (r + 1) * mass w r (h + 1) a =
      (a + 1) * (w - a + (2 * a - h - k)) * mass (w + 1) (r + 1) (h + 2) (a + 1) := by
  simp only [mass, ite_eq_left le, ite_eq_left (Nat.succ_le_succ le),
    show h + 2 - (a + 1) = h + 1 - a by omega]
  rw [show w - a + (2 * a - h - k) = r + 1 - (h + 1 - a) by omega]
  calc
    _ = ((w + 1) * w.choose a) * (r.choose (h + 1 - a) * (r + 1)) := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq, Nat.choose_mul_succ_eq]; ring

/-- The draw is at least as imbalanced as the urn. Squaring this
comparison bounds the change of mass between adjacent boundary atoms. -/
private theorem balance_bound (fit : h ≤ w + r) (high : h + k < 2 * a)
    (balance : w = r + k) (le : a ≤ h) :
    (w + r + 2) ^ 2 * ((a + 1) * (h - a + 1)) ≤
      (h + 2) ^ 2 * ((w + 1) * (r + 1)) := by
  have left : 4 * ((a + 1) * (h - a + 1)) + (2 * a - h) ^ 2 = (h + 2) ^ 2 := by
    zify [le, show h ≤ 2 * a by omega]
    ring
  have right : 4 * ((w + 1) * (r + 1)) + k ^ 2 = (w + r + 2) ^ 2 := by rw [balance]; ring
  have gap := Nat.pow_le_pow_left
    (Nat.mul_le_mul (show h + 2 ≤ w + r + 2 by omega) (show k ≤ 2 * a - h by omega)) 2
  linarith only [gap, congrArg ((w + r + 2) ^ 2 * ·) left, congrArg ((h + 2) ^ 2 * ·) right]

/-- The normalized shifted atom retains at least the fraction
`(h + 1) / (h + 2)` of the old normalized atom. -/
theorem shift_mass (fit : h ≤ w + r) (high : h + k < 2 * a) (balance : w = r + k) :
    (w + r + 2) * (w + r + 1) * mass w r h a ≤
      (h + 2) ^ 2 * mass (w + 1) (r + 1) (h + 2) (a + 1) := by
  by_cases le : a ≤ h
  · simp only [mass, Nat.succ_le_succ_iff, ite_eq_left le, ite_eq_left (by omega : a ≤ h + 1),
      show h + 2 - (a + 1) = h - a + 1 by omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (w + 1) * (r + 1) by positivity)
    let M := (w + 1).choose (a + 1) * (r + 1).choose (h - a + 1)
    calc
      _ = (w + r + 2) * (w + r + 1) *
          (((w + 1) * w.choose a) * ((r + 1) * r.choose (h - a))) := by ring
      _ = (w + r + 2) * (w + r + 1) * ((a + 1) * (h - a + 1)) * M := by
        rw [Nat.add_one_mul_choose_eq, Nat.add_one_mul_choose_eq]
        unfold M
        ring
      _ ≤ (h + 2) ^ 2 * ((w + 1) * (r + 1)) * M := by
        apply Nat.mul_le_mul_right
        refine le_trans ?_ (balance_bound fit high balance le)
        rw [sq]
        gcongr
        omega
      _ = _ := by unfold M; ring
  · simp [mass, le]

end SameVerdict.Urn
