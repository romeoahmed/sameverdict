module

public import SameVerdict.Sign.Shift
public import SameVerdict.Sign.Test

/-!
# Motion of the critical count at any margin

Compare two rows of the same parity. Start with the worst urn for the
*last* row and remove a pair for each step back to the first. The number
of unused wins is constant along this path. `peak_slack` controls it
even if the maximizing urn is different at each intermediate row.
-/

public section

namespace SameVerdict.Level

open Urn

variable (α : Level) {w r h a k u j : ℕ}

/-- At fixed margin, adding two draws raises the threshold by at least
one. Test the first row's worst urn after adding one win and one loss. -/
theorem critical_shift (u h k : ℕ) :
    α.critical u h k + 1 ≤ α.critical u (h + 2) k := by
  have pass := α.critical_valid u (h + 2) k
  have high := α.exceeds_margin pass
  have := α.critical_bound u h k
  generalize α.critical u (h + 2) k = a at *
  obtain _ | a := a
  · omega
  by_cases le : a ≤ h
  case neg => omega
  have req : h + k < 2 * a := by omega
  rw [Nat.succ_le_succ_iff, critical_le_iff, margin_iff]
  refine ⟨by omega, ?_⟩
  let r := peak k u h a
  by_cases enough : a ≤ r + k
  case neg => exact α.no_wins (by omega)
  let w := r + k
  have next := pass (w + 1) (r + 1) (by omega) (by omega)
    (by have : r ≤ (h + u - k) / 2 := peak_le ..; omega)
  unfold Pass at next ⊢
  change α.den * tail w r h a ≤ α.num * (w + r).choose h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (w + r + 2) * (w + r + 1) by positivity)
  have step := shift (show w = r + k from rfl) req
  have mono := (Nat.le_add_right _ _).trans_eq step.symm
  linarith only [Nat.mul_le_mul_left α.den mono,
    congrArg (α.num * ·) (shift_total w r h), Nat.mul_le_mul_left ((h + 2) * (h + 1)) next]

/-- The number of unused wins is `L`. At the end of a short block
the peak slack controls all shifts, including the last increase in threshold. -/
private theorem slack_bound {t D L : ℕ} (small : t ≤ 2 * (r + 1))
    (space : L + D ≤ r + 1) (pos : 0 < D) (unused : k * L ≤ 3 * (r + 1) * D + k) :
    t * (D + 2 * k) * (L + D) ≤ 8 * D * (t + k) * (r + 1) := by
  linarith only [Nat.mul_le_mul_left (t * D) space, Nat.mul_le_mul_left (2 * t) unused,
    Nat.mul_le_mul_right (4 * k * D) small, Nat.mul_le_mul_left (2 * t * k) pos,
    Nat.zero_le (t * D * (r + 1))]

/-- Measure one shift's correction in units of the *new* boundary mass.
A large margin is harmless because the peak then leaves few unused wins. -/
private theorem correction (balance : w = r + k) (le : k ≤ h) (high : h + k < 2 * a)
    (fit : a ≤ w) (limit : a ≤ h + 1)
    (unused : k * (w - a) ≤ 3 * (r + 1) * (2 * a - h - k) + k) :
    let D := 2 * a - h - k
    let C := (r + 1) * (D - 1) + k * (r + 1 + a)
    (h - k + 1) * (C * mass w r (h + 1) a) ≤
      8 * D * ((h + 2) * (h + 1)) * mass (w + 1) (r + 1) (h + 2) (a + 1) := by
  intro D C
  let t := h - k + 1
  let M := mass (w + 1) (r + 1) (h + 2) (a + 1)
  have bound : C ≤ (w + 1) * (D + 2 * k) := calc
    _ ≤ (w + 1) * D + k * (2 * (w + 1)) :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.sub_le ..)) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have cap := slack_bound (t := t) (by unfold t; omega) (by omega) (by omega) unused
  rw [show t + k = h + 1 by unfold t; omega] at cap
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r + 1 by omega)
  calc
    _ ≤ (r + 1) * (t * ((w + 1) * (D + 2 * k) * mass w r (h + 1) a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound))
    _ = t * (D + 2 * k) * ((w + 1) * (r + 1) * mass w r (h + 1) a) := by ring
    _ = t * (D + 2 * k) * (w - a + D) * (a + 1) * M := by
      rw [shift_boundary limit fit high balance]
      unfold M D
      ring
    _ ≤ 8 * D * (h + 1) * (r + 1) * (h + 2) * M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul cap (by omega))
    _ = _ := by unfold M; ring

/-- Propagate an excess over level through one pair insertion.
Keep the squared effective length of the first row fixed throughout. -/
private theorem drift_step {scaleSq : ℕ} (balance : w = r + k) (le : k ≤ h)
    (high : h + k < 2 * a) (fit : a ≤ w) (limit : a ≤ h + 1)
    (unused : k * (w - a) ≤ 3 * (r + 1) * (2 * a - h - k) + k)
    (scale : scaleSq ≤ (h - k + 1) ^ 2)
    (bound : scaleSq * (α.den * tail w r h a) ≤ scaleSq * (α.num * (w + r).choose h) +
      j * (8 * (2 * a - h - k)) * (h - k + 1) * (α.den * mass w r h a)) :
    scaleSq * (α.den * tail (w + 1) (r + 1) (h + 2) (a + 1)) ≤
      scaleSq * (α.num * (w + 1 + (r + 1)).choose (h + 2)) +
      (j + 1) * (8 * (2 * a - h - k)) * (h - k + 3) *
        (α.den * mass (w + 1) (r + 1) (h + 2) (a + 1)) := by
  let X := (h + 2) * (h + 1)
  let Y := (w + r + 2) * (w + r + 1)
  let M := mass (w + 1) (r + 1) (h + 2) (a + 1)
  let t := h - k + 1
  let D := 2 * a - h - k
  let C := (r + 1) * (D - 1) + k * (r + 1 + a)
  have old : t * (Y * mass w r h a) ≤ X * (t + 2) * M := calc
    _ ≤ t * ((h + 2) ^ 2 * M) := Nat.mul_le_mul_left _ (shift_mass (by omega) high balance)
    _ = (h + 2) * (t * (h + 2)) * M := by ring
    _ ≤ (h + 2) * ((h + 1) * (t + 2)) * M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by linarith only [show t ≤ h + 1 by omega]))
    _ = _ := by unfold X; ring
  have fresh : scaleSq * (C * mass w r (h + 1) a) ≤ 8 * D * X * (t + 2) * M := calc
    _ ≤ t ^ 2 * (C * mass w r (h + 1) a) := Nat.mul_le_mul_right _ scale
    _ = t * (t * (C * mass w r (h + 1) a)) := by ring
    _ ≤ t * (8 * D * X * M) :=
      Nat.mul_le_mul_left _ (correction balance le high fit limit unused)
    _ ≤ _ := by rw [← mul_assoc, mul_comm t]; gcongr; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X by unfold X; positivity)
  have step := shift balance high
  have total := shift_total w r h
  change X * _ = Y * _ + C * _ at step
  change X * _ = Y * _ at total
  change scaleSq * _ ≤ scaleSq * _ + j * (8 * D) * t * _ at bound
  change X * (scaleSq * (α.den * _)) ≤
    X * (scaleSq * (α.num * _) + (j + 1) * (8 * D) * (t + 2) * (α.den * M))
  rw [mul_left_comm X scaleSq, mul_left_comm X α.den, step, mul_add X, mul_left_comm X scaleSq,
    mul_left_comm X α.num, total]
  linarith only [Nat.mul_le_mul_left (j * (8 * D) * α.den) old, Nat.mul_le_mul_left α.den fresh,
    Nat.mul_le_mul_left Y bound]

private theorem drift_bound (balance : w = r + k) (le : k ≤ h)
    (high : h + k < 2 * a) (fit : a ≤ w) (limit : a ≤ h + 1)
    (unused : k * (w - a) ≤ 3 * (r + 1) * (2 * a - h - k) + k) (pass : α.Pass w r h a) (j : ℕ) :
    let t := h - k + 1
    let H := h + 2 * j
    t ^ 2 * (α.den * tail (w + j) (r + j) H (a + j)) ≤
      t ^ 2 * (α.num * (w + j + (r + j)).choose H) +
      j * (8 * (2 * a - h - k)) * (t + 2 * j) * (α.den * mass (w + j) (r + j) H (a + j)) := by
  induction j with
  | zero => simpa [Pass] using pass
  | succ j ih =>
    dsimp only at ih ⊢
    have same : 2 * a - h - k = 2 * (a + j) - (h + 2 * j) - k := by omega
    have more : k * (w + j - (a + j)) ≤
        3 * (r + j + 1) * (2 * (a + j) - (h + 2 * j) - k) + k := by
      rw [Nat.add_sub_add_right, ← same]
      exact unused.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    rw [same, show h - k + 1 + 2 * j = h + 2 * j - k + 1 by omega] at ih
    rw [same, show h - k + 1 + 2 * (j + 1) = h + 2 * j - k + 3 by omega,
      show h + 2 * (j + 1) = h + 2 * j + 2 by omega]
    exact α.drift_step (w := w + j) (r := r + j) (a := a + j) (h := h + 2 * j)
      (by omega) (by omega) (by omega) (by omega) (by omega) more
      (Nat.pow_le_pow_left (by omega) 2) ih

/-- With few enough shifts the cumulative excess costs at most one atom. -/
private theorem short (balance : w = r + k) (le : k ≤ h) (high : h + k < 2 * a)
    (fit : a ≤ w) (limit : a ≤ h + 1)
    (unused : k * (w - a) ≤ 3 * (r + 1) * (2 * a - h - k) + k) (pass : α.Pass w r h a)
    (small : 10 * j * (2 * a - h - k) ≤ h - k + 1) :
    α.Pass (w + j) (r + j) (h + 2 * j) (a + j + 1) := by
  have bound := α.drift_bound balance le high fit limit unused pass j
  dsimp only at bound
  let t := h - k + 1
  let D := 2 * a - h - k
  have few : 10 * j ≤ t := (Nat.le_mul_of_pos_right _ (by omega : 0 < D)).trans small
  have coeff : j * (8 * D) * (t + 2 * j) ≤ t ^ 2 := calc
    _ = j * D * (8 * (t + 2 * j)) := by ring
    _ ≤ j * D * (10 * t) := Nat.mul_le_mul_left _ (by omega)
    _ = 10 * j * D * t := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ small
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t ^ 2 by unfold t; positivity)
  rw [tail_split] at bound
  unfold D t at coeff
  unfold t
  linarith only [bound, Nat.mul_le_mul_right
    (α.den * mass (w + j) (r + j) (h + 2 * j) (a + j)) coeff]

/-- Short blocks have a uniform one-atom bound in the number of draws
*above the margin*. The maximizing urn may be interior. -/
theorem critical_short (le : k ≤ h)
    (small : 10 * j * (2 * α.critical u h k - h - k) ≤ h - k + 1) :
    α.critical u (h + 2 * j) k ≤ α.critical u h k + j + 1 := by
  have valid := α.critical_valid u h k
  have high := α.exceeds_margin valid
  have limit := α.critical_bound u h k
  generalize α.critical u h k = a at *
  rw [critical_le_iff, margin_iff]
  refine ⟨by omega, ?_⟩
  let R := peak k u (h + 2 * j) (a + j + 1)
  by_cases fits : a + j + 1 ≤ R + k
  case neg => exact α.no_wins (by omega)
  let r := R - j
  have endRow : R = r + j := by omega
  have top : R ≤ (h + 2 * j + u - k) / 2 := peak_le ..
  have few := (Nat.le_mul_of_pos_right (10 * j)
    (show 0 < 2 * a - h - k by omega)).trans small
  have slack := peak_slack (u := u) (k := k) (h := h + 2 * j)
    (a := a + j + 1) (by omega) (by omega)
  change k * (R + k - (a + j + 1)) ≤ R * _ at slack
  have unused : k * (r + k - a) ≤ 3 * (r + 1) * (2 * a - h - k) + k := by
    rw [show r + k - a = R + k - (a + j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    refine (Nat.add_le_add_right slack k).trans (Nat.add_le_add_right ?_ _)
    calc
      _ ≤ R * (2 * (2 * a - h - k)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * R * (2 * a - h - k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change α.Pass (R + k) R _ _
  rw [show R + k = r + k + j by omega, endRow]
  exact α.short rfl le (by omega) (by omega) limit unused
    (valid _ _ (by omega) (by omega) (by omega)) small

end SameVerdict.Level
