module

public import SameVerdict.Boundary
public import SameVerdict.Cutoff
public import SameVerdict.Sign.Urn

/-!
# An exact one-sided test on a fixed finite population

A level is a rational number below one. We compare counts by cross
multiplication. The cutoff is characterized against *every* null urn,
then computed using just one balanced urn per number of non-ties.
-/

@[expose] public section

namespace SameVerdict

open Urn

/-- Exact significance level in the interval [0, 1). -/
structure Level where
  /-- Numerator of the allowed false approval rate. -/
  num : ℕ
  /-- Denominator, positive by the strict inequality below. -/
  den : ℕ
  lt : num < den

namespace Level

variable (α : Level) {w l h a b u r s : ℕ}

/-- The upper tail of this particular urn is at most the test level. -/
def Pass (w l h a : ℕ) : Prop :=
  α.den * tail w l h a ≤ α.num * (w + l).choose h

/-- All null populations consistent with h observed non-ties and u unsampled items. -/
def Valid (u h a : ℕ) : Prop :=
  ∀ w l, w ≤ l → h ≤ w + l → w + l ≤ h + u → α.Pass w l h a

theorem valid_mono (le : a ≤ b) (p : α.Valid u h a) : α.Valid u h b := by
  intro w l null fit size
  exact Nat.le_trans (Nat.mul_le_mul_left _ (tail_anti le)) (p w l null fit size)

private theorem transfer {i j k x y A B : ℕ} (pos : 0 < i)
    (total : i * A = j * B) (counts : i * x ≤ j * y)
    (pass : k * y ≤ α.num * B) : k * x ≤ α.num * A := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = k * (i * x) := by ring
    _ ≤ k * (j * y) := Nat.mul_le_mul_left _ counts
    _ = j * (k * y) := by ring
    _ ≤ j * (α.num * B) := Nat.mul_le_mul_left _ pass
    _ = α.num * (j * B) := by ring
    _ = i * (α.num * A) := by rw [← total]; ring

theorem no_wins (few : w < a) : α.Pass w l h a := by
  simp [Pass, tail_of_too_few_wins few]

/-- Inserting a loss decreases the tail at fixed sample size. -/
theorem add_loss (fit : h ≤ w + l) (p : α.Pass w l h a) : α.Pass w (l + 1) h a := by
  unfold Pass at *
  rw [← Nat.add_assoc]
  apply α.transfer (i := w + l + 1 - h) (j := w + l + 1) (by omega) _ _ p
  · rw [Nat.mul_comm, ← Nat.choose_mul_succ_eq, Nat.mul_comm]
  · exact Nat.le.intro (insert_loss (by omega) a)

theorem more_losses (fit : h ≤ w + l) (le : l ≤ b) (p : α.Pass w l h a) :
    α.Pass w b h a := by
  induction b, le using Nat.le_induction with
  | base => exact p
  | succ l hl ih => exact α.add_loss (by omega) ih

/-- For a threshold above half, passing at a larger balanced urn implies
passing at every smaller balanced urn where the draw fits. -/
theorem smaller_balanced (fit : h ≤ r + r) (high : h < 2 * a)
    (le : r ≤ s) (p : α.Pass s s h a) : α.Pass r r h a := by
  induction s, le using Nat.le_induction with
  | base => exact p
  | succ s hs ih =>
    apply ih
    have size : h ≤ s + s := by omega
    obtain _ | a := a
    · omega
    unfold Pass at p ⊢
    rw [show s + 1 + (s + 1) = s + s + 2 by omega] at p
    apply α.transfer (i := (s + s + 2) * (s + s + 1))
      (j := (s + s + 2 - h) * (s + s + 1 - h)) (by positivity) _ _ p
    · calc
        _ = ((s + s).choose h * (s + s + 1)) * (s + s + 2) := by ring
        _ = ((s + s + 1).choose h * (s + s + 2)) * (s + s + 1 - h) := by
          rw [Nat.choose_mul_succ_eq]
          ring
        _ = _ := by rw [Nat.choose_mul_succ_eq]; ring
    · rw [balanced_growth size high]
      exact Nat.le_add_right _ _

theorem strict_majority (valid : α.Valid u h a) : h < 2 * a := by
  apply Nat.lt_of_not_ge
  intro low
  have p := valid a (h - a) (by omega) (by omega) (by omega)
  have massOne : mass a (h - a) h a = 1 := by
    simp [mass, show a ≤ h by omega]
  unfold Pass at p
  rw [Nat.add_sub_of_le (by omega : a ≤ h), Nat.choose_self, tail_split, massOne,
    tail_of_too_few_wins (Nat.lt_succ_self a)] at p
  have := α.lt
  simp at p
  omega

/-- The null envelope is attained by a census at or below half. Above half
the largest balanced urn suffices. If h is odd in a census, this formal urn
is too small to draw from and its count inequality is trivially true. -/
theorem valid_iff :
    α.Valid u h a ↔ h < 2 * a ∧ α.Pass ((h + u) / 2) ((h + u) / 2) h a := by
  let r := (h + u) / 2
  constructor
  · intro valid
    have high := α.strict_majority valid
    refine ⟨high, ?_⟩
    by_cases fit : h ≤ r + r
    · exact valid r r le_rfl fit (by omega)
    · exact α.no_wins (show r < a by omega)
  · rintro ⟨high, balanced⟩ w l null fit size
    by_cases few : w < a
    · exact α.no_wins few
    have full : h ≤ w + w := by omega
    exact α.more_losses full null (α.smaller_balanced full high (by omega) balanced)

/-- A passing threshold for h+1 draws already passes for h draws. -/
theorem drop_draw (p : α.Valid u (h + 1) a) : α.Valid u h a := by
  intro w l null fit size
  have more := p w (l + 1) (by omega) (by omega) (by omega)
  unfold Pass at more ⊢
  rw [← Nat.add_assoc] at more
  apply α.transfer (i := w + l + 1) (j := h + 1) (by omega) _ _ more
  · rw [Nat.add_one_mul_choose_eq, Nat.mul_comm]
  · rw [draw_loss]
    exact Nat.le_add_right _ _

/-- Increasing both the threshold and sample size preserves validity. -/
theorem raise_draw (p : α.Valid u h a) : α.Valid u (h + 1) (a + 1) := by
  intro w l null fit size
  cases w with
  | zero => exact α.no_wins (by omega)
  | succ w =>
    have less := p w l (by omega) (by omega) (by omega)
    unfold Pass at less ⊢
    rw [Nat.add_right_comm w 1]
    apply α.transfer (i := h + 1) (j := w + l + 1) (by omega) _ _ less
    · rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq]
    · exact Nat.le.intro (draw_win w l h a)

instance (w l h a : ℕ) : Decidable (α.Pass w l h a) :=
  inferInstanceAs (Decidable (α.den * tail w l h a ≤ α.num * (w + l).choose h))

/-- Evaluate only one balanced urn. The sentinel h+1 always passes. -/
def critical (u h : ℕ) : ℕ :=
  first (h + 1) fun a => h < 2 * a ∧ α.Pass ((h + u) / 2) ((h + u) / 2) h a

theorem sentinel (u h : ℕ) : α.Valid u h (h + 1) := by
  intro w l _ _ _
  simp [Pass, tail_empty (Nat.lt_succ_self h)]

theorem critical_le_iff : α.critical u h ≤ a ↔ α.Valid u h a := by
  unfold critical
  rw [first_le_iff, ← valid_iff]
  · intro i j le
    rw [← valid_iff, ← valid_iff]
    exact α.valid_mono le
  · exact α.valid_iff.mp (α.sentinel _ _)

theorem critical_valid (u h : ℕ) : α.Valid u h (α.critical u h) :=
  α.critical_le_iff.mp le_rfl

theorem critical_bound (u h : ℕ) : α.critical u h ≤ h + 1 :=
  α.critical_le_iff.mpr (α.sentinel u h)

theorem critical_zero (u : ℕ) : α.critical u 0 = 1 := by
  have := α.strict_majority (α.critical_valid u 0)
  have := α.critical_bound u 0
  omega

/-- The exact null envelope gives an admissible scheduler without assuming
its shape or looking at any of the purchased outcomes. -/
def rule (u : ℕ) : Cutoff where
  atCount := α.critical u
  slope h := ⟨α.critical_le_iff.mpr (α.drop_draw (α.critical_valid u (h + 1))),
    α.critical_le_iff.mpr (α.raise_draw (α.critical_valid u h))⟩

theorem census (h : ℕ) : α.critical 0 h = h / 2 + 1 := by
  apply Nat.le_antisymm
  · rw [critical_le_iff, valid_iff]
    exact ⟨by omega, α.no_wins (by omega)⟩
  · have := α.strict_majority (α.critical_valid 0 h)
    omega

end Level
end SameVerdict
