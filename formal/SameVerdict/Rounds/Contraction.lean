module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Fourth-root potential

An error of order u^(3/4) in a geometric step is a bounded additive error
in the fourth root. Iterating the affine bounds costs one geometric sum,
regardless of the number of feedback rounds.
-/

@[expose] public section

noncomputable section

namespace SameVerdict

open Real

/-- The fourth root linearizes the error accumulated along an entire trajectory. -/
def root (u : ℝ) := √√u

theorem root_nonneg (u : ℝ) : 0 ≤ root u := sqrt_nonneg _

theorem root_mono : Monotone root :=
  fun _ _ le => sqrt_le_sqrt (sqrt_le_sqrt le)

@[simp] theorem root_zero : root 0 = 0 := by simp [root]

@[simp] theorem root_one : root 1 = 1 := by simp [root]

theorem root_four {u : ℝ} (hu : 0 ≤ u) : root u ^ 4 = u := by
  rw [root, show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hu]

variable {u v q B : ℝ}

theorem root_mul (hu : 0 ≤ u) (v : ℝ) : root (u * v) = root u * root v := by
  rw [root, Real.sqrt_mul hu, Real.sqrt_mul (Real.sqrt_nonneg u)]
  rfl

theorem root_add_le (hu : 0 ≤ u) (hv : 0 ≤ v) : root (u + v) ≤ root u + root v := by
  have h := root_nonneg u
  have k := root_nonneg v
  apply (pow_le_pow_iff_left₀ (root_nonneg _) (add_nonneg h k) (by decide : 4 ≠ 0)).mp
  rw [root_four (add_nonneg hu hv)]
  calc
    _ = root u ^ 4 + root v ^ 4 := by rw [root_four hu, root_four hv]
    _ ≤ _ := pow_add_pow_le h k (by decide)

private theorem perturb {x y z : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ B)
    (scale : z ≤ 2 * x ^ 3 ∨ z ≤ 2 * y ^ 3) (step : x ^ 4 ≤ y ^ 4 + B * z) :
    x ≤ y + 2 * B := by
  rcases le_or_gt x y with le | lt
  · linarith
  have factor : z ≤ 2 * x ^ 3 := scale.elim id fun le => le.trans (by gcongr)
  apply le_of_mul_le_mul_right _ (pow_pos (hy.trans_lt lt) 3)
  linarith only [step, mul_le_mul_of_nonneg_left factor hb,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy lt.le 3) hy]

private theorem scale (hq : 1 / 2 ≤ q) (small : q ≤ 1) (u : ℝ) :
    root u ^ 3 ≤ 2 * (root q * root u) ^ 3 := by
  have nn := root_nonneg u
  have le : root q ≤ 1 := (root_mono small).trans_eq root_one
  have lower : 1 / 2 ≤ root q ^ 3 := calc
    _ ≤ q := hq
    _ = root q ^ 4 := (root_four (by linarith)).symm
    _ ≤ _ := pow_le_pow_of_le_one (root_nonneg _) le (by decide)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right lower (pow_nonneg nn 3)]

theorem root_upper (hq : 1 / 2 ≤ q) (small : q ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 ≤ B) (step : v ≤ q * u + B * root u ^ 3) :
    root v ≤ root q * root u + 2 * B := by
  apply perturb (mul_nonneg (root_nonneg _) (root_nonneg _)) hb
    (.inr (scale hq small u))
  rwa [mul_pow, root_four hu, root_four hv, root_four (by linarith : 0 ≤ q)]

theorem root_lower (hq : 1 / 2 ≤ q) (small : q ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 ≤ B) (step : q * u ≤ v + B * root u ^ 3) :
    root q * root u ≤ root v + 2 * B := by
  apply perturb (root_nonneg _) hb
    (.inl (scale hq small u))
  rwa [mul_pow, root_four hu, root_four hv, root_four (by linarith : 0 ≤ q)]

/-- Iterate a perturbed contraction in either direction by bounding
the difference between two trajectories. -/
theorem drift {a : ℝ} (ha : 0 ≤ a) (small : a < 1) (hb : 0 ≤ B)
    (f : ℕ → ℝ) (step : ∀ i, f (i + 1) ≤ a * f i + B) (r : ℕ) :
    f r ≤ a ^ r * f 0 + B / (1 - a) := by
  have pos := sub_pos.mpr small
  induction r with
  | zero => simpa using le_add_of_nonneg_right (a := f 0) (div_nonneg hb pos.le)
  | succ r ih =>
    have eq := div_mul_cancel₀ B pos.ne'
    rw [pow_succ']
    linarith only [step r, mul_le_mul_of_nonneg_left ih ha, eq]

end SameVerdict
