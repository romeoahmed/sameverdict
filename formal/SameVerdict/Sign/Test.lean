module

public import SameVerdict.Boundary
public import SameVerdict.Cutoff
public import SameVerdict.Sign.Urn

/-!
# An exact one-sided test on a fixed finite population

A level is a rational number below one. We compare counts by cross
multiplication. The cutoff is characterized against *every* null urn,
then computed using just one extremal urn per proposed threshold.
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

variable (α : Level) {w l h a b u r k : ℕ}

/-- The upper tail of this particular urn is at most the test level. -/
def Pass (w l h a : ℕ) : Prop :=
  α.den * tail w l h a ≤ α.num * (w + l).choose h

/-- All null populations consistent with h observed non-ties and u unsampled items. -/
def Valid (u h a : ℕ) (k : ℕ := 0) : Prop :=
  ∀ w l, w ≤ l + k → h ≤ w + l → w + l ≤ h + u → α.Pass w l h a

theorem valid_mono (le : a ≤ b) (p : α.Valid u h a k) : α.Valid u h b k := by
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

/-- On the null boundary there are `r+k` wins and `r` losses.
The normalized tail grows up to this loss count, then decreases. -/
def peak (k u h a : ℕ) : ℕ :=
  let top := (h + u - k) / 2
  let slope := h + 1 + 2 * k - 2 * a
  if slope = 0 then top else min top (k * (a - k) / slope)

theorem peak_le (k u h a : ℕ) : peak k u h a ≤ (h + u - k) / 2 := by
  unfold peak
  dsimp only
  split <;> omega

/-- At the maximizing urn a large margin forces the number of unused wins
to be small. This is the only property of the peak needed for local drift. -/
theorem peak_slack (high : h + k < 2 * a) (le : k ≤ a) :
    let r := peak k u h a
    k * (r + k - a) ≤ r * (2 * a - h - k - 1) := by
  intro r
  by_cases fits : a ≤ r + k
  · have top : r * (h + 1 + 2 * k - 2 * a) ≤ k * (a - k) := by
      unfold r peak
      dsimp only
      split
      · rename_i zero
        simp [zero]
      · rename_i pos
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)).mp (min_le_right _ _)
    have sum : r + k - a + (a - k) = r := by omega
    have slope : k ≤ h + 1 + 2 * k - 2 * a + (2 * a - h - k - 1) := by omega
    linarith only [top, congrArg (k * ·) sum, Nat.mul_le_mul_left r slope]
  · simp [Nat.sub_eq_zero_of_le (by omega : r + k ≤ a)]

private theorem before_peak (high : h + k < 2 * a) (le : a ≤ h)
    (lt : r < peak k u h a) :
    (r + 1) * (h + 1 + 2 * k) + k * k ≤ (2 * (r + 1) + k) * a := by
  have ak : k ≤ a := by omega
  unfold peak at lt
  dsimp only at lt
  split at lt
  · have p := Nat.mul_le_mul_left (r + 1) (show h + 1 + 2 * k ≤ 2 * a by omega)
    linarith only [p, Nat.mul_le_mul_left k ak]
  · rename_i nz
    have p := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nz)).mp
      (show r + 1 ≤ k * (a - k) / (h + 1 + 2 * k - 2 * a) by omega)
    have eq := Nat.sub_add_cancel (show 2 * a ≤ h + 1 + 2 * k by omega)
    linarith only [p, congrArg ((r + 1) * ·) eq, congrArg (k * ·) (Nat.sub_add_cancel ak)]

private theorem after_peak (high : h + k < 2 * a) (le : a ≤ h)
    (lo : peak k u h a ≤ r) (hi : r < (h + u - k) / 2) :
    (2 * (r + 1) + k) * a ≤ (r + 1) * (h + 1 + 2 * k) + k * k := by
  unfold peak at lo
  dsimp only at lo
  split at lo
  · omega
  · rename_i nz
    have p := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero nz)).mp
      (show k * (a - k) / (h + 1 + 2 * k - 2 * a) < r + 1 by omega)
    have eq := Nat.sub_add_cancel (show 2 * a ≤ h + 1 + 2 * k by omega)
    linarith only [p, congrArg ((r + 1) * ·) eq,
      congrArg (k * ·) (Nat.sub_add_cancel (by omega : k ≤ a))]

private theorem peak_fits (high : h + k < 2 * a) (le : a ≤ h)
    (room : a ≤ (h + u - k) / 2 + k) : a ≤ peak k u h a + k := by
  unfold peak
  dsimp only
  split
  · exact room
  · rename_i nz
    have p := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nz)).mpr
      ((Nat.mul_le_mul_left (a - k) (show h + 1 + 2 * k - 2 * a ≤ k by omega)).trans_eq
        (Nat.mul_comm _ _))
    omega

private theorem pair_total (n h : ℕ) :
    (n + 2 - h) * (n + 1 - h) * (n + 2).choose h =
      (n + 2) * (n + 1) * n.choose h := by
  symm
  calc
    _ = (n.choose h * (n + 1)) * (n + 2) := by ring
    _ = ((n + 1).choose h * (n + 2)) * (n + 1 - h) := by
      rw [Nat.choose_mul_succ_eq]
      ring
    _ = _ := by rw [Nat.choose_mul_succ_eq]; ring

/-- A single urn controls all null urns with the same excess. -/
private theorem pass_of_peak (high : h + k < 2 * a) (le : a ≤ h)
    (fit : a ≤ r + k) (size : r ≤ (h + u - k) / 2)
    (p : α.Pass (peak k u h a + k) (peak k u h a) h a) : α.Pass (r + k) r h a := by
  rcases le_total r (peak k u h a) with small | large
  · induction small using Nat.decreasingInduction with
    | self => exact p
    | of_succ r lt ih =>
      have bound := ih (by omega) (Nat.le_trans lt (peak_le ..))
      rw [show r + 1 + k = r + k + 1 by omega, Pass,
        show r + k + 1 + (r + 1) = r + k + r + 2 by omega] at bound
      apply α.transfer (by positivity : 0 < (r + k + r + 2) * (r + k + r + 1))
        (pair_total _ _).symm _ bound
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r + k + 1)
      have diff := pair_drift (r := r) (by omega) high
      dsimp only at diff
      have comp := Nat.mul_le_mul_right (a * mass (r + k + 1) r h a) (before_peak high le lt)
      omega
  · have start := peak_fits high le (show a ≤ (h + u - k) / 2 + k by omega)
    induction r, large using Nat.le_induction with
    | base => exact p
    | succ r lo ih =>
      have bound := ih (by omega) (by omega)
      have valid : h ≤ r + k + r := by omega
      rw [show r + 1 + k = r + k + 1 by omega, Pass,
        show r + k + 1 + (r + 1) = r + k + r + 2 by omega]
      apply α.transfer (Nat.mul_pos (by omega) (by omega) :
        0 < (r + k + r + 2 - h) * (r + k + r + 1 - h)) (pair_total _ _) _ bound
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r + k + 1)
      have diff := pair_drift valid high
      dsimp only at diff
      have comp := Nat.mul_le_mul_right (a * mass (r + k + 1) r h a)
        (after_peak high le lo size)
      omega

theorem exceeds_margin (valid : α.Valid u h a k) : h + min h k < 2 * a := by
  apply Nat.lt_of_not_ge
  intro low
  have p := valid a (h - a) (by omega) (by omega) (by omega)
  have one : mass a (h - a) h a = 1 := by simp [mass, show a ≤ h by omega]
  unfold Pass at p
  rw [Nat.add_sub_of_le (by omega : a ≤ h), Nat.choose_self, tail_split, one,
    tail_of_too_few_wins (Nat.lt_succ_self a)] at p
  exact α.lt.not_ge (by simpa using p)

/-- Exact conditional calibration for a net-win margin. If a null census
can reach the proposed count, its tail is one. Otherwise, removing excess
losses and applying the one-turn comparison leaves at most one urn. -/
theorem margin_iff :
    α.Valid u h a k ↔ h + min h k < 2 * a ∧ α.Pass (peak k u h a + k) (peak k u h a) h a := by
  constructor
  · intro valid
    have high := α.exceeds_margin valid
    refine ⟨high, ?_⟩
    by_cases le : a ≤ h
    · by_cases fit : a ≤ peak k u h a + k
      · apply valid _ _ (by omega) (by omega)
        have := peak_le k u h a
        omega
      · exact α.no_wins (by omega)
    · simp [Pass, tail_empty (by omega : h < a)]
  · rintro ⟨high, p⟩ w l null fit size
    by_cases le : a ≤ h
    · by_cases few : w < a
      · exact α.no_wins few
      have eq : w - k + k = w := by omega
      have sat := α.pass_of_peak (r := w - k) (by omega) le (by omega) (by omega) p
      rw [eq] at sat
      exact α.more_losses (by omega) (by omega) sat
    · simp [Pass, tail_empty (by omega : h < a)]

theorem strict_majority (valid : α.Valid u h a) : h < 2 * a := by
  simpa using α.exceeds_margin valid

/-- At zero margin the peak is always the largest balanced urn. -/
theorem valid_iff :
    α.Valid u h a ↔ h < 2 * a ∧ α.Pass ((h + u) / 2) ((h + u) / 2) h a := by
  rw [margin_iff]
  by_cases high : h < 2 * a
  · simp [peak, Nat.sub_eq_zero_of_le (show h + 1 ≤ 2 * a by omega)]
  · simp [high]

/-- In a fixed urn, drawing fewer items cannot increase the probability
of reaching a fixed win count. -/
theorem fewer_draws {m n : ℕ} (le : m ≤ n) (fit : n ≤ w + l)
    (p : α.Pass w l n a) : α.Pass w l m a := by
  induction n, le using Nat.le_induction with
  | base => exact p
  | succ j _ ih =>
    apply ih (by omega)
    apply α.transfer (i := w + l - j) (j := j + 1) (by omega) _ _ p
    · rw [Nat.mul_comm, ← Nat.choose_succ_right_eq, Nat.mul_comm]
    · have eq := Urn.extend w l j a
      rw [← Nat.sub_add_cancel (by omega : j ≤ w + l), add_mul (_ - j) j] at eq
      omega

/-- Insert a loss. Dropping a draw can absorb one more unit of margin. -/
theorem drop_draw {j : ℕ} (p : α.Valid u (h + 1) a k) (le : j ≤ k + 1) :
    α.Valid u h a j := by
  intro w l null fit size
  have more := p w (l + 1) (by omega) (by omega) (by omega)
  unfold Pass at more ⊢
  rw [← Nat.add_assoc] at more
  apply α.transfer (i := w + l + 1) (j := h + 1) (by omega) _ _ more
  · rw [Nat.add_one_mul_choose_eq, Nat.mul_comm]
  · rw [draw_loss]
    exact Nat.le_add_right _ _

/-- Delete a win. Increasing the threshold and draw size together
can absorb one more unit of margin. -/
theorem raise_draw {j : ℕ} (p : α.Valid u h a k) (le : j ≤ k + 1) :
    α.Valid u (h + 1) (a + 1) j := by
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

/-- The sentinel `h + 1` always passes, even when the margin exceeds `h`. -/
def critical (u h : ℕ) (k : ℕ := 0) : ℕ :=
  first (h + 1) fun a =>
    h + min h k < 2 * a ∧ α.Pass (peak k u h a + k) (peak k u h a) h a

theorem sentinel (u h : ℕ) : α.Valid u h (h + 1) k := by
  intro w l _ _ _
  simp [Pass, tail_empty (Nat.lt_succ_self h)]

theorem critical_le_iff : α.critical u h k ≤ a ↔ α.Valid u h a k := by
  unfold critical
  rw [first_le_iff, ← margin_iff]
  · intro i j le
    rw [← margin_iff, ← margin_iff]
    exact α.valid_mono le
  · exact α.margin_iff.mp (α.sentinel _ _)

theorem critical_valid (u h : ℕ) (k : ℕ := 0) : α.Valid u h (α.critical u h k) k :=
  α.critical_le_iff.mp le_rfl

theorem critical_bound (u h : ℕ) (k : ℕ := 0) : α.critical u h k ≤ h + 1 :=
  α.critical_le_iff.mpr (α.sentinel u h)

theorem critical_zero (u : ℕ) (k : ℕ := 0) : α.critical u 0 k = 1 := by
  have := α.exceeds_margin (α.critical_valid u 0 k)
  have := α.critical_bound u 0 k
  omega

/-- Interlacing follows from the null family being closed under deleting
a win and inserting a loss. The dispatcher needs no margin-specific logic. -/
def rule (u : ℕ) (k : ℕ := 0) : Cutoff where
  atCount h := α.critical u h k
  slope h := ⟨α.critical_le_iff.mpr (α.drop_draw (α.critical_valid u (h + 1) k) (Nat.le_succ k)),
    α.critical_le_iff.mpr (α.raise_draw (α.critical_valid u h k) (Nat.le_succ k))⟩

/-- A larger null can only increase the first passing count. -/
theorem margin_mono {j : ℕ} (le : k ≤ j) : α.critical u h k ≤ α.critical u h j := by
  rw [critical_le_iff]
  intro w l null
  exact α.critical_valid u h j w l (by omega)

/-- Every two units of extra margin cost at most one additional win.
The census attains the bound. -/
theorem margin_bound (u h k b : ℕ) :
    α.critical u h (k + b) ≤ α.critical u h k + (b + 1) / 2 := by
  suffices step : ∀ i, α.critical u h (k + 2 * i) ≤ α.critical u h k + i from
    (α.margin_mono (by omega : k + b ≤ k + 2 * ((b + 1) / 2))).trans (step _)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [critical_le_iff] at ih ⊢
    exact α.drop_draw (α.raise_draw ih (j := k + 2 * i + 1) le_rfl) (by omega)

/-- Delete one designated win for each unit of margin. After shifting both
indices, a balanced test bounds the entire remaining table. -/
theorem critical_add_margin (u h k : ℕ) :
    α.critical u (h + k) k ≤ α.critical u h + k := by
  rw [critical_le_iff]
  induction k with
  | zero => exact α.critical_valid u h
  | succ k ih => exact α.raise_draw ih le_rfl

theorem census (h : ℕ) (k : ℕ := 0) :
    α.critical 0 h k = (h + min h k) / 2 + 1 := by
  apply Nat.le_antisymm
  · rw [critical_le_iff]
    intro w l null fit size
    exact α.no_wins (by omega)
  · have := α.exceeds_margin (α.critical_valid 0 h k)
    omega

end Level
end SameVerdict
