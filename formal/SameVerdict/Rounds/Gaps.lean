module

public import SameVerdict.Counting.Static
public import SameVerdict.Rounds.Shuffle

/-!
# From a shuffled score to progress of the two gaps

Before the last open prefix, the two gaps are affine functions of a single
running count. A tie changes that count by either one or zero. Regularity
bounds the error of scoring it by a fixed weight instead.
-/

@[expose] public section

noncomputable section

namespace SameVerdict.Cutoff

open Vote Real

variable (c : Cutoff) {m n t : ℕ} {θ A b : ℝ} {x : Panel m}

/-- Minimum initial quota as a fraction of the sum of the two quotas. -/
def rate (m : ℕ) : ℝ := c.minimum m / ((m : ℝ) + 1)

theorem rate_pos (pos : 0 < c.minimum m) : 0 < c.rate m := by
  unfold rate
  positivity

theorem rate_le (m : ℕ) : c.rate m ≤ 1 / 2 := by
  rw [rate, div_le_div_iff₀ (by positivity) (by norm_num)]
  have le : c.minimum m * 2 ≤ m + 1 := by rw [minimum_eq]; omega
  rw [one_mul]
  exact_mod_cast le

/-- Win credit assigned to each vote when a tie counts as θ wins. -/
def weight (θ : ℝ) : Vote → ℝ
  | win => 1
  | loss => 0
  | tie => θ

theorem weight_bound (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (v : Vote) :
    weight θ v ∈ Set.Icc (0 : ℝ) 1 := by
  cases v <;> simp [weight, hθ]

private theorem weight_sum (θ : ℝ) (xs : List Vote) :
    (xs.map (weight θ)).sum = xs.count win + θ * xs.count tie := by
  induction xs with
  | nil => simp
  | cons v xs ih => cases v <;> simp [weight, ih] <;> ring

/-- Error of replacing z ties by a total of θ z wins. -/
def offset (m : ℕ) (θ : ℝ) (z : ℕ) : ℝ :=
  c.atCount m - (c.atCount (m - z) : ℝ) - θ * z

/-- Approximate the credit for a block of ties only while approval remains
possible. Rows where even a sweep fails can never occur at an open prefix. -/
def Regular (x : Panel m) (θ A : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ x.val.count tie → c.atCount (m - j) ≤ m - j →
    |c.offset m θ i - c.offset m θ j| ≤ A * √(j - i : ℕ)

theorem binary_regular (binary : x.val.count tie = 0) : c.Regular x 0 0 := by
  intro i j le fit _
  rw [show i = j by omega]
  simp

private theorem interpolation {t n A a b : ℝ} (ht : 0 ≤ t) (big : 1 ≤ n - t) (ha : 0 ≤ A)
    (localBound : |a - b| ≤ A * √(n - t)) (globalBound : |b| ≤ A * √n) :
    |a - t / n * b| ≤ 2 * A * √(n - t) := by
  have lt : t < n := by linarith
  have hn := ht.trans_lt lt
  have distance := sub_nonneg.mpr lt.le
  have scale : (1 - t / n) * √n ≤ √(n - t) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow, sq_sqrt hn.le, sq_sqrt distance]
    field_simp
    nlinarith
  have factor : 0 ≤ 1 - t / n := sub_nonneg.mpr (div_le_one_of_le₀ lt.le hn.le)
  rw [show a - t / n * b = (a - b) + (1 - t / n) * b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg factor]
  have part := mul_le_mul_of_nonneg_left globalBound factor
  linarith only [part, localBound, mul_le_mul_of_nonneg_left scale ha]

/-- How much of the initial approval quota has been consumed. -/
private def used (x : Panel m) (t : ℕ) : ℝ :=
  (x.val.take t).count win + (c.atCount m : ℝ) - c.atCount (m - (x.val.take t).count tie)

private theorem used_eq (x : Panel m) (t : ℕ) (θ : ℝ) :
    c.used x t = x.score (weight θ) t + c.offset m θ ((x.val.take t).count tie) := by
  rw [used, Panel.score, weight_sum, offset]
  ring

private theorem used_tracks (openAt : n < c.stop x) (ha : 0 ≤ A) (reg : c.Regular x θ A)
    (track : x.Tracks (weight θ) n t b) (lt : t < n) :
    |c.used x t - t / (n : ℝ) * c.used x n| ≤ (b + 2 * A) * √(n - t : ℕ) := by
  let z (k : ℕ) := (x.val.take k).count tie
  have le := (openAt.trans_le (c.stop_le x)).le
  have possible : c.atCount (m - z n) ≤ m - z n := by
    rw [← Nat.not_le, stop_le_iff, known_iff, gap_eq] at openAt
    simp only [List.length_take, x.property, Nat.min_eq_left le, Nat.add_sub_of_le le] at openAt
    unfold z
    omega
  have order : z t ≤ z n := by
    simpa only [List.take_take, Nat.min_eq_left lt.le] using
      (List.take_sublist t (x.val.take n)).count_le tie
  have bound : z n ≤ x.val.count tie := (List.take_sublist n x.val).count_le tie
  have total : z n ≤ n := by
    simpa [z, x.property, le] using List.count_le_length (l := x.val.take n) (a := tie)
  have diff : z n - z t ≤ n - t := by
    have h := List.count_le_length (l := (x.val.take n).drop t) (a := tie)
    have eq := congrArg (List.count tie) (List.take_append_drop t (x.val.take n))
    simp only [List.length_drop, List.length_take, x.property, Nat.min_eq_left le] at h
    rw [List.count_append, List.take_take, Nat.min_eq_left lt.le] at eq
    dsimp only [z]
    omega
  have near := (reg _ _ order bound possible).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (Nat.cast_le.mpr diff)) ha)
  have far := (reg 0 _ (Nat.zero_le _) bound possible)
  rw [show c.offset m θ 0 = 0 by simp [offset], zero_sub, abs_neg, Nat.sub_zero] at far
  have big : (1 : ℝ) ≤ (n - t : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - t)
  unfold Panel.Tracks at track
  rw [Nat.cast_sub lt.le] at near big track ⊢
  have step := interpolation (Nat.cast_nonneg t) big ha near (far.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr total)) ha))
  rw [c.used_eq x t θ, c.used_eq x n θ, mul_add, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add track step)

/-- Before the serial stop both signed gaps are positive. -/
private theorem open_gap (lt : t < c.stop x) :
    (c.gap (x.val.take t) (m - t) : ℝ) =
      min ((c.atCount m : ℝ) - c.used x t)
        ((m : ℝ) + 1 - c.atCount m - t + c.used x t) := by
  have pos : 0 < c.gap (x.val.take t) (m - t) := by
    rwa [Nat.pos_iff_ne_zero, ne_eq, ← known_iff, ← stop_le_iff, Nat.not_le]
  have fit := (lt.trans_le (c.stop_le x)).le
  have len : (x.val.take t).length = t := by simp [x.property, fit]
  have sum := Vote.counts (x.val.take t)
  have h := show (x.val.take t).count win + (x.val.take t).count loss + (m - t) =
    m - (x.val.take t).count tie by omega
  simp only [gap, distance, h] at pos ⊢
  rw [Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_sub (by omega), used,
    Nat.cast_add, Nat.cast_add, Nat.cast_sub fit, Nat.cast_one]
  congr 1 <;> ring

/-- The smaller gap is concave in the two individual gaps. -/
private theorem interpolate_min {r w l t n u v D : ℝ}
    (hw : r ≤ w) (hl : r ≤ l) (ht : 0 ≤ t) (lt : t < n)
    (last : 0 ≤ min (w - v) (l - n + v))
    (approx : |u - t / n * v| ≤ D) :
    (1 - t / n) * r ≤ min (w - u) (l - t + u) + D := by
  have hn := ht.trans_lt lt
  have left := sub_nonneg.mpr (div_le_one_of_le₀ lt.le hn.le)
  have right := div_nonneg ht hn.le
  obtain ⟨yes, no⟩ := le_min_iff.mp last
  obtain ⟨low, high⟩ := abs_le.mp approx
  have eq : t / n * n = t := div_mul_cancel₀ _ hn.ne'
  rw [← sub_le_iff_le_add, le_min_iff]
  constructor
  · linarith only [high, mul_le_mul_of_nonneg_left hw left, mul_nonneg right yes]
  · linarith only [eq, low, mul_le_mul_of_nonneg_left hl left, mul_nonneg right no]

/-- Fix an open prefix of length `n`. For any earlier length `t` the
smaller gap is at least `rate · (n - t)` up to an error of order
`√(n - t)` at this specified prefix. -/
theorem progress (openAt : n < c.stop x) (ha : 0 ≤ A) (reg : c.Regular x θ A)
    (track : x.Tracks (weight θ) n t b) (lt : t < n) :
    c.rate m * (n - t : ℕ) ≤ (c.gap (x.val.take t) (m - t) : ℝ) +
      (b + 2 * A) * √(n - t : ℕ) := by
  have le := (openAt.trans_le (c.stop_le x)).le
  have hw : (c.minimum m : ℝ) ≤ c.atCount m := by rw [minimum_eq]; exact_mod_cast min_le_left _ _
  have hl : (c.minimum m : ℝ) ≤ (m : ℝ) + 1 - c.atCount m := by
    have positive : 0 < c.minimum m :=
      Nat.pos_of_ne_zero fun h => by have := (c.minimum_zero_iff x).mp h; omega
    rw [minimum_eq] at positive
    rw [← Nat.cast_add_one, ← Nat.cast_sub (by omega : c.atCount m ≤ m + 1), minimum_eq]
    exact_mod_cast min_le_right _ _
  have last := Nat.cast_nonneg (α := ℝ) (c.gap (x.val.take n) (m - n))
  rw [c.open_gap openAt] at last
  rw [c.open_gap (lt.trans openAt)]
  refine le_trans ?_ (interpolate_min hw hl (Nat.cast_nonneg _) (Nat.cast_lt.mpr lt) last
    (c.used_tracks openAt ha reg track lt))
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le t).trans_lt lt
  have bound : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
  rw [rate, Nat.cast_sub lt.le]
  calc
    _ ≤ c.minimum m / (n : ℝ) * (n - (t : ℝ)) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn bound)
      (sub_nonneg.mpr (Nat.cast_le.mpr lt.le))
    _ = _ := by field_simp

/-- Indicator of a chosen vote, for tracking a suffix count. -/
def marked (v w : Vote) : ℝ := if w = v then 1 else 0

theorem marked_bound (v w : Vote) : marked v w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold marked
  split <;> simp

theorem marked_sum (v : Vote) (xs : List Vote) :
    (xs.map (marked v)).sum = (xs.count v : ℝ) := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    by_cases h : w = v <;> simp [marked, h, ih, add_comm]

/-- The mark frequency on the full panel is slightly higher than
`ρ = count / (m + 1)`. Only the upper bound pays for the difference.
This interpolation covers both critical panels and the odd majority. -/
theorem marked_tracks {v : Vote} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (count : (x.val.count v : ℝ) = ρ * (m + 1 : ℝ)) (track : x.Tracks (marked v) m t b)
    (le : t ≤ m) :
    let u : ℝ := (m - t : ℕ)
    let y : ℝ := (x.val.drop t).count v
    ρ * u ≤ y + b * √u ∧ y ≤ ρ * u + 1 + b * √u := by
  intro u y
  unfold u y
  rcases le.eq_or_lt with eq | lt
  · subst t
    simp [List.drop_eq_nil_of_le (Nat.le_of_eq x.property)]
  unfold Panel.Tracks at track
  rw [Panel.score, Panel.score, List.take_of_length_le (Nat.le_of_eq x.property),
    marked_sum, marked_sum] at track
  have eq : ((x.val.take t).count v : ℝ) + (x.val.drop t).count v = x.val.count v := by
    exact_mod_cast (List.count_append ..).symm.trans
      (congrArg (List.count v) (List.take_append_drop t x.val))
  have hpos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le t).trans_lt lt
  have diff : (1 - t / (m : ℝ)) * x.val.count v =
      ρ * (m - t : ℕ) + (1 - t / (m : ℝ)) * ρ := by
    rw [count, Nat.cast_sub lt.le]
    field_simp
  have nn := sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr lt.le) hpos.le)
  have cost := mul_le_of_le_one_left hρ.1 (sub_le_self 1 (div_nonneg (Nat.cast_nonneg t) hpos.le))
  rw [abs_le] at track
  constructor <;> linarith only [track.1, track.2, cost, eq, diff, hρ.2, mul_nonneg nn hρ.1]

theorem critical_tracks (h : c.Critical x) (track : x.Tracks (marked (c.mark m)) m t b)
    (le : t ≤ m) :
    let u : ℝ := (m - t : ℕ)
    c.rate m * u ≤ c.remaining x t + b * √u ∧
      (c.remaining x t : ℝ) ≤ c.rate m * u + 1 + b * √u := by
  refine marked_tracks ⟨by unfold rate; positivity, by linarith [c.rate_le m]⟩ ?_ track le
  rw [h.2, rate, div_mul_cancel₀ _ (by positivity)]

end SameVerdict.Cutoff
