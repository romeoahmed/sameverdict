module

public import SameVerdict.Rounds.Certificates
public import SameVerdict.Rounds.Envelope

/-!
# From finitely many suffix checks to every panel size

If `m ≤ 2^L (e + 1)`, split the budget of `L` rounds into `j` initial
batches and `b` suffix batches. A suffix of length `h` must cover the
first stage and carry both fair-bit bounds. At zero allowance we keep
a longer suffix and use the smaller likelihood ratio on large panels.
-/

public section

noncomputable section

namespace SameVerdict.Panel

open Real Words

variable {m L j b e : ℕ}

/-- A single suffix length works for both the mean and the tail. -/
@[expose] def HasSuffix (m e L : ℕ) : Prop :=
  ∃ j b h, 1 ≤ j ∧ j + b ≤ L ∧ h ≤ m ∧ Covers m e j h ∧
    SuffixCheck h e b (wallis m) (wallis (m - h))

/-- For a single initial batch, the remaining length is at most half.
This includes short horizons where a deterministic bound suffices. -/
private theorem initial (table : MajorityTable)
    (size : m ≤ 2 ^ (b + 1) * (e + 1)) (zero : e = 0 → b ≤ 10)
    (pos : 0 < e → 2 ^ b * (e + 1) ≤ 64) : HasSuffix m e (b + 1) := by
  refine ⟨1, b, m / 2, le_rfl, by omega, by omega, Or.inl (by omega), ?_⟩
  have short : m / 2 ≤ 2 ^ b * (e + 1) := by
    rw [pow_succ', mul_assoc] at size
    omega
  by_cases small : b ≤ 2
  · apply SuffixCheck.short _ _ _
    have : 2 ^ b ≤ b + 2 := by
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals decide
    exact short.trans (Nat.mul_le_mul_right _ this)
  have cap : SuffixCheck (2 ^ b * (e + 1)) e b 2 1 := by
    by_cases free : e = 0
    · subst e
      simpa using table.first b (by omega) (zero rfl)
    exact table.small e b (by omega) (by omega) (pos (by omega))
  exact cap.restrict short le_rfl (by decide) (by unfold wallis; omega)

private theorem offset_bounds (j : ℕ) : 0 ≤ offset j ∧ offset j ≤ 29 / 5 := by
  unfold offset
  split_ifs <;> norm_num

private theorem scale {u : ℕ} (size : m ≤ 2 ^ j * u) :
    (m : ℝ) / 2 ^ j ≤ u := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast size

/-- With no allowance, keep ten binary scales for counting. A tangent
bound on the squared radius also bounds the Wallis ratio. -/
private theorem large (table : MajorityTable) (two : 2 ≤ j)
    (size : m ≤ 2 ^ j * 1024) (below : 2 ^ (j + 9) < m) :
    HasSuffix m 0 (j + 10) := by
  let x := (m : ℝ) / 2 ^ j
  let h := ⌊(√x + offset j) ^ 2⌋₊
  have nn : 0 ≤ x := by unfold x; positivity
  have upper : x ≤ 1024 := by simpa [x] using scale size
  have root : √x ≤ 32 := (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have fit : (h : ℝ) ≤ (√x + offset j) ^ 2 := Nat.floor_le (sq_nonneg _)
  have tangent : (h : ℝ) ≤ 6 / 5 * x + 6 * offset j ^ 2 := by
    linarith only [fit, sq_sqrt nn, sq_nonneg (√x - 5 * offset j)]
  have times (i : ℕ) (le : i ≤ j) : (2 : ℝ) ^ i * x ≤ m := calc
    _ ≤ (2 : ℝ) ^ j * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) nn
    _ = _ := mul_div_cancel₀ _ (by positivity)
  have bottom (i : ℕ) (le : i ≤ j) : 2 ^ i * 512 < (m : ℝ) := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_add]
    exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right le 9)) below
  have room : h ≤ 1428 := by
    have sq := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (offset_bounds j).1)
      (add_le_add root (offset_bounds j).2) 2
    have lt : (h : ℝ) < 1429 := by linarith only [fit, sq]
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  have cover : Covers m 0 j h := by
    right
    simp only [Nat.add_zero, Nat.cast_add_one, Nat.cast_zero, zero_add, mul_one]
    exact ⟨upper, Nat.lt_floor_add_one _⟩
  have bound : h ≤ m := by
    have low := bottom 2 two
    exact_mod_cast (by linarith [show (h : ℝ) ≤ 1428 by exact_mod_cast room] : (h : ℝ) ≤ m)
  refine ⟨j, 10, h, by omega, le_rfl, bound, cover, ?_⟩
  by_cases near : j ≤ 3
  · have eq : offset j = 3 := by simp [offset, show ¬j ≤ 1 by omega, near]
    rw [eq] at fit tangent
    have short : h ≤ 1225 := by
      exact_mod_cast (by linarith only [fit, root, sq_sqrt nn, upper] : (h : ℝ) ≤ 1225)
    have ratio : 3 * h + 2 ≤ m := by
      exact_mod_cast (by linarith only [tangent, times 2 two, bottom 2 two] :
        3 * (h : ℝ) + 2 ≤ m)
    exact table.near.restrict short le_rfl (by decide) (by unfold wallis; omega)
  · have four : 4 ≤ j := by omega
    have eq : offset j = 29 / 5 := by simp [offset, show ¬j ≤ 1 by omega, near]
    rw [eq] at tangent
    have ratio : 9 * h + 8 ≤ m := by
      exact_mod_cast (by linarith only [tangent, times 4 four, bottom 4 four] :
        9 * (h : ℝ) + 8 ≤ m)
    exact table.far.restrict room le_rfl (by decide) (by unfold wallis; omega)

private theorem zero_allowance (table : MajorityTable) (pos : 1 ≤ L) (size : m ≤ 2 ^ L) :
    HasSuffix m 0 L := by
  induction L with
  | zero => omega
  | succ b ih =>
    by_cases short : b ≤ 10
    · exact initial table (by simpa using size) (fun _ => short) (by omega)
    by_cases fits : m ≤ 2 ^ b
    · obtain ⟨j, i, h, hj, le, rest⟩ := ih (by omega) fits
      exact ⟨j, i, h, hj, by omega, rest⟩
    let j := b - 9
    have eq : b = j + 9 := by omega
    rw [eq, Nat.add_assoc, pow_add] at size
    rw [eq] at fits
    rw [eq]
    exact large table (by omega) size (by omega)

/-- Count the first scale at which the remaining length exceeds 64. -/
private theorem first_scale (pos : 0 < e) (small : e + 1 < 64)
    (large : 64 < 2 ^ L * (e + 1)) :
    ∃ b ≤ L, 1 ≤ b ∧ b ≤ 6 ∧ 64 / 2 ^ b ≤ e ∧ 2 ^ b * (e + 1) ≤ 128 := by
  have some : ∃ i, 64 < 2 ^ i * (e + 1) := ⟨L, large⟩
  let b := Nat.find some
  have high : 64 < 2 ^ b * (e + 1) := Nat.find_spec some
  have start : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega, pow_zero, one_mul] at high
    omega
  have prev := Nat.find_min some (show b - 1 < b by omega)
  refine ⟨b, Nat.find_min' some large, start, Nat.find_min' some ?_, ?_, ?_⟩
  · norm_num
    omega
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [mul_comm]; exact high))
  · rw [show b = b - 1 + 1 by omega, pow_succ', mul_assoc]
    omega

private theorem counted (table : MajorityTable) (pos : 0 < e)
    (hj : 1 ≤ j) (hb : 1 ≤ b) (le : b ≤ 6) (more : 64 / 2 ^ b ≤ e)
    (size : m ≤ 2 ^ j * 128) : HasSuffix m e (j + b) := by
  let h := min (m / 2) 292
  refine ⟨j, b, h, hj, le_rfl, by omega, ?_, (table.positive b hb le).restrict
    (by omega) more (by decide) (by unfold wallis; omega)⟩
  by_cases half : m / 2 ≤ 292
  · exact Or.inl (by omega)
  have upper : (m : ℝ) / 2 ^ j ≤ 128 := by simpa using scale size
  have root : √((m : ℝ) / 2 ^ j) ≤ 34 / 3 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have sq := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (offset_bounds j).1)
    (add_le_add root (offset_bounds j).2) 2
  have low : (294 : ℝ) ≤ (h + e + 1 : ℕ) := by
    exact_mod_cast (show 294 ≤ h + e + 1 by omega)
  have one : (1 : ℝ) ≤ (e + 1 : ℕ) := by simp
  exact Or.inr ⟨by linarith only [upper, one], by linarith only [sq, low]⟩

/-- A large allowance absorbs the entire suffix in two further batches. -/
private theorem two_more (pos : 1 ≤ L) (size : m ≤ 2 ^ L * (e + 1))
    (large : 64 ≤ e + 1) : HasSuffix m e L := by
  let E : ℝ := (e + 1 : ℕ)
  let h := min (m / 2) (2 * (e + 1))
  refine ⟨L, 0, h, pos, le_rfl, by omega, ?_, SuffixCheck.short (by omega) ..⟩
  by_cases half : m / 2 ≤ 2 * (e + 1)
  · exact Or.inl (by omega)
  have bound : (m : ℝ) / 2 ^ L ≤ E := scale size
  have big : 64 ≤ E := by unfold E; exact_mod_cast large
  have root : 8 ≤ √E := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have small : √((m : ℝ) / 2 ^ L) + offset L ≤ 69 / 40 * √E := by
    linarith only [sqrt_le_sqrt bound, root, (offset_bounds L).2]
  have sq := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (offset_bounds L).1) small 2
  have total : ((h + e + 1 : ℕ) : ℝ) = 3 * E := by
    unfold E
    exact_mod_cast (show h + e + 1 = 3 * (e + 1) by omega)
  rw [mul_pow, sq_sqrt (by linarith)] at sq
  exact Or.inr ⟨by linarith only [bound, big], by linarith only [sq, total, big]⟩

/-- The finite table suffices at every positive binary scale. The
hypothesis on `L` is an upper bound, so no real logarithm is needed. -/
theorem hasSuffix (table : MajorityTable) (pos : 1 ≤ L) (size : m ≤ 2 ^ L * (e + 1)) :
    HasSuffix m e L := by
  by_cases zero : e = 0
  · subst e
    exact zero_allowance table pos (by simpa using size)
  by_cases large : 64 ≤ e + 1
  · exact two_more pos size large
  obtain _ | L := L
  · omega
  by_cases small : 2 ^ L * (e + 1) ≤ 64
  · exact initial table size (by omega) (fun _ => small)
  obtain ⟨b, fit, hb, le, more, limit⟩ := first_scale (by omega : 0 < e)
    (by omega) (Nat.lt_of_not_le small)
  let j := L + 1 - b
  rw [show L + 1 = j + b by omega, pow_add, mul_assoc] at size
  rw [show L + 1 = j + b by omega]
  exact counted table (by omega) (by omega) hb le more (size.trans (Nat.mul_le_mul_left _ limit))

end SameVerdict.Panel
