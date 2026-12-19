module

public import SameVerdict.Rounds.Mean
public import SameVerdict.Sign.Regularity

/-!
# Sign tests with a margin that may grow with the panel

Only the initial quota fraction affects the leading term. The cutoff
width controls that fraction, and `center_gap` compares the exact
logarithmic center to any planned margin fraction. The theorem
`sign_minimax` bounds the worst mean directly in terms of panel size,
margin and allowance. No cutoff calculation occurs in the bounds.
-/

public section

namespace SameVerdict.Level

open Real

variable (α : Level) {m e k : ℕ}

/-- The imbalance of the two initial quotas is the specified margin plus
a nonnegative correction of order `√(m - k + 1)`. -/
theorem rate_bounds (pos : 0 < α.num) (u : ℕ) (fit : k ≤ m) :
    let gap := (1 - 2 * (α.rule u k).rate m) * (m + (1 : ℝ))
    k ≤ gap ∧ gap ≤ k + α.widthFactor * √(m - k + 1 : ℕ) := by
  intro gap
  let d := (α.rule u k).minimum m
  let D := 2 * α.critical u m k - m - k
  have width : (D : ℝ) ≤ α.widthFactor * √(m - k + 1 : ℕ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    exact_mod_cast α.margin_width pos u fit
  have bounds : 2 * d + k ≤ m + 1 ∧ m + 1 ≤ 2 * d + k + D := by
    have := α.exceeds_margin (α.critical_valid u m k)
    have := α.critical_bound u m k
    simp only [D, d, Cutoff.minimum_eq, rule]
    omega
  have lower : 2 * (d : ℝ) + k ≤ m + 1 := by exact_mod_cast bounds.1
  have upper : (m : ℝ) + 1 ≤ 2 * d + k + D := by exact_mod_cast bounds.2
  have eq : gap = m + 1 - 2 * (d : ℝ) := by
    unfold gap Cutoff.rate d
    field_simp
  constructor <;> linarith only [width, lower, upper, eq]

/-- When at least `4 C²` places remain above the margin, the smaller
quota is at least a quarter of that remaining length. This turns a
fractional margin cap directly into a positive lower bound on the rate. -/
theorem rate_floor (pos : 0 < α.num) (u : ℕ) (fit : k ≤ m)
    (room : 4 * α.widthFactor ^ 2 ≤ m - k + 1) :
    ((m - k + 1 : ℕ) : ℝ) / (4 * (m + (1 : ℝ))) ≤ (α.rule u k).rate m := by
  let n : ℝ := (m - k + 1 : ℕ)
  have high : 4 * (α.widthFactor : ℝ) ^ 2 ≤ n := by unfold n; exact_mod_cast room
  have nn : 0 ≤ n := by unfold n; positivity
  have width : 2 * α.widthFactor * √n ≤ n := by
    apply le_of_sq_le_sq _ nn
    rw [mul_pow, mul_pow, sq_sqrt nn]
    linarith only [mul_le_mul_of_nonneg_right high nn]
  have sum : n + k = (m : ℝ) + 1 := by
    unfold n
    exact_mod_cast (show m - k + 1 + k = m + 1 by omega)
  rw [div_le_iff₀ (by positivity)]
  linarith only [width, sum, (α.rate_bounds pos u fit).2]

/-- Compare the times for two geometric contractions. Both remaining
fractions lie in `[1/2, 1 - δ]`. -/
private theorem log_compare {p q δ D t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (hn : 0 ≤ D)
    (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (lp : p ≤ 1 - δ) (lq : q ≤ 1 - δ)
    (close : 2 * (p - q) ≤ D) :
    t / -log p - t / -log q ≤ D * t / δ ^ 2 := by
  have a : 0 < p := by linarith
  have b : 0 < q := by linarith
  have left : δ ≤ -log p := by linarith [log_le_sub_one_of_pos a]
  have right : δ ≤ -log q := by linarith [log_le_sub_one_of_pos b]
  have diff : log p - log q ≤ D := calc
    _ = log (p / q) := (log_div a.ne' b.ne').symm
    _ ≤ p / q - 1 := log_le_sub_one_of_pos (by positivity)
    _ ≤ D := by
      rw [sub_le_iff_le_add, div_le_iff₀ b]
      linarith only [close, mul_le_mul_of_nonneg_left hq hn]
  have l := hd.trans_le left
  have r := hd.trans_le right
  calc
    _ = (log p - log q) * t / (-log p * -log q) := by
      rw [div_sub_div _ _ l.ne' r.ne']
      ring
    _ ≤ D * t / (-log p * -log q) := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul left right hd.le l.le)

/-- Compare the exact round center with the one for a nominal margin
fraction `p`. Taking `p = 0` gives base two. Taking `p = k / (m + 1)`
removes the entire rounding term. No condition on the unsampled count is needed. -/
theorem center_gap (pos : 0 < α.num) (u : ℕ) (fit : k ≤ m) (budget : e < m)
    {δ p : ℝ} (hd : 0 < δ) (rate : δ ≤ (α.rule u k).rate m)
    (hp : 0 ≤ p) (room : 2 * δ + p ≤ 1) :
    let M := (m : ℝ) + 1
    let t := log ((m : ℝ) / (e + 1 : ℕ))
    |(α.rule u k).logRounds m e - t / -log ((1 + p) / 2)| ≤
      (|k - p * M| + α.widthFactor * √(m - k + 1 : ℕ)) / M * t / δ ^ 2 := by
  intro M t
  let q := 1 - (α.rule u k).rate m
  let y := (1 + p) / 2
  let D := (|(k : ℝ) - p * M| + α.widthFactor * √(m - k + 1 : ℕ)) / M
  have ht : 0 ≤ t := log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast budget))
  have nn : 0 ≤ D := by unfold D M; positivity
  have qm : 1 / 2 ≤ q := by unfold q; linarith [(α.rule u k).rate_le m]
  have ym : 1 / 2 ≤ y := by unfold y; linarith
  have ql : q ≤ 1 - δ := by unfold q; linarith
  have yl : y ≤ 1 - δ := by unfold y; linarith
  have close : |2 * (q - y)| ≤ D := by
    have mp : 0 < M := by unfold M; positivity
    unfold D
    rw [le_div_iff₀ mp, ← show |2 * (q - y) * M| = |2 * (q - y)| * M by
      rw [abs_mul, abs_of_pos mp]]
    have gap := α.rate_bounds pos u fit
    have err := abs_le.mp (le_refl |(k : ℝ) - p * M|)
    dsimp only [M, q, y] at *
    rw [abs_le]
    constructor <;> linarith only [gap, err, mul_nonneg
      (Nat.cast_nonneg (α := ℝ) α.widthFactor) (sqrt_nonneg ((m - k + 1 : ℕ) : ℝ))]
  change |t / -log q - t / -log y| ≤ D * t / δ ^ 2
  rw [abs_sub_le_iff]
  exact ⟨log_compare hd ht nn qm ym ql yl (abs_le.mp close).2,
    log_compare hd ht nn ym qm yl ql (by linarith [(abs_le.mp close).1])⟩

/-- A uniform bound for the error when we center the logarithmic
estimate at the actual margin fraction. The correction is one-sided. -/
private theorem margin_center (pos : 0 < α.num) (u : ℕ) (fit : k ≤ m) (budget : e < m)
    {δ : ℝ} (hd : 0 < δ) (rate : δ ≤ (α.rule u k).rate m)
    (cap : (k : ℝ) / (m + 1 : ℝ) + 2 * δ ≤ 1) :
    let p := (k : ℝ) / (m + 1 : ℝ)
    let center := log ((m : ℝ) / (e + 1 : ℕ)) / -log ((1 + p) / 2)
    (α.rule u k).logRounds m e ∈ Set.Icc center (center + α.widthFactor / δ ^ 2) := by
  intro p center
  let M := (m : ℝ) + 1
  let t := log ((m : ℝ) / (e + 1 : ℕ))
  have mp : 0 < M := by unfold M; positivity
  have pn : 0 ≤ p := by unfold p; positivity
  have pm : p * M = k := div_mul_cancel₀ _ mp.ne'
  have ht : 0 ≤ t := log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast budget))
  change p + 2 * δ ≤ 1 at cap
  constructor
  · have close : p ≤ 1 - 2 * (α.rule u k).rate m :=
      (div_le_iff₀ mp).mpr (α.rate_bounds pos u fit).1
    have cmp := log_compare (p := (1 + p) / 2) (q := 1 - (α.rule u k).rate m)
      hd ht le_rfl (by linarith) (by linarith [(α.rule u k).rate_le m])
      (by linarith) (by linarith) (by linarith)
    simpa only [zero_mul, zero_div, sub_nonpos, center, Cutoff.logRounds, t] using cmp
  have gap := (abs_le.mp (α.center_gap pos u fit budget hd rate pn (by linarith))).2
  change (α.rule u k).logRounds m e - center ≤
    (|k - p * M| + α.widthFactor * √(m - k + 1 : ℕ)) / M * t / δ ^ 2 at gap
  rw [pm, sub_self, abs_zero, zero_add] at gap
  have ht' : t ≤ √M := calc
    _ ≤ log M := by
      have one : (1 : ℝ) ≤ (e + 1 : ℕ) := by simp
      have mpos : 0 < m := by omega
      exact log_le_log (by positivity)
        ((div_le_self (Nat.cast_nonneg m) one).trans (by unfold M; linarith))
    _ ≤ √M := by
      have h := log_le_sub_one_of_pos (show 0 < √M / 2 by positivity)
      rw [log_div (by positivity) (by norm_num), log_sqrt mp.le] at h
      linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have prod : √(m - k + 1 : ℕ) * t ≤ M :=
    (mul_le_mul (sqrt_le_sqrt (by unfold M; exact_mod_cast
      (show m - k + 1 ≤ m + 1 by omega))) ht' ht (sqrt_nonneg _)).trans_eq (mul_self_sqrt mp.le)
  rw [add_comm, ← sub_le_iff_le_add]
  apply gap.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ mp, mul_assoc]
  exact mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg _)

/-- For a conditional sign test the worst mean over all shuffled panels
lies within a bounded distance of the center for base `2 / (1 + k/(m+1))`.
The constants are uniform in the unsampled population and the allowance.
By `Order.minimax` no admissible choice of IDs improves this worst mean. -/
theorem sign_minimax (pos : 0 < α.num) (u : ℕ) (fit : k ≤ m) (budget : e < m)
    (room : 4 * α.widthFactor ^ 2 ≤ m - k + 1) {δ : ℝ} (hd : 0 < δ)
    (cap : (k : ℝ) / (m + 1 : ℝ) + 4 * δ ≤ 1) :
    let p := (k : ℝ) / (m + 1 : ℝ)
    let center := log ((m : ℝ) / (e + 1 : ℕ)) / -log ((1 + p) / 2)
    worstMean (panels m) (panels_nonempty m) (fun x => ((α.rule u k).rounds x e : ℝ)) ∈
      Set.Icc (center - log (Cutoff.criticalFactor δ e meanExponent) / δ)
        (center + α.widthFactor / δ ^ 2 + 4 +
          Cutoff.roundOverhead δ α.modulus meanExponent / (e + 1 : ℕ)) := by
  intro p center
  have rate : δ ≤ (α.rule u k).rate m := by
    apply le_trans _ (α.rate_floor pos u fit room)
    rw [le_div_iff₀ (by positivity)]
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at cap
    have eq : ((m - k + 1 : ℕ) : ℝ) + k = m + 1 := by
      exact_mod_cast (show m - k + 1 + k = m + 1 by omega)
    linarith only [cap, eq]
  obtain ⟨x, hx⟩ := (α.rule u k).critical_nonempty m
  have bounds := (α.rule u k).worstMean_bounds hd rate budget
    (by constructor <;> norm_num : (1 : ℝ) / 2 ∈ Set.Icc 0 1) (by positivity)
    (fun y _ => α.regular pos u k y) (mem_panels x) (by simpa using hx)
  have shift := α.margin_center pos u fit budget hd rate (by linarith)
  exact ⟨(sub_le_sub shift.1 le_rfl).trans bounds.1,
    bounds.2.trans (add_le_add (add_le_add shift.2 le_rfl) le_rfl)⟩

end SameVerdict.Level
