module

public import SameVerdict.Rounds.Serial

/-!
# Closed form for the last round at unit prices

With no allowance or capacity limit, a least path takes one step of
size d, moves by w up to its pivot, then by one to the stop. Maximizing
over all pivots only requires checking the two endpoints.
-/

@[expose] public section

namespace SameVerdict

open Schedule

variable {m d s u w q p h y r : Nat}

namespace Quota

/-- Sharp round bound when the deciding side starts at `q` and its opponent
falls from `p` to `h`. For `q > 0` and `1 ≤ h ≤ p` the bound is
`max(⌈q/h⌉, ⌈q/p⌉ + p - h)`. -/
def slowest (q p h : Nat) : Nat :=
  if q = 0 then 0 else max ((q - 1) / h) ((q - 1) / p + (p - h)) + 1

/-- On an interval, ⌊n/y⌋ + y is largest at an endpoint. Compare
rectangles with the same perimeter and use the smaller side as divisor. -/
private theorem endpoints (n : Nat) (pos : 0 < h) (lo : h ≤ y) (hi : y ≤ p) :
    n / y + y ≤ max (n / h + h) (n / p + p) := by
  have fit := Nat.div_mul_le_self n y
  by_cases long : h ≤ n / y
  · have le : n / y + (y - h) ≤ n / h := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      have area := Nat.mul_le_mul_right (y - h) long
      have := Nat.mul_le_mul_left (n / y) lo
      rw [Nat.mul_sub, Nat.mul_sub] at area
      rw [Nat.add_mul, Nat.mul_comm (y - h), Nat.mul_sub]
      omega
    omega
  · have le : n / y - (p - y) ≤ n / p := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
      have area := Nat.mul_le_mul_left (p - y) (by omega : n / y ≤ p)
      rw [Nat.mul_comm (p - y) (n / y), Nat.mul_sub] at area
      rw [Nat.sub_mul]
      omega
    omega

/-- Once the residue covers ⌈q/p⌉, the slow end becomes linear in the
serial stop. The saving over fixed batches is then constant. -/
theorem slowest_of_residue (pos : 0 < q) (le : h ≤ p) (fit : (q - 1) / p + 1 ≤ h) :
    slowest q p h = (q - 1) / p + 1 + (p - h) := by
  let k := (q - 1) / p + 1
  have live := Nat.lt_of_lt_of_le (Nat.succ_pos _) fit
  have full : q - 1 < k * p := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mp (Nat.lt_succ_self _)
  have area : k * p ≤ (k + (p - h)) * h := by
    have := Nat.mul_le_mul_left (p - h) fit
    rw [Nat.mul_comm (p - h) (_ + 1), Nat.mul_sub] at this
    rw [Nat.add_mul k]
    unfold k
    omega
  have := (Nat.div_lt_iff_lt_mul live).mpr (Nat.lt_of_lt_of_le full area)
  unfold k at this
  rw [slowest, ite_eq_right (by omega)]
  omega

end Quota

namespace Cutoff

/-- Round count along a least path with positive width. -/
private theorem anchor_time (path : StopPath m d s (anchor d s u w))
    (pos : 0 < w) (small : w ≤ d) (le : d ≤ u) (fit : u ≤ s) :
    (unit m).time s 0 (anchor d s u w) = 1 + (u - d + w - 1) / w + (s - u) := by
  let k := (u - d + w - 1) / w
  let a := anchor d s u w
  let run := (unit m).reach s 0 a
  have step (i : Nat) : run (i + 1) = a (run i) := by
    change (unit m).endpoint s 0 i (run i) (a (run i)) = _
    rw [endpoint_of_unit_price _ (fun _ _ => rfl)]
    have := path.fit
    simp only [unit, a, anchor]
    omega
  have before (i : Nat) (lt : i < k) : d + i * w < u := by
    have area := (Nat.le_div_iff_mul_le pos).mp lt
    rw [Nat.succ_mul] at area
    omega
  have hit : u ≤ d + k * w := by
    have area := (Nat.div_lt_iff_lt_mul pos).mp (show (u - d + w - 1) / w < k + 1 from
      Nat.lt_succ_self k)
    rw [Nat.succ_mul] at area
    omega
  have first (i : Nat) (hi : i ≤ k) : run (i + 1) = min u (d + i * w) := by
    induction i with
    | zero =>
      rw [step, show run 0 = 0 from rfl, Nat.zero_mul]
      unfold a anchor
      omega
    | succ i ih =>
      have := before i hi
      rw [step, ih (by omega), Nat.succ_mul]
      unfold a anchor
      omega
  have last (i : Nat) : run (k + 1 + i) = min s (u + i) := by
    induction i with
    | zero =>
      rw [Nat.add_zero, first k (Nat.le_refl _)]
      omega
    | succ i ih =>
      rw [← Nat.add_assoc, step, ih]
      unfold a anchor
      omega
  suffices done : ∀ i, (unit m).time s 0 (anchor d s u w) ≤ i ↔
      1 + k + (s - u) ≤ i from
    Nat.le_antisymm ((done _).mpr (Nat.le_refl _)) ((done _).mp (Nat.le_refl _))
  intro i
  rw [time_le_iff _ path]
  change s ≤ run i ↔ 1 + k + (s - u) ≤ i
  rcases Nat.lt_or_ge i (k + 1) with lt | ge
  · cases i with
    | zero => rw [show run 0 = 0 from rfl]; omega
    | succ i =>
      rw [first _ (by omega)]
      have := before i (by omega)
      omega
  · have endAt := last (i - (k + 1))
    rw [Nat.add_sub_of_le ge] at endAt
    omega

variable (c : Cutoff)

/-- Last possible round for any feasible serial record, at unit prices,
zero allowance and unlimited capacity. -/
def latest (m s : Nat) (v : Bool) : Nat :=
  let q := c.deciding m v
  Quota.slowest q (m + 1 - q) (m + 1 - s)

private theorem pivot_time (z : Panel m) (ok : c.Pivot m (c.stop z) (c.approve z.val) u)
    (pos : 0 < c.deciding m (c.approve z.val)) :
    (unit m).time (c.stop z) 0 (c.lower m (c.stop z) u) =
      1 + (c.deciding m (c.approve z.val) - 1) / (m + 1 - u) + (c.stop z - u) := by
  have d := c.minimum_deciding m (c.approve z.val)
  have fit := c.stop_le z
  have p := c.lower_path z ok
  obtain ⟨le, hi, init⟩ := ok
  rw [lower, anchor_time p (by omega) (Nat.min_le_left ..) (by omega) hi]
  by_cases small : 2 * c.deciding m (c.approve z.val) ≤ m + 1
  · specialize init small
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  · rw [Nat.min_eq_right (show m + 1 - u ≤ c.minimum m by omega),
      show u - c.minimum m + (m + 1 - u) = c.deciding m (c.approve z.val) by omega]

/-- The closed form is both an upper bound and attainable. -/
theorem latest_iff (z : Panel m) (r : Nat) :
    (∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      r ≤ c.rounds x 0) ↔ r ≤ c.latest m (c.stop z) (c.approve z.val) := by
  let q := c.deciding m (c.approve z.val)
  have fit := c.stop_le z
  have le : q ≤ c.stop z := c.quota_le_stop z
  rw [c.slow_at_stop_iff z (unit m) 0 r]
  change _ ↔ r ≤ Quota.slowest q (m + 1 - q) (m + 1 - c.stop z)
  have first : c.Pivot m (c.stop z) (c.approve z.val) q := ⟨Nat.le_refl _, le, fun _ => rfl⟩
  by_cases zero : q = 0
  · have start := c.minimum_deciding m (c.approve z.val)
    have stop : c.stop z = 0 := (c.minimum_zero_iff z).mp (by unfold q at zero; omega)
    rw [Quota.slowest, ite_eq_left zero]
    constructor
    · rintro ⟨u, ok, late⟩
      exact Nat.le_trans late ((time_le_iff _ (c.lower_path z ok)).mpr (by rw [stop]; omega))
    · exact fun late => ⟨_, first, Nat.le_trans late (Nat.zero_le _)⟩
  have pos : 0 < q := by omega
  have live : 0 < m + 1 - c.stop z := by omega
  constructor
  · rintro ⟨u, ok, late⟩
    rw [c.pivot_time z ok pos] at late
    have a : q ≤ u := ok.1
    have b := ok.2.1
    have := Quota.endpoints (q - 1) live
      (show m + 1 - c.stop z ≤ m + 1 - u by omega) (show m + 1 - u ≤ m + 1 - q by omega)
    rw [Quota.slowest, ite_eq_right zero]
    unfold q at *
    omega
  · intro late
    by_cases small : q ≤ m + 1 - q
    · refine ⟨q, first, ?_⟩
      rw [c.pivot_time z first pos]
      have short := Nat.div_eq_of_lt (show q - 1 < m + 1 - q by omega)
      rw [Quota.slowest_of_residue pos (by omega) (by rwa [short]), short] at late
      rw [short]
      omega
    have last : c.Pivot m (c.stop z) (c.approve z.val) (c.stop z) :=
      ⟨le, Nat.le_refl _, by unfold q at small; omega⟩
    rw [Quota.slowest, ite_eq_right zero] at late
    suffices r ≤ (unit m).time (c.stop z) 0 (c.lower m (c.stop z) q) ∨
        r ≤ (unit m).time (c.stop z) 0 (c.lower m (c.stop z) (c.stop z)) from
      this.elim (fun h => ⟨_, first, h⟩) fun h => ⟨_, last, h⟩
    rw [c.pivot_time z first pos, c.pivot_time z last pos]
    unfold q at *
    omega

/-- Exact support at unit prices with no extra purchases and unlimited capacity. -/
theorem unit_rounds_at_stop_iff (z : Panel m) (r : Nat) :
    (∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      c.rounds x 0 = r) ↔
    c.stop z ≤ (unit m).fastest m (c.minimum m) 0 r ∧
      r ≤ c.latest m (c.stop z) (c.approve z.val) := by
  rw [c.rounds_at_stop_iff z (unit m) (.inr fun _ => Nat.le_refl _) 0,
    ← c.latest_iff, c.slow_at_stop_iff z (unit m)]

end Cutoff

end SameVerdict
