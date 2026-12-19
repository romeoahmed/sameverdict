module

public import SameVerdict.Rounds.Binary
public import SameVerdict.Rounds.Dyadic
public import SameVerdict.Rounds.Table

/-!
# Certificates for the deadline and mean of an odd majority

Start at a boundary tally with one more mark than non-mark. An analytic
envelope pays for the first `j` rounds. The remaining cost is a score on
a fixed suffix plus an overrun. `majority_tail` and `majority_mean`
combine the two bounds without conditioning the suffix law on success.
`majority_bounds` applies to every binary tally. `majority_offset_iff`
shows that the deadline correction cannot be reduced.
-/

public section

noncomputable section

namespace SameVerdict.Cutoff

open Finset Panel Vote Words Word

variable (c : Cutoff) {m h j e r a b : ℕ} {v : Vote} {x : Panel m}

/-- The exact sum on a boundary tally, using wins as the canonical
marks even on the losing side. -/
theorem boundary_sum (side : v ≠ tie) (binary : x.val.count tie = 0)
    (exactly : x.val.count v = c.quota m v) (e : ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ x.orbit, f (c.rounds y e) =
      binaryTotal win m (c.quota m v) (fun xs => f (suffixRounds win e xs)) := by
  have fit : x.val.count v ≤ m := List.count_le_length.trans_eq x.property
  rw [← exactly, ← binary_sign side e fit, ← x.binary_sum side binary]
  apply sum_congr rfl
  intro y hy
  have count := (mem_orbit.mp hy).count_eq
  rw [c.rounds_eq_suffixRounds side ((count _).trans binary) ((count _).trans exactly)]

/-- A strict bound on the mean of any nondecreasing cost in ℕ holds at
every binary tally if and only if it holds for the single central count.
This works for both upper certificates and counterexamples. -/
theorem majority_score_iff (majority : 2 * c.atCount m = m + 1) (e : ℕ)
    (f : ℕ → ℕ) (mono : Monotone f) (p q : ℕ) :
    (∀ y : Panel m, y.val.count tie = 0 →
      q * ∑ z ∈ y.orbit, f (c.rounds z e) < #y.orbit * p) ↔
    q * binaryTotal win m (c.atCount m) (fun xs => f (suffixRounds win e xs)) <
      m.choose (c.atCount m) * p := by
  constructor
  · intro all
    obtain ⟨y, count, binary⟩ := exists_binary (by decide : win ≠ tie)
      (show c.atCount m ≤ m by omega)
    have bound := all y binary
    rw [c.boundary_sum (by decide : win ≠ tie) binary count, y.binary_card
      (by decide : win ≠ tie) binary, count] at bound
    exact bound
  intro bound y binary
  obtain ⟨v, side, quotaEq, enough⟩ :
      ∃ v, v ≠ tie ∧ c.quota m v = c.atCount m ∧ c.quota m v ≤ y.val.count v := by
    have total := Vote.counts y.val
    rw [y.property] at total
    by_cases yes : c.atCount m ≤ y.val.count win
    · exact ⟨win, by decide, rfl, yes⟩
    exact ⟨loss, by decide, by simp [quota]; omega, by simp [quota]; omega⟩
  obtain ⟨x, count, noTies⟩ := exists_binary side (show c.quota m v ≤ m by omega)
  have sorted : (Schedule.unit m).Sorted m := fun i j _ _ => by simp only [Schedule.unit]; omega
  have cmp := c.binary_score (Schedule.unit m) side sorted noTies binary count.ge
    (count.le.trans enough) e (f := fun n => (f n : ℝ)) (fun _ _ le => Nat.cast_le.mpr (mono le))
  have nat : (∑ z ∈ y.orbit, f (c.rounds z e)) * #x.orbit ≤
      (∑ z ∈ x.orbit, f (c.rounds z e)) * #y.orbit := by exact_mod_cast cmp
  rw [c.boundary_sum side noTies count, x.binary_card side noTies, count, quotaEq] at nat
  apply Nat.lt_of_mul_lt_mul_right (a := m.choose (c.atCount m))
  linarith only [Nat.mul_le_mul_left q nat,
    Nat.mul_lt_mul_of_pos_right bound (card_pos.mpr y.orbit_nonempty)]

/-- The deadline overrun relative to a fixed suffix has a geometric
tail in blocks of 35 rounds. -/
private theorem overrun (side : v ≠ tie) (binary : x.val.count tie = 0)
    (exactly : x.val.count v = c.quota m v) (central : 2 * x.val.count v = m + 1)
    (hj : 1 ≤ j) (fit : h ≤ m) (cover : Covers m e j h) (t : ℕ) :
    (#{y ∈ x.orbit | j + suffixRounds v e (y.val.drop (m - h)) + 35 * t <
      c.rounds y e} : ℝ) ≤ x.orbit.card * (1 / 2000 * (1 / 2) ^ t) := by
  apply le_trans _ (unread_tail (v := v) x.orbit_closed
    (fun y hy => by rw [(mem_orbit.mp hy).count_eq, central]) hj cover t)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨mem, late⟩ := mem_filter.mp hy
  have perm := mem_orbit.mp mem
  refine mem_filter.mpr ⟨mem, lt_of_not_ge fun near => ?_⟩
  have done := (y.suffixRounds_le_iff v e _ fit).mp le_rfl
  have bound := c.suffix_certificate side ((perm.count_eq _).trans binary)
    ((perm.count_eq _).trans exactly) (fun i => (y.shrink v e)^[i] m)
    le_rfl (fun _ _ => (Function.iterate_succ_apply' ..).symm.le) near done
  omega

/-- Supply a fair-bit bound for the event that the fixed suffix needs
more than `r` rounds. The first-stage error costs at most `1 / 2000`. -/
theorem majority_tail (side : v ≠ tie) (binary : x.val.count tie = 0)
    (exactly : x.val.count v = c.quota m v) (central : 2 * x.val.count v = m + 1)
    (hj : 1 ≤ j) (fit : h ≤ m) (cover : Covers m e j h) (pos : 0 < b)
    (cert : FairBound (wallis m) (wallis (m - h)) h a b
      fun xs => if r < suffixRounds v e xs then 1 else 0) :
    (#{y ∈ x.orbit | j + r < c.rounds y e} : ℝ) ≤
      x.orbit.card * (1 / 2000 + a / (b : ℝ)) := by
  classical
  let f (y : Panel m) := suffixRounds v e (y.val.drop (m - h))
  let late := {y ∈ x.orbit | r < f y}
  have cmp : b * late.card ≤ a * x.orbit.card := by
    simpa only [late, f, card_filter] using cert.transfer fit x side binary central
  have tail : (late.card : ℝ) ≤ x.orbit.card * (a / (b : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, mul_comm (x.orbit.card : ℝ)]
    exact_mod_cast cmp
  have coverAll : {y ∈ x.orbit | j + r < c.rounds y e} ⊆
      {y ∈ x.orbit | j + f y + 35 * 0 < c.rounds y e} ∪ late := by
    intro y hy
    simp only [late, mem_union, mem_filter] at hy ⊢
    exact (le_or_gt (f y) r).imp (fun le => ⟨hy.1, by omega⟩) (fun lt => ⟨hy.1, lt⟩)
  apply le_trans (Nat.cast_le.mpr ((card_le_card coverAll).trans (card_union_le _ _)))
  rw [Nat.cast_add, mul_add]
  simpa only [pow_zero, mul_one] using
    add_le_add (c.overrun side binary exactly central hj fit cover 0) tail

/-- The fair-bit certificate bounds only the positive excess above `r`.
An overshoot of the first stage costs at most `35 / 1000` rounds on average. -/
theorem majority_mean (side : v ≠ tie) (binary : x.val.count tie = 0)
    (exactly : x.val.count v = c.quota m v) (central : 2 * x.val.count v = m + 1)
    (hj : 1 ≤ j) (fit : h ≤ m) (cover : Covers m e j h) (pos : 0 < b)
    (cert : FairBound (wallis m) (wallis (m - h)) h a b fun xs => suffixRounds v e xs - r) :
    ∑ y ∈ x.orbit, (c.rounds y e : ℝ) ≤
      x.orbit.card * (j + (r : ℝ) + a / (b : ℝ) + 35 / 1000) := by
  let f (y : Panel m) := suffixRounds v e (y.val.drop (m - h))
  have excess : ∑ y ∈ x.orbit, ((f y - r : ℕ) : ℝ) ≤ x.orbit.card * (a / (b : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, mul_comm (x.orbit.card : ℝ)]
    exact_mod_cast cert.transfer fit x side binary central
  let g (y : Panel m) := (c.rounds y e : ℝ) - (j + (f y : ℝ))
  have tail (t : ℕ) : (#{y ∈ x.orbit | (0 : ℝ) + 35 * t < g y} : ℝ) ≤
      x.orbit.card * (1 / 2000 * (1 / 2) ^ t) := by
    apply le_trans _ (c.overrun side binary exactly central hj fit cover t)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨mem, high⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem, ?_⟩
    unfold g at high
    change j + f y + 35 * t < _
    exact_mod_cast (show j + (f y : ℝ) + 35 * t < c.rounds y e by linarith)
  have bound := mean_of_geometric x.orbit g 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) tail
  calc
    _ ≤ ∑ y ∈ x.orbit, (g y + (j + (r : ℝ)) + (f y - r : ℕ)) := by
      apply sum_le_sum
      intro y _
      have le : (f y : ℝ) ≤ r + ((f y - r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : f y ≤ r + (f y - r))
      unfold g
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [bound, excess]

private theorem central_bounds {L : ℕ}
    (size : m ≤ 2 ^ L * (e + 1)) (pos : 1 ≤ L)
    (side : v ≠ tie) (binary : x.val.count tie = 0)
    (exactly : x.val.count v = c.quota m v) (central : 2 * x.val.count v = m + 1) :
    100 * #{y ∈ x.orbit | L + 7 < c.rounds y e} < #x.orbit ∧
    2 * ∑ y ∈ x.orbit, c.rounds y e < #x.orbit * (2 * L + 5) := by
  obtain ⟨j, b, h, hj, le, fit, cover, a, ha, risk, mean⟩ := hasSuffix majorityTable pos size
  have reps : (0 : ℝ) < #x.orbit := by exact_mod_cast card_pos.mpr x.orbit_nonempty
  unfold FairBound at risk mean
  rw [← fair_sign side e h (fun n => if b + 7 < n then 1 else 0)] at risk
  rw [← fair_sign side e h (fun n => n - (b + a))] at mean
  constructor
  · have tail := c.majority_tail (r := b + 7) (a := 93) (b := 10000)
      side binary exactly central hj fit cover (by decide) risk
    have subset : {y ∈ x.orbit | L + 7 < c.rounds y e} ⊆
        {y ∈ x.orbit | j + (b + 7) < c.rounds y e} := by
      intro y hy
      exact mem_filter.mpr ((mem_filter.mp hy).imp_right fun _ => by omega)
    have cmp := (Nat.cast_le.mpr (card_le_card subset)).trans tail
    exact_mod_cast (by linarith only [cmp, reps] :
      100 * (#{y ∈ x.orbit | L + 7 < c.rounds y e} : ℝ) < #x.orbit)
  · have cost := c.majority_mean (r := b + a) (a := 49 - 20 * a) (b := 20)
      side binary exactly central hj fit cover (by decide) mean
    rw [Nat.cast_sub (by omega : 20 * a ≤ 49)] at cost
    push_cast at cost
    have count : (j : ℝ) + b ≤ L := by exact_mod_cast le
    exact_mod_cast (by linarith only [cost, reps, mul_le_mul_of_nonneg_left count reps.le] :
      2 * ∑ y ∈ x.orbit, (c.rounds y e : ℝ) < #x.orbit * (2 * (L : ℝ) + 5))

/-- With unit prices and no binding capacity, any `L` with `m ≤ 2^L (e+1)`
gives a mean below `L + 5/2` and less than a one percent chance of needing
more than `L + 7` rounds. These inequalities count distinct orders. -/
theorem majority_bounds {L : ℕ}
    (size : m ≤ 2 ^ L * (e + 1)) (majority : 2 * c.atCount m = m + 1)
    (binary : x.val.count tie = 0) :
    100 * #{y ∈ x.orbit | L + 7 < c.rounds y e} < #x.orbit ∧
    2 * ∑ y ∈ x.orbit, c.rounds y e < #x.orbit * (2 * L + 5) := by
  have pos := card_pos.mpr x.orbit_nonempty
  by_cases zero : L = 0
  · subst L
    simp only [pow_zero, one_mul] at size
    have done (y : Panel m) : c.rounds y e ≤ 1 :=
      c.finish (i := 0) (j := 1) (by have := c.stop_le y; omega)
    have empty : {y ∈ x.orbit | 0 + 7 < c.rounds y e} = ∅ := by
      ext y
      simp only [mem_filter, notMem_empty, iff_false]
      have := done y
      omega
    rw [empty, card_empty]
    have bound := sum_le_card_nsmul x.orbit (fun y => c.rounds y e) 1 (fun y _ => done y)
    rw [Nat.nsmul_eq_mul] at bound
    omega
  have side : win ≠ tie := by decide
  obtain ⟨z, count, noTies⟩ := exists_binary side (show c.atCount m ≤ m by omega)
  obtain ⟨tail, mean⟩ := c.central_bounds (x := z) size (by omega) side
    noTies count (by rwa [count])
  have move (f : ℕ → ℕ) (mono : Monotone f) (p q : ℕ)
      (bound : q * ∑ y ∈ z.orbit, f (c.rounds y e) < #z.orbit * p) :
      q * ∑ y ∈ x.orbit, f (c.rounds y e) < #x.orbit * p := by
    rw [c.boundary_sum side noTies count, z.binary_card side noTies, count] at bound
    exact (c.majority_score_iff majority e f mono p q).mpr bound x binary
  constructor
  · have cmp := move (fun n => if L + 7 < n then 1 else 0)
      (by intro i j le; dsimp only; split_ifs <;> omega) 1 100
    simpa only [sum_boole, Nat.cast_id, mul_one] using cmp (by simpa using tail)
  · exact move id monotone_id (2 * L + 5) 2 mean

/-- A single tally gives a necessary condition on the deadline. -/
private theorem deadline_obstruction {p k : ℕ} (eq : c.atCount m = p) (fit : p ≤ m)
    (ratio : b ≤ a * 100) (witness : a * m.choose p < b * binaryTotal win m p
      (fun xs => if r < suffixRounds win e xs then 1 else 0))
    (all : ∀ x : Panel m, x.val.count tie = 0 →
      100 * #{y ∈ x.orbit | k < c.rounds y e} ≤ #x.orbit) : r < k := by
  by_contra! le
  have side : win ≠ tie := by decide
  obtain ⟨x, count, binary⟩ := exists_binary side fit
  have exactly : x.val.count win = c.quota m win := count.trans eq.symm
  have good : 100 * ∑ y ∈ x.orbit, (if r < c.rounds y e then 1 else 0) ≤ #x.orbit := by
    rw [sum_boole, Nat.cast_id]
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (all x binary)
    exact monotone_filter_right _ (fun _ _ h => le.trans_lt h)
  rw [c.boundary_sum side binary exactly e (fun t => if r < t then 1 else 0),
    x.binary_card side binary, count, ← exactly, count] at good
  apply witness.not_ge
  refine le_trans (Nat.mul_le_mul_right _ ratio) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ good

/-- Seven is the least uniform correction at 99% coverage. At zero allowance
the central tally on 1023 votes is already too slow for six. -/
theorem majority_offset_iff (k : ℕ) :
    (∀ (m e L : ℕ) (c : Cutoff) (x : Panel m), m ≤ 2 ^ L * (e + 1) →
      2 * c.atCount m = m + 1 → x.val.count tie = 0 →
      100 * #{y ∈ x.orbit | L + k < c.rounds y e} ≤ #x.orbit) ↔ 7 ≤ k := by
  constructor
  · intro all
    have late := (threshold 512).deadline_obstruction (k := 10 + k)
      (by rfl) (by decide) (by decide) central_miss
      (fun x => all 1023 0 10 _ x (by decide) (by decide))
    omega
  · intro le m e L c x size maj binary
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (c.majority_bounds size maj binary).1.le
    exact monotone_filter_right _ (fun _ _ h => by omega)

end SameVerdict.Cutoff
