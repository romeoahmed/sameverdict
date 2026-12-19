module

public import SameVerdict.Counting.Draw
public import SameVerdict.Counting.Intervals
public import SameVerdict.Rounds.Serial

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recovering round distributions from serial logs

With only the stop and verdict, interval matching characterizes every
possible histogram. With ties through the stop and a uniform draw, a
common population factor cancels from the conditional law of rounds
and purchases. A converse tests whether a coarser log also suffices.
-/

@[expose] public section

namespace SameVerdict.Cutoff

open Finset

variable (c : Cutoff) {m : ℕ} (z : Panel m) (S : Schedule) (e : ℕ)

/-- Possible completion rounds after retaining only stop and verdict. -/
def possibleRounds : Finset ℕ :=
  ((panels m).filter fun x =>
    c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z).image fun x => c.rounds x e S

theorem mem_possibleRounds (r : ℕ) :
    r ∈ c.possibleRounds z S e ↔ ∃ x : Panel m,
      c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧ c.rounds x e S = r := by
  simp only [possibleRounds, mem_image, mem_filter, mem_panels, true_and, and_assoc]

theorem possibleRounds_interval (stable : S.Stable m) (a : ℕ)
    (ha : a ∈ c.possibleRounds z S e) (b : ℕ) (hb : b ∈ c.possibleRounds z S e) :
    Icc a b ⊆ c.possibleRounds z S e := by
  obtain ⟨x, _, stop, early⟩ := (c.mem_possibleRounds z S e _).mp ha
  obtain ⟨y, yes, hit, late⟩ := (c.mem_possibleRounds z S e _).mp hb
  intro r hr
  obtain ⟨lo, hi⟩ := mem_Icc.mp hr
  rw [mem_possibleRounds, c.rounds_at_stop_iff _ _ stable, ← c.slow_at_stop_iff]
  exact ⟨stop ▸ c.fastest_bound x S e r (early.trans_le lo), y, yes, hit, hi.trans_eq late.symm⟩

/-- Containment in a round interval takes two checkpoint lookups.
The test is exact even if the set of attainable rounds has gaps. -/
theorem possibleRounds_subset_iff (a b : ℕ) :
    c.possibleRounds z S e ⊆ Icc a b ↔
    (a = 0 ∨ S.fastest m (c.minimum m) e (a - 1) < c.stop z) ∧
    c.stop z ≤ c.guaranteed m (c.approve z.val) S e b := by
  rw [← c.guaranteed_iff]
  constructor
  · intro sub
    have bounds (x : Panel m) (yes : c.approve x.val = c.approve z.val)
        (hit : c.stop x = c.stop z) :=
      mem_Icc.mp (sub ((c.mem_possibleRounds z S e _).mpr ⟨x, yes, hit, rfl⟩))
    refine ⟨?_, fun x h k => (bounds x h k).2⟩
    obtain ⟨x, yes, hit, fast⟩ := c.fast_at_stop z
    have lo := (bounds x yes hit).1
    have test := fast S e (a - 1)
    omega
  · rintro ⟨first, last⟩ r hr
    obtain ⟨x, yes, hit, rfl⟩ := (c.mem_possibleRounds z S e r).mp hr
    refine mem_Icc.mpr ⟨?_, last x yes hit⟩
    have test := c.fastest_bound x S e (a - 1)
    omega

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Can a proposed histogram of completion rounds come from these serial
stops and verdicts? Only the two checkpoint sequences are needed. The
permutation pairs each entry with a slot, including repeated times. -/
theorem histogram_iff (z : ι → Panel m) (stable : S.Stable m) (t : ι → ℕ) :
    (∃ π : Equiv.Perm ι, ∀ i, ∃ x : Panel m,
      c.approve x.val = c.approve (z i).val ∧ c.stop x = c.stop (z i) ∧
        c.rounds x e S = t (π i)) ↔
    ∀ a b, #{i | (a = 0 ∨ S.fastest m (c.minimum m) e (a - 1) < c.stop (z i)) ∧
      c.stop (z i) ≤ c.guaranteed m (c.approve (z i).val) S e b} ≤
      #{j | a ≤ t j ∧ t j ≤ b} := by
  simpa only [mem_possibleRounds, possibleRounds_subset_iff, mem_Icc] using
    match_intervals_iff (fun i => c.possibleRounds (z i) S e) t
      (fun i => c.possibleRounds_interval (z i) S e stable)

/-- A law on rounds fits the log precisely when each interval has
enough probability mass for all records confined to it. -/
theorem law_iff (z : ι → Panel m) (stable : S.Stable m) (t : κ → ℕ)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (total : ∑ i, p i = ∑ j, q j) :
    (∃ w, Allocation (fun i => univ.filter fun j => t j ∈ c.possibleRounds (z i) S e) p w ∧
        ∀ j, ∑ i, w i j = q j) ↔
    ∀ a b, (∑ i with (a = 0 ∨ S.fastest m (c.minimum m) e (a - 1) < c.stop (z i)) ∧
        c.stop (z i) ≤ c.guaranteed m (c.approve (z i).val) S e b, p i) ≤
      ∑ j with a ≤ t j ∧ t j ≤ b, q j := by
  classical
  simpa only [possibleRounds_subset_iff, mem_Icc] using
    allocate_intervals_iff (fun i => c.possibleRounds (z i) S e) t hp hq total
      (fun i => c.possibleRounds_interval (z i) S e stable)

end SameVerdict.Cutoff

namespace SameVerdict.Words

open Finset

/-- Equality for every population of a fixed size is equivalent to equality
within each prefix histogram. To test a proposed conditional probability,
use a scaled event indicator and a scaled record indicator as f and g. -/
theorem draws_eq_iff_totals {s N : ℕ} (fit : s ≤ N) (f g : List Vote → ℕ) :
    (∀ w z l, w + z + l = N → draws f s w z l = draws g s w z l) ↔
      ∀ a z, a + z ≤ s → total f s a z = total g s a z := by
  simp only [draws_by_counts]
  constructor
  · intro all a z le
    -- Pad with losses. Every other feasible cell has fewer wins plus ties.
    induction rank : a + z using Nat.strong_induction_on generalizing a z with
    | ind n ih =>
      let h := s - z
      let l := N - (a + z)
      have row := all a z l (by unfold l; omega)
      have off (j : ℕ) (hj : j ≤ s) (b : ℕ) (hb : b ≤ j) (ne : j ≠ h ∨ b ≠ a) :
          total f s b (s - j) * (a.descFactorial b * z.descFactorial (s - j) *
            l.descFactorial (j - b)) =
          total g s b (s - j) * (a.descFactorial b * z.descFactorial (s - j) *
            l.descFactorial (j - b)) := by
        by_cases wins : a < b
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr wins]
        by_cases ties : z < s - j
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr ties]
        rw [ih _ (by unfold h at ne; omega) b (s - j) (by omega) rfl]
      have line := (sum_eq_sum_iff_single (mem_range_succ_iff.mpr (show h ≤ s by omega))
        (fun j hj ne => sum_congr rfl fun b hb =>
          off j (mem_range_succ_iff.mp hj) b (mem_range_succ_iff.mp hb) (.inl ne))).mp row
      have cell := (sum_eq_sum_iff_single (mem_range_succ_iff.mpr (show a ≤ h by omega))
        (fun b hb ne => off h (by omega) b (mem_range_succ_iff.mp hb) (.inr ne))).mp line
      rw [show s - h = z by omega] at cell
      refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) cell
      all_goals apply Nat.descFactorial_pos.mpr; omega
  · intro cells w z l _
    refine sum_congr rfl fun h hh => sum_congr rfl fun a ha => ?_
    rw [cells a (s - h) (by
      simp only [mem_range_succ_iff] at hh ha
      omega)]

end SameVerdict.Words

namespace SameVerdict.Cutoff

open Vote Finset

/-- Fill the unread suffix arbitrarily. Its contents cannot affect
whether the prefix matches the record or how many rounds it takes. -/
def pad (m : ℕ) (xs : List Vote) : Panel m :=
  ⟨xs.take m ++ List.replicate (m - xs.length) loss, by simp; omega⟩

variable (c : Cutoff) {m N : ℕ} (S : Schedule) (e : ℕ) (z : Panel m) (f : ℕ → ℕ → ℕ)

/-- Give a panel weight zero unless it has the recorded entry. -/
def recorded (x : Panel m) : ℕ :=
  if c.entry x = c.entry z then f (c.rounds x e S) (c.trace S e m x) else 0

private theorem take_pad {xs : List Vote} (fit : xs.length ≤ m) :
    (pad m xs).val.take xs.length = xs := by
  simp [pad, List.take_of_length_le fit]

private theorem recorded_congr {x y : Panel m}
    (same : x.val.take (c.stop z) = y.val.take (c.stop z)) :
    c.recorded S e z f x = c.recorded S e z f y := by
  have go (u v : Panel m) (eq : u.val.take (c.stop z) = v.val.take (c.stop z))
      (hit : c.entry u = c.entry z) : c.entry v = c.entry z ∧
        c.rounds u e S = c.rounds v e S ∧ c.trace S e m u = c.trace S e m v := by
    have stop : c.stop u = c.stop z := congrArg Prod.fst hit
    obtain ⟨log, time⟩ := replay_prefix (c := c) (w := u) (z := v) (by rwa [stop])
    exact ⟨log.symm.trans hit, time S e⟩
  unfold recorded
  split
  · rename_i hit
    obtain ⟨yes, time⟩ := go x y same hit
    rw [ite_eq_left yes, time.1, time.2]
  · rename_i miss
    rw [ite_eq_right (fun hit => miss (go y x same.symm hit).1)]

/-- Count all population permutations with one serial entry, weighted
by any function of adaptive rounds and purchased units. For a deadline
probability take an indicator and divide by the count at weight one. -/
theorem replay_count (population : Panel N) (fit : m ≤ N) :
    (∑ π, c.recorded S e z f ((population.permute π).sample fit)) =
      (N - c.stop z).factorial *
        ((∑ xs ∈ words (c.stop z), c.recorded S e z f (pad m xs)) *
          Words.assignments (population.val.count win) (population.val.count tie)
            (population.val.count loss) (z.val.take (c.stop z))) := by
  have stop := c.stop_le z
  let score (xs : List Vote) := c.recorded S e z f (pad m xs)
  have pre (x : Panel N) :
      c.recorded S e z f (x.sample fit) = score (x.val.take (c.stop z)) := by
    apply c.recorded_congr
    have size : (x.val.take (c.stop z)).length = c.stop z := by simp [x.property, stop.trans fit]
    have eq := take_pad (m := m) (xs := x.val.take (c.stop z)) (by omega)
    rw [size] at eq
    rw [eq, Word.sample, List.take_take, Nat.min_eq_left stop]
  simp_rw [pre]
  rw [Panel.draws_eq _ (stop.trans fit), Words.draws, sum_mul]
  congr 1
  apply sum_congr rfl
  intro xs hx
  have size := mem_words.mp hx
  unfold score recorded
  split
  · rename_i hit
    have perm := entry_perm hit
    have eq : c.stop (pad m xs) = c.stop z := congrArg Prod.fst hit
    rw [eq, ← size, take_pad (by omega)] at perm
    simp only [Words.assignments, perm.count_eq, size]
  · simp

end SameVerdict.Cutoff
