module

public import SameVerdict.Counting.Packed
public import SameVerdict.Rounds.Suffix

/-!
# Certified bounds for groups of tallies

For a word with `x` marks put `j = min x (u + 1 - x)`. The unread
length after a round is `u - (j + e)`. On an interval of `j` we can
round this length in either direction, on the very same word. One
binomial convolution then bounds every tally in that interval.
-/

@[expose] public section

namespace SameVerdict.Words

open Finset Vote Packed

/-- One choice of statistic, direction and digit width throughout a calculation. -/
structure Query where
  bits : ℕ
  e : ℕ
  tail : Bool
  upper : Bool

namespace Query

variable (q : Query) {u r a c w n m : ℕ} {f : List Vote → ℕ}

def score (r t : ℕ) := if q.tail then if r < t then 1 else 0 else t - r

def bounds (x y : ℕ) : Prop := if q.upper then x ≤ y else y ≤ x

def gap (u x : ℕ) := min x (u + 1 - x)

/-- A partial row covers exactly the gaps `1,…,c`. Its witness bounds
the score word by word. Only the packed sum appears in a proof term. -/
def Row (u r c n : ℕ) : Prop :=
  ∃ f : List Vote → ℕ, pack q.bits u f = n ∧ ∀ xs, xs.length = u →
    f xs ≤ u ∧ if 0 < gap u (xs.count win) ∧ gap u (xs.count win) ≤ c then
      q.bounds (q.score r (suffixRounds win q.e xs)) (f xs) else f xs = 0

private theorem full (row : q.Row u r ((u + 1) / 2) n) :
    ∃ f : List Vote → ℕ, pack q.bits u f = n ∧ ∀ xs, xs.length = u →
      f xs ≤ u ∧ q.bounds (q.score r (suffixRounds win q.e xs)) (f xs) := by
  obtain ⟨f, eq, h⟩ := row
  refine ⟨f, eq, fun xs len => ?_⟩
  obtain ⟨le, bound⟩ := h xs len
  refine ⟨le, ?_⟩
  by_cases zero : xs.count win = 0
  · rw [ite_eq_right (by unfold gap; omega)] at bound
    rw [suffixRounds, ite_eq_left zero, bound]
    simp [score, bounds]
  have := List.count_le_length (l := xs) (a := win)
  rwa [ite_eq_left (by unfold gap; omega)] at bound

def wide (u : ℕ) : Bool := decide (u * 2 ^ u < 2 ^ q.bits - 1)

private theorem fits (room : q.wide u = true)
    (le : ∀ xs : List Vote, xs.length = u → f xs ≤ u) : Fits q.bits u f := by
  refine lt_of_le_of_lt ?_ (of_decide_eq_true room)
  rw [← fairTotal_one, fairTotal, fairTotal, mul_sum]
  exact sum_le_sum fun xs hx => by simpa using le xs (mem_words.mp (mem_filter.mp hx).1)

/-- Keep both count intervals with `a < j ≤ c`, including an odd center once. -/
def band (u a c n : ℕ) :=
  slice q.bits n (a + 1) (c + 1) +
    slice q.bits n (max (c + 1) (u + 1 - c)) (u + 1 - a)

private theorem band_pack (fit : Fits q.bits u f) (hi : c ≤ (u + 1) / 2)
    (lt : a < c) :
    q.band u a c (pack q.bits u f) = pack q.bits u (fun xs =>
      if a < gap u (xs.count win) ∧ gap u (xs.count win) ≤ c then f xs else 0) := by
  rw [band, slice_pack fit (by omega), slice_pack fit (by omega), ← Packed.add]
  apply Packed.congr
  intro xs _
  unfold gap
  split_ifs <;> omega

/-- Stop expanding at any outer interval. A deterministic cap is
sufficient there. At deadline zero the tail score is already exact. -/
def charge (u r : ℕ) :=
  if u ≤ r * (q.e + 1) then 0
  else if q.tail then if q.upper || r == 0 then 1 else 0
  else if q.upper then u else 0

private theorem charge_le (u r : ℕ) : q.charge u r ≤ u := by
  unfold charge
  split_ifs <;> omega

private theorem charge_bounds {xs : List Vote} (len : xs.length = u) (pos : 0 < xs.count win) :
    q.bounds (q.score r (suffixRounds win q.e xs)) (q.charge u r) := by
  have le : suffixRounds win q.e xs ≤ u := suffixRounds_le win xs (by
    rw [len, Nat.mul_add, Nat.mul_one]; omega)
  by_cases done : u ≤ r * (q.e + 1)
  · have h : suffixRounds win q.e xs ≤ r := suffixRounds_le win xs (len.trans_le done)
    simp [bounds, charge, done, score, not_lt.mpr h, Nat.sub_eq_zero_of_le h]
  have h : 0 < suffixRounds win q.e xs := by rw [suffixRounds, ite_eq_right pos.ne']; omega
  grind [bounds, charge, score]

def start (u r c : ℕ) :=
  if c = 0 then 0 else q.band u 0 c ((2 ^ q.bits + 1) ^ u * q.charge u r)

theorem base (u r c : ℕ) (ok : (q.wide u && decide (c ≤ (u + 1) / 2)) = true) :
    q.Row u r c (q.start u r c) := by
  obtain ⟨room, hi⟩ := Bool.and_eq_true_iff.mp ok
  have cap := q.charge_le u r
  unfold start
  split
  · rename_i zero
    refine ⟨fun _ => 0, by simp [pack, fairTotal], fun xs _ => ⟨by simp, ?_⟩⟩
    rw [ite_eq_right (by omega)]
  · rename_i pos
    have fit := q.fits (f := fun _ => q.charge u r) room (fun _ _ => cap)
    rw [← Packed.const, q.band_pack fit (of_decide_eq_true hi) (by omega)]
    refine ⟨_, rfl, fun xs len => ?_⟩
    split
    · rename_i h
      exact ⟨cap, q.charge_bounds len (by unfold gap at h; omega)⟩
    · exact ⟨Nat.zero_le _, rfl⟩

private theorem shift {x y z : ℕ} (live : q.tail = true → 0 < r) (cmp : q.bounds x y)
    (child : q.bounds (q.score (r - 1) y) z) :
    q.bounds (q.score r (x + 1)) (z + if r = 0 then 1 else 0) := by
  grind [bounds, score]

/-- Check just the two endpoints. The choice of intervals does not
enter the soundness argument. -/
def valid (u r a c w : ℕ) : Bool :=
  q.wide u && decide (a < c ∧ c ≤ (u + 1) / 2 ∧ w < u ∧ (q.tail = true → 0 < r) ∧
    (if q.upper then u - (a + 1 + q.e) ≤ w else w ≤ u - (c + q.e)))

def extend (u r a c w n m : ℕ) :=
  n + q.band u a c ((2 ^ q.bits + 1) ^ (u - w) * m +
    if r = 0 then (2 ^ q.bits + 1) ^ u else 0)

/-- Extend an outer interval of gap values by one band. The child row
is for a fixed suffix of length `w`, rounded up or down as appropriate. -/
theorem step (u r a c w n m : ℕ) (ok : q.valid u r a c w = true)
    (outer : q.Row u r a n) (child : q.Row w (r - 1) ((w + 1) / 2) m) :
    q.Row u r c (q.extend u r a c w n m) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨room, lt, hi, short, live, ends⟩ := ok
  obtain ⟨f, rfl, hf⟩ := outer
  obtain ⟨g, rfl, hg⟩ := q.full child
  let h := fun xs : List Vote => g (xs.drop (u - w)) + if r = 0 then 1 else 0
  have cap (xs : List Vote) (len : xs.length = u) : h xs ≤ u := by
    have := (hg (xs.drop (u - w)) (by rw [List.length_drop, len]; omega)).1
    unfold h
    split <;> omega
  have value : pack q.bits u h =
      (2 ^ q.bits + 1) ^ (u - w) * pack q.bits w g +
        if r = 0 then (2 ^ q.bits + 1) ^ u else 0 := by
    rw [← Packed.drop, Nat.sub_add_cancel short.le, Packed.add]
    split <;> simp [Packed.const]
  rw [extend, ← value, q.band_pack (q.fits room cap) hi lt, ← Packed.add]
  refine ⟨_, rfl, fun xs len => ?_⟩
  obtain ⟨le, hf⟩ := hf xs len
  by_cases inside : a < gap u (xs.count win) ∧ gap u (xs.count win) ≤ c
  · rw [ite_eq_right (by omega)] at hf
    rw [hf, ite_eq_left inside, zero_add, ite_eq_left (by omega)]
    refine ⟨cap xs len, ?_⟩
    have marked : xs.count win ≠ 0 := by unfold gap at inside; omega
    rw [suffixRounds, ite_eq_right marked, len]
    apply q.shift live _ (hg (xs.drop (u - w)) (by rw [List.length_drop, len]; omega)).2
    let x : Panel u := ⟨xs, len⟩
    let v := u - blockSize q.e u (xs.count win)
    have dv : u - v = blockSize q.e u (xs.count win) := by unfold v blockSize; omega
    rw [← dv]
    unfold bounds
    split
    · rename_i up
      rw [ite_eq_left up] at ends
      have vw : v ≤ w := by unfold gap at inside; unfold v blockSize; omega
      exact x.suffixRounds_mono win vw short.le le_rfl
    · rename_i down
      rw [ite_eq_right down] at ends
      have wv : w ≤ v := by unfold gap at inside; unfold v blockSize; omega
      exact x.suffixRounds_mono win wv (Nat.sub_le ..) le_rfl
  · rw [ite_eq_right inside, add_zero]
    have eq : (0 < gap u (xs.count win) ∧ gap u (xs.count win) ≤ c) ↔
        (0 < gap u (xs.count win) ∧ gap u (xs.count win) ≤ a) := by omega
    simp only [eq]
    exact ⟨le, hf⟩

variable {bits e p d i j x : ℕ} {tail : Bool}

/-- Reducing the last row modulo `B - 1` gives a fair-bit bound. -/
theorem upperBound (row : (mk bits e tail true).Row u r ((u + 1) / 2) n)
    (room : u * 2 ^ u < 2 ^ bits - 1)
    (check : p * (j * (n % (2 ^ bits - 1))) ^ 2 ≤ d * (i * 2 ^ u) ^ 2) :
    FairBound p d u i j (fun xs => (mk bits e tail true).score r (suffixRounds win e xs)) := by
  let t := mk bits e tail true
  obtain ⟨f, rfl, h⟩ := t.full row
  rw [Packed.total (t.fits (decide_eq_true room) fun xs len => (h xs len).1)] at check
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _)) check
  exact sum_le_sum fun xs hx => (h xs (mem_words.mp (mem_filter.mp hx).1)).2

/-- Reading a single digit gives a lower bound conditional on a fixed tally.
The denominator comes from the same digit of the constant-one score. -/
theorem lowerBound (row : (mk bits e true false).Row u r ((u + 1) / 2) n)
    (room : (u + 1) * 2 ^ u < 2 ^ bits - 1)
    (check : p * digit bits ((2 ^ bits + 1) ^ u) x < d * digit bits n x) :
    p * u.choose x < d * binaryTotal win u x
      (fun xs => if r < suffixRounds win e xs then 1 else 0) := by
  let t := mk bits e true false
  obtain ⟨f, rfl, h⟩ := t.full row
  have small := (Nat.mul_le_mul_right _ (Nat.le_succ u)).trans_lt room
  have fit := t.fits (f := f) (decide_eq_true small) fun xs len => (h xs len).1
  have one : Fits bits u (fun _ => 1) := by
    rw [Fits, fairTotal_one]
    rw [add_mul, one_mul] at room
    omega
  have choose : digit bits ((2 ^ bits + 1) ^ u) x = u.choose x := by
    have eq := Packed.const bits u 1
    rw [mul_one] at eq
    rw [← eq, digit_pack one, binaryTotal, sum_const, Nat.nsmul_eq_mul, mul_one,
      marked_words (by decide : win ≠ tie)]
  rw [choose, digit_pack fit] at check
  refine lt_of_lt_of_le check (Nat.mul_le_mul_left _ ?_)
  exact sum_le_sum fun xs hx => (h xs (mem_words.mp (mem_filter.mp hx).1)).2

end Query
end SameVerdict.Words
