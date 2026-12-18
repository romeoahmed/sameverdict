module

public import Mathlib.Basic.Real.Basic
public import SameVerdict.Counting.Binary
public import SameVerdict.Counting.Blocks
public import SameVerdict.Rounds.Insertion

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sharp deadline tails for binary panels

Choose either wins or losses as the marked sign. On the side of the
threshold where the marks decide the verdict, the slowest histogram
has just enough marks. The comparison is simultaneous in the deadline,
with no slack in the probability.
-/

@[expose] public section

namespace SameVerdict.Cutoff

open Vote Finset Words

variable (c : Cutoff) (S : Schedule) {m e r t p : ℕ} {v : Vote}

/-- On a prefix containing a quota, the opposite sign cannot decide. -/
private theorem reaches {xs : List Vote} {x : Panel m} (side : v ≠ tie)
    (pre : xs <+: x.val) (binary : xs.count tie = 0) (win : c.quota m v ≤ xs.count v)
    (le : t ≤ xs.length) :
    c.stop x ≤ t ↔ c.quota m v ≤ (xs.take t).count v := by
  have fit := pre.length_le
  rw [x.property] at fit
  have same : x.val.take t = xs.take t := by
    obtain ⟨ys, eq⟩ := pre
    rw [← eq, List.take_append_of_le_length le]
  have len : (xs.take t).length = t := List.length_take_of_le le
  have count := Vote.counts (xs.take t)
  have total := Vote.counts xs
  have ww := (List.take_sublist t xs).count_le Vote.win
  have ll := (List.take_sublist t xs).count_le loss
  have zz := (List.take_sublist t xs).count_le tie
  rw [stop_le_iff, known_iff, same, gap_eq]
  simp only [len, Nat.add_sub_of_le (by omega : t ≤ m),
    show (xs.take t).count tie = 0 by omega, Nat.sub_zero]
  cases v <;> simp [quota] at win ⊢ <;> omega

open scoped Classical in
/-- Extend the late indicator to prefixes by asking whether any completion
misses the deadline. The extension decreases under appending a sign. -/
private noncomputable def possible (m e r : ℕ) (xs : List Vote) :=
  if ∃ x : Panel m, xs <+: x.val ∧ c.trace S e r x < c.stop x then 1 else 0

private theorem insert_miss (side : v ≠ tie) (sorted : S.Sorted m)
    (i j : ℕ) (enough : c.quota m v ≤ i) (fit : i + j < m)
    (xs : List Vote) (hx : xs ∈ binary v i j)
    (ys : List Vote) (hy : ys ∈ binary v i (j + 1)) (sub : xs.Sublist ys) :
    c.possible S m e r xs ≤ c.possible S m e r ys := by
  classical
  obtain ⟨nx, cx, zx⟩ := mem_binary.mp hx
  obtain ⟨ny, cy, zy⟩ := mem_binary.mp hy
  unfold possible
  split
  · rename_i miss
    obtain ⟨x, pre, late⟩ := miss
    let t := c.trace S e r x
    have reach {a : ℕ} (h : a ≤ xs.length) := c.reaches side pre zx (cx ▸ enough) h
    have decided := (reach (le_refl _)).mpr (by rw [List.take_length]; omega)
    have le : t ≤ xs.length := Nat.le_trans (Nat.le_of_lt late) decided
    have pending : (xs.take t).count v < c.quota m v :=
      Nat.lt_of_not_ge fun h => Nat.not_le.mpr late ((reach le).mpr h)
    rw [← List.take_append_drop t xs] at sub
    obtain ⟨u, w, eq, left, right⟩ := List.append_sublist_iff.mp sub
    have rest := right.count_le v
    have total := congrArg (List.count v) (List.take_append_drop t xs)
    rw [List.count_append] at total
    rw [eq, List.count_append] at cy
    have short : u.count v < c.quota m v := by omega
    let y : Panel m := ⟨ys ++ List.replicate (m - ys.length) tie, by simp; omega⟩
    have py : ys <+: y.val := ⟨_, rfl⟩
    have hyu : u.length ≤ ys.length := by simp [eq]
    have openY : u.length < c.stop y := by
      rw [← Nat.not_le, c.reaches side py zy (by rw [eq, List.count_append]; omega) hyu,
        eq, List.take_left]
      exact Nat.not_le.mpr short
    have align : (x.val.take t).Sublist (y.val.take u.length) := by
      obtain ⟨sx, ex⟩ := pre
      rw [← ex, List.take_append_of_le_length le, show y.val = ys ++ _ from rfl,
        List.take_append_of_le_length hyu, eq, List.take_left]
      exact left
    unfold t at align
    rw [trace_eq_greedy] at align
    have slow := (c.decision m).miss_of_sublist S sorted align openY
    rw [ite_eq_left (show ∃ z : Panel m, ys <+: z.val ∧ c.trace S e r z < c.stop z from
      ⟨y, py, by rw [trace_eq_greedy]; exact slow⟩)]
  · exact Nat.zero_le _

/-- Number of orders missing the deadline among the `m.choose p` orders
of a binary histogram with `p` copies of `v`. -/
def lateCount (v : Vote) (m p e r : ℕ) : ℕ :=
  ∑ xs ∈ binary v p (m - p), evaluate (c.trace S (m := m) e) (late r) xs

private theorem lateCount_eq (le : p ≤ m) (v : Vote) (e r : ℕ) :
    c.lateCount S v m p e r = ∑ xs ∈ binary v p (m - p), c.possible S m e r xs := by
  classical
  apply sum_congr rfl
  intro xs hx
  have len : xs.length = m := by have := (mem_binary.mp hx).1; omega
  let x : Panel m := ⟨xs, len⟩
  have unique (y : Panel m) : xs <+: y.val ↔ y = x := by
    rw [List.prefix_iff_eq_take, len, List.take_of_length_le y.property.le, eq_comm,
      Subtype.ext_iff]
  simp only [evaluate, dite_eq_left len, late, trace_stops_iff, possible, unique, exists_eq_left,
    lt_iff_not_ge, ite_not]
  rfl

/-- Count each distinct vote order once. -/
theorem lateCount_orbit (side : v ≠ tie) (x : Panel m) (noTies : x.val.count tie = 0)
    (e r : ℕ) :
    c.lateCount S v m (x.val.count v) e r =
      #{y ∈ x.orbit | c.trace S e r y < c.stop y} := by
  have fit : x.val.count v ≤ m := List.count_le_length.trans_eq x.property
  rw [lateCount, ← binaryTotal_eq v fit, ← x.binary_sum side noTies, card_filter]
  apply sum_congr rfl
  intro y _
  simp only [evaluate, dite_eq_left y.property, late, trace_stops_iff, lt_iff_not_ge, ite_not]

/-- The order count gives the same probability as permuting the actual IDs. -/
theorem lateCount_law (side : v ≠ tie) (x : Panel m) (noTies : x.val.count tie = 0)
    (e r : ℕ) :
    m.choose (x.val.count v) *
        #{π | c.trace S e r (x.permute π) < c.stop (x.permute π)} =
      m.factorial * c.lateCount S v m (x.val.count v) e r := by
  rw [← x.binary_card side noTies, c.lateCount_orbit S side x noTies, card_filter, card_filter]
  exact x.uniform (fun y => if c.trace S e r y < c.stop y then 1 else 0)

/-- On either side of the threshold the deadline tail decreases with
the number of marks. In particular `k = quota m v` is sharp. -/
theorem binary_tail (side : v ≠ tie) (sorted : S.Sorted m)
    {k : ℕ} (enough : c.quota m v ≤ k) (le : k ≤ p) (fit : p ≤ m) (e r : ℕ) :
    c.lateCount S v m p e r * m.choose k ≤ c.lateCount S v m k e r * m.choose p := by
  classical
  rw [lateCount_eq c S fit, lateCount_eq c S (le.trans fit)]
  apply binary_mean_le side le fit
  · intro xs u
    unfold possible
    split
    · rename_i yes
      obtain ⟨x, ⟨tail, eq⟩, miss⟩ := yes
      rw [ite_eq_left (show ∃ y : Panel m, xs <+: y.val ∧ c.trace S e r y < c.stop y from
        ⟨x, ⟨[u] ++ tail, (List.append_assoc ..).symm.trans eq⟩, miss⟩)]
    · exact Nat.zero_le _
  · exact fun i j hi => c.insert_miss S side sorted i j (enough.trans hi)

/-- Stochastic dominance on the actual shuffles of two panels. -/
theorem binary_order (side : v ≠ tie) (sorted : S.Sorted m)
    {x y : Panel m} (left : x.val.count tie = 0) (right : y.val.count tie = 0)
    (enough : c.quota m v ≤ x.val.count v) (le : x.val.count v ≤ y.val.count v) (e r : ℕ) :
    #{z ∈ y.orbit | c.trace S e r z < c.stop z} * #x.orbit ≤
      #{z ∈ x.orbit | c.trace S e r z < c.stop z} * #y.orbit := by
  rw [← c.lateCount_orbit S side y right, ← c.lateCount_orbit S side x left,
    x.binary_card side left, y.binary_card side right]
  exact c.binary_tail S side sorted enough le (List.count_le_length.trans_eq y.property) e r

/-- On either side of a binary cutoff every nondecreasing round cost
has its largest mean on the boundary tally. The same comparison works
for any nondecreasing prices and any fixed calendar of capacities. -/
theorem binary_score (side : v ≠ tie) (sorted : S.Sorted m) {x y : Panel m}
    (left : x.val.count tie = 0) (right : y.val.count tie = 0)
    (enough : c.quota m v ≤ x.val.count v) (le : x.val.count v ≤ y.val.count v)
    (e : ℕ) {f : ℕ → ℝ} (mono : Monotone f) :
    (∑ z ∈ y.orbit, f (c.rounds z e S)) * x.orbit.card ≤
      (∑ z ∈ x.orbit, f (c.rounds z e S)) * y.orbit.card := by
  classical
  have layers (s : Finset (Panel m)) :
      ∑ z ∈ s, f (c.rounds z e S) = s.card * f 0 +
        ∑ i ∈ range m, (#{z ∈ s | i < c.rounds z e S} : ℝ) * (f (i + 1) - f i) := by
    have point (z : Panel m) :
        f (c.rounds z e S) = f 0 + ∑ i ∈ range m,
          if i < c.rounds z e S then f (i + 1) - f i else 0 := by
      have fit : c.rounds z e S ≤ m := c.rounds_le_iff.mpr (c.trace_finishes _ _ _)
      have interval : {i ∈ range m | i < c.rounds z e S} = range (c.rounds z e S) := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, interval, sum_range_sub, add_sub_cancel]
    rw [sum_congr rfl (fun z _ => point z), sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [layers, layers, add_mul, add_mul, mul_right_comm (y.orbit.card : ℝ),
    mul_right_comm (x.orbit.card : ℝ) (f 0), mul_comm (y.orbit.card : ℝ), sum_mul, sum_mul]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  have cmp := c.binary_order S side sorted left right enough le e i
  have late (z : Panel m) : c.trace S e i z < c.stop z ↔ i < c.rounds z e S := by
    rw [← not_le, ← not_le (a := c.rounds z e S), c.rounds_le_iff]
  simp only [late] at cmp
  rw [mul_right_comm _ _ (x.orbit.card : ℝ), mul_right_comm _ _ (y.orbit.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cmp) (sub_nonneg.mpr (mono (by omega)))

end SameVerdict.Cutoff
