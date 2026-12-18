module

public import SameVerdict.Counting.Population
public import SameVerdict.Counting.Words

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniform ordered samples from a finite population

For any statistic of the first m answers, count either full words or
ordered samples of distinct IDs. The two counts are related by the
number of permutations of the unobserved IDs. No independence of
the statistic and the verdict is assumed.
-/

public section

namespace SameVerdict

open Finset Vote Word

variable {N m : ℕ}

namespace Panel

theorem orbit_sum (x : Panel N) (f : List Vote → ℕ) :
    ∑ y ∈ x.orbit, f y.val = Words.total f N (x.val.count win) (x.val.count tie) := by
  rw [Words.total, ← sum_filter]
  refine sum_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_ (fun _ _ => rfl)
  · intro y hy
    have p := mem_orbit.mp hy
    exact mem_filter.mpr ⟨mem_words.mpr y.property, p.count_eq _, p.count_eq _⟩
  · intro ys hy
    obtain ⟨len, wins, ties⟩ := mem_filter.mp hy
    have size := mem_words.mp len
    refine ⟨⟨ys, size⟩, mem_orbit.mpr (List.perm_iff_count.mpr ?_), rfl⟩
    intro v
    change ys.count v = _
    have := x.property
    have := counts ys
    have := counts x.val
    cases v <;> omega

theorem orbit_card (x : Panel N) :
    #x.orbit = Words.ways N (x.val.count win) (x.val.count tie) := by
  simpa only [sum_const, smul_eq_mul, mul_one, Words.total, ← card_filter, Words.count] using
    x.orbit_sum (fun _ => 1)

/-- Use any statistic of the first m votes. For the indicator of a missed
deadline the right-hand numerator is precisely `Words.population`. -/
theorem draw_law (x : Panel N) (m : ℕ) (f : List Vote → ℕ) :
    Words.ways N (x.val.count win) (x.val.count tie) *
        ∑ π, f ((x.permute π).val.take m) =
      N.factorial * Words.total (fun xs => f (xs.take m)) N
        (x.val.count win) (x.val.count tie) := by
  rw [← orbit_card, ← orbit_sum]
  exact x.uniform (fun y => f (y.val.take m))

end Panel

namespace Words

variable {w z l : ℕ}

private theorem ways_factorial (size : w + z + l = N) :
    ways N w z * (w.factorial * z.factorial * l.factorial) = N.factorial := by
  unfold ways
  rw [show l = N - w - z by omega]
  calc
    _ = N.choose w * w.factorial *
        ((N - w).choose z * z.factorial * (N - w - z).factorial) := by ac_rfl
    _ = _ := by
      rw [Nat.choose_mul_factorial_mul_factorial (by omega : z ≤ N - w),
        Nat.choose_mul_factorial_mul_factorial (by omega : w ≤ N)]

/-- Number of ordered panels of distinct IDs producing one particular word. -/
@[expose] def assignments (w z l : ℕ) (xs : List Vote) : ℕ :=
  w.descFactorial (xs.count win) * z.descFactorial (xs.count tie) *
    l.descFactorial (xs.count loss)

/-- Count the permutations extending a fixed prefix in two ways. The
identity also covers a prefix that asks for too many votes of one sign. -/
private theorem completions {xs : List Vote} (size : w + z + l = xs.length + N) :
    (w.factorial * z.factorial * l.factorial) *
      #{ys ∈ words N | (xs ++ ys).count win = w ∧ (xs ++ ys).count tie = z} =
      N.factorial * assignments w z l xs := by
  by_cases fit : xs.count win ≤ w ∧ xs.count tie ≤ z ∧ xs.count loss ≤ l
  · obtain ⟨a, b, c⟩ := fit
    have len := Vote.counts xs
    have rest : (w - xs.count win) + (z - xs.count tie) + (l - xs.count loss) = N := by omega
    have eq : {ys ∈ words N | (xs ++ ys).count win = w ∧ (xs ++ ys).count tie = z} =
        {ys ∈ words N | ys.count win = w - xs.count win ∧ ys.count tie = z - xs.count tie} := by
      ext ys
      simp only [mem_filter, List.count_append]
      exact and_congr_right fun _ => ⟨fun ⟨x, y⟩ => ⟨by omega, by omega⟩,
        fun ⟨x, y⟩ => ⟨by omega, by omega⟩⟩
    rw [eq, count, ← ways_factorial rest, assignments]
    rw [← Nat.factorial_mul_descFactorial a, ← Nat.factorial_mul_descFactorial b,
      ← Nat.factorial_mul_descFactorial c]
    ac_rfl
  · have empty : {ys ∈ words N | (xs ++ ys).count win = w ∧ (xs ++ ys).count tie = z} = ∅ := by
      refine filter_eq_empty_iff.mpr fun ys mem counts => ?_
      have := Vote.counts xs
      have := Vote.counts ys
      rw [mem_words] at mem
      simp only [List.count_append] at counts
      omega
    rw [empty, card_empty, mul_zero, assignments]
    symm
    simp only [mul_eq_zero, Nat.descFactorial_eq_zero_iff_lt]
    omega

/-- Sum any panel statistic over actual ordered samples. Use an indicator
for a probability numerator, or a cost to compute a total bill. -/
@[expose] def draws (f : List Vote → ℕ) (m w z l : ℕ) :=
  ∑ xs ∈ words m, f xs * assignments w z l xs

private theorem split_draws (f : List Vote → ℕ) (size : w + z + l = m + N) :
    (w.factorial * z.factorial * l.factorial) * total (fun xs => f (xs.take m)) (m + N) w z =
      N.factorial * draws f m w z l := by
  rw [total, split_sum _ m N, draws, mul_sum, mul_sum]
  apply sum_congr rfl
  intro xs hx
  have len := mem_words.mp hx
  have eq (ys : List Vote) : (xs ++ ys).take m = xs := by rw [← len, List.take_left]
  simp only [eq, ← sum_filter, sum_const, smul_eq_mul]
  rw [← mul_assoc, completions (by rw [len]; exact size), mul_assoc, mul_comm _ (f xs)]

/-- Group the ordered samples by non-tie count, then by win count.
The statistic can depend on the entire order of the panel. -/
theorem draws_by_counts (f : List Vote → ℕ) (m w z l : ℕ) :
    draws f m w z l =
      ∑ h ∈ range (m + 1), ∑ a ∈ range (h + 1),
        total f m a (m - h) *
          (w.descFactorial a * z.descFactorial (m - h) * l.descFactorial (h - a)) := by
  unfold draws
  rw [← sum_fiberwise_of_maps_to (t := range (m + 1)) (g := fun xs => m - xs.count tie)
    (fun _ _ => mem_range_succ_iff.mpr (Nat.sub_le ..))]
  apply sum_congr rfl
  intro h hh
  have hm := mem_range_succ_iff.mp hh
  rw [← sum_fiberwise_of_maps_to (t := range (h + 1)) (g := List.count win) (by
    intro xs hx
    have := Vote.counts xs
    simp only [mem_filter, mem_words, mem_range_succ_iff] at hx ⊢
    omega)]
  apply sum_congr rfl
  intro a _
  have eq : {xs ∈ {xs ∈ words m | m - xs.count tie = h} | xs.count win = a} =
      {xs ∈ words m | xs.count win = a ∧ xs.count tie = m - h} := by
    ext xs
    have := Vote.counts xs
    simp only [mem_filter, mem_words]
    omega
  rw [eq, total, ← sum_filter, sum_mul]
  apply sum_congr rfl
  intro xs hx
  have := Vote.counts xs
  simp only [mem_filter, mem_words] at hx
  rw [assignments, hx.2.1, hx.2.2, show xs.count loss = h - a by omega]

/-- For a fixed histogram, ordering each selected subset contributes
exactly `m!` words of IDs. This converts the ordered count to a subset count. -/
theorem orders_per_subset {a h : ℕ} (le : a ≤ h) (fit : h ≤ m) (w z l : ℕ) :
    ways m a (m - h) * (w.descFactorial a * z.descFactorial (m - h) * l.descFactorial (h - a)) =
      m.factorial * (w.choose a * l.choose (h - a) * z.choose (m - h)) := by
  have size : a + (m - h) + (h - a) = m := by omega
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  rw [← ways_factorial size]
  ac_rfl

end Words

/-- Each ordered sample appears in exactly `(N - m)!` full ID permutations. -/
theorem Panel.draws_eq (x : Panel N) (fit : m ≤ N) (f : List Vote → ℕ) :
    ∑ π, f ((x.permute π).val.take m) =
      (N - m).factorial * Words.draws f m
        (x.val.count win) (x.val.count tie) (x.val.count loss) := by
  have size : x.val.count win + x.val.count tie + x.val.count loss = N := by
    have := Vote.counts x.val
    have := x.property
    omega
  have pos : 0 < Words.ways N (x.val.count win) (x.val.count tie) := by
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  apply Nat.eq_of_mul_eq_mul_left pos
  have eq := Words.split_draws f (size.trans (Nat.add_sub_of_le fit).symm)
  rw [Nat.add_sub_of_le fit] at eq
  rw [x.draw_law, ← eq, ← mul_assoc, Words.ways_factorial size]

end SameVerdict
