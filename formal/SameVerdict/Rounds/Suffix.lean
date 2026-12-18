module

public import SameVerdict.Counting.Suffix
public import SameVerdict.Rounds.Residual

/-!
# Exact round statistics on a suffix

`suffixRounds` starts with a prescribed unread word. On a boundary
histogram it gives the actual round count. Fixing the number of marks
fixes the first block length. One recursion therefore counts any score
of the remaining number of rounds, including both statistics in the
finite majority bound.
-/

@[expose] public section

namespace SameVerdict

open Finset Vote Words

variable {m u p r e : ℕ} {v : Vote}

/-- Length of the next block with `u` unread signs and `p` unread marks. -/
def blockSize (e u p : ℕ) := min u (min p (u + 1 - p) + e)

/-- Rounds until no mark remains in the unread word. -/
def suffixRounds (v : Vote) (e : ℕ) (xs : List Vote) : ℕ :=
  if xs.count v = 0 then 0 else
    suffixRounds v e (xs.drop (blockSize e xs.length (xs.count v))) + 1
termination_by xs.length
decreasing_by
  have := List.count_le_length (l := xs) (a := v)
  rw [List.length_drop, blockSize]
  omega

namespace Panel

variable (x : Panel m)

/-- Iterating the unread-length map and deleting whole blocks define
the same stopping time. The starting suffix may be shorter than the panel. -/
theorem suffixRounds_le_iff (v : Vote) (e r : ℕ) (fit : u ≤ m) :
    suffixRounds v e (x.val.drop (m - u)) ≤ r ↔ x.marks v ((x.shrink v e)^[r] u) = 0 := by
  induction r generalizing u with
  | zero =>
    rw [suffixRounds, Function.iterate_zero_apply]
    unfold marks
    split <;> omega
  | succ r ih =>
    rw [suffixRounds, Function.iterate_succ_apply]
    split
    · rename_i done
      have bound := Function.iterate_le_id_of_le_id (x.shrink_le v e) (r + 1) u
      rw [Function.iterate_succ_apply] at bound
      exact iff_of_true (Nat.zero_le _)
        (Nat.eq_zero_of_le_zero ((x.marks_bounds v bound).1.trans done.le))
    · rw [Nat.succ_le_succ_iff, ← ih ((x.shrink_le ..).trans fit), List.drop_drop]
      have := List.count_le_length (l := x.val.drop (m - u)) (a := v)
      rw [List.length_drop, x.property] at this
      rw [List.length_drop, x.property, Nat.sub_sub_self fit]
      have step : m - u + blockSize e u (x.marks v u) = m - x.shrink v e u := by
        unfold blockSize shrink marks
        omega
      rw [← step]
      rfl

/-- Shortening the suffix by any amount and increasing the allowance
can only reduce the number of rounds still required. -/
theorem suffixRounds_mono (v : Vote) {t a : ℕ} (le : t ≤ u) (fit : u ≤ m) (more : e ≤ a) :
    suffixRounds v a (x.val.drop (m - t)) ≤ suffixRounds v e (x.val.drop (m - u)) := by
  rw [x.suffixRounds_le_iff v a _ (le.trans fit)]
  have inc : x.shrink v a ≤ x.shrink v e := fun _ => Nat.sub_le_sub_left more _
  have comp (i : ℕ) : (x.shrink v a)^[i] t ≤ (x.shrink v e)^[i] u :=
    ((x.shrink_mono v a).iterate_le_of_le inc i t).trans ((x.shrink_mono v e).iterate i le)
  have done := (x.suffixRounds_le_iff v e _ fit).mp le_rfl
  exact Nat.eq_zero_of_le_zero ((x.marks_bounds v (comp _)).1.trans done.le)

/-- Each extra block of `e + 1` bits costs at most one more round. -/
theorem suffixRounds_add (v : Vote) {t s : ℕ} (le : t ≤ u) (fit : u ≤ m)
    (near : u ≤ t + s * (e + 1)) :
    suffixRounds v e (x.val.drop (m - u)) ≤ suffixRounds v e (x.val.drop (m - t)) + s := by
  rw [x.suffixRounds_le_iff v e _ fit, Function.iterate_add_apply]
  rcases x.shrink_distance v e u s with short | done
  · have close : (x.shrink v e)^[s] u ≤ t := by omega
    have bound := ((x.shrink_mono v e).iterate (suffixRounds v e (x.val.drop (m - t)))) close
    have finish := (x.suffixRounds_le_iff v e _ (le.trans fit)).mp le_rfl
    exact Nat.eq_zero_of_le_zero ((x.marks_bounds v bound).1.trans finish.le)
  · have bound := Function.iterate_le_id_of_le_id (x.shrink_le v e)
      (suffixRounds v e (x.val.drop (m - t))) ((x.shrink v e)^[s] u)
    exact Nat.eq_zero_of_le_zero ((x.marks_bounds v bound).1.trans done.le)

end Panel

/-- The suffix statistic agrees with the actual dispatcher on both
binary extremizers. -/
theorem Cutoff.rounds_eq_suffixRounds (c : Cutoff) {x : Panel m} (side : v ≠ tie)
    (binary : x.val.count tie = 0) (exactly : x.val.count v = c.quota m v) (e : ℕ) :
    c.rounds x e = suffixRounds v e x.val := by
  have iff (r : ℕ) : c.rounds x e ≤ r ↔ suffixRounds v e x.val ≤ r := by
    rw [← not_lt, c.residual_iff side binary exactly, not_lt, Nat.le_zero]
    simpa only [Nat.sub_self, List.drop_zero] using (x.suffixRounds_le_iff v e r le_rfl).symm
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

/-- A deterministic cap for truncating a count tree. A branch may use
this upper bound or zero without making a probabilistic approximation. -/
theorem suffixRounds_le (v : Vote) (xs : List Vote) (room : xs.length ≤ r * (e + 1)) :
    suffixRounds v e xs ≤ r := by
  let x : Panel xs.length := ⟨xs, rfl⟩
  have cmp := x.suffixRounds_add (e := e) v (Nat.zero_le _) le_rfl (by simpa using room :
    xs.length ≤ 0 + r * (e + 1))
  have zero : suffixRounds v e [] = 0 := by rw [suffixRounds]; simp
  simpa only [x, Nat.sub_self, Nat.sub_zero, List.drop_zero, List.drop_length, zero, zero_add]
    using cmp

namespace Words

/-- Shorter suffixes and larger allowances reduce the mean of any
increasing score. This licenses rounding a length up for the finite checks. -/
theorem fair_mono {a : ℕ} (v : Vote) (le : u ≤ m) (more : e ≤ a)
    {score : ℕ → ℕ} (mono : Monotone score) :
    2 ^ (m - u) * fairTotal u (fun xs => score (suffixRounds v a xs)) ≤
      fairTotal m (fun xs => score (suffixRounds v e xs)) := by
  rw [← fairTotal_drop, Nat.sub_add_cancel le]
  apply sum_le_sum
  intro xs hx
  let x : Panel m := ⟨xs, mem_words.mp (mem_filter.mp hx).1⟩
  apply mono
  simpa only [Nat.sub_self, List.drop_zero] using x.suffixRounds_mono v le le_rfl more

/-- Count any statistic `score` of the residual rounds. After a nonempty
first block the score is shifted by one and the shorter word is unrestricted
apart from its mark count. -/
theorem suffix_recurrence (side : v ≠ tie) (e u p : ℕ) (score : ℕ → ℕ) :
    let d := blockSize e u p
    binaryTotal v u p (fun xs => score (suffixRounds v e xs)) =
      if p = 0 then u.choose p * score 0 else
        ∑ z ∈ range (u - d + 1), (if z ≤ p then d.choose (p - z) else 0) *
          binaryTotal v (u - d) z (fun ys => score (suffixRounds v e ys + 1)) := by
  intro d
  split
  · rename_i zero
    rw [← marked_words side, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro xs hx
    change score (suffixRounds v e xs) = _
    rw [suffixRounds, (mem_filter.mp hx).2.1, zero, ite_eq_left rfl]
  · rename_i pos
    rw [← binaryTotal_drop side d (u - d) p (fun ys => score (suffixRounds v e ys + 1)),
      Nat.add_sub_of_le (show d ≤ u from min_le_left ..)]
    apply sum_congr rfl
    intro xs hx
    change score (suffixRounds v e xs) = _
    rw [suffixRounds, (mem_filter.mp hx).2.1, ite_eq_right pos,
      mem_words.mp (mem_filter.mp hx).1]

/-- The recurrence depends on the number of marks alone. One table
computed with wins as marks also covers a majority of losses. -/
theorem binary_sign (side : v ≠ tie) (e : ℕ) {n p : ℕ} (le : p ≤ n) (f : ℕ → ℕ) :
    binaryTotal v n p (fun xs => f (suffixRounds v e xs)) =
      binaryTotal win n p (fun xs => f (suffixRounds win e xs)) := by
  induction n using Nat.strong_induction_on generalizing p f with
  | ind n ih =>
    rw [suffix_recurrence side, suffix_recurrence (by decide : win ≠ tie)]
    split
    · rfl
    · apply sum_congr rfl
      intro z hz
      rw [ih (n - blockSize e n p) (by unfold blockSize; omega)
        (mem_range_succ_iff.mp hz) (fun r => f (r + 1))]

theorem fair_sign (side : v ≠ tie) (e u : ℕ) (score : ℕ → ℕ) :
    fairTotal u (fun xs => score (suffixRounds v e xs)) =
      fairTotal u (fun xs => score (suffixRounds win e xs)) := by
  rw [fairTotal_eq v, fairTotal_eq win]
  exact sum_congr rfl fun p hp => binary_sign side e (mem_range_succ_iff.mp hp) score

end Words
end SameVerdict
