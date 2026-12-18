module

public import SameVerdict.Rounds.Trajectory

/-!
# A deterministic reduction to a short random suffix

On a binary boundary histogram the next unread length is a monotone
function of the current one. After a decision the recursion may keep
shrinking an unmarked suffix. This can never revive a pending decision.
-/

@[expose] public section

namespace SameVerdict

variable {m e i j r : ℕ} {x : Panel m} {v : Vote}

namespace Panel

/-- Marks among the last `u` votes. -/
def marks (x : Panel m) (v : Vote) (u : ℕ) := (x.val.drop (m - u)).count v

/-- Unread length after a unit-price order, extended past termination. -/
def shrink (x : Panel m) (v : Vote) (e u : ℕ) :=
  max (u - x.marks v u) (x.marks v u - 1) - e

theorem marks_bounds (x : Panel m) (v : Vote) (le : i ≤ j) :
    x.marks v i ≤ x.marks v j ∧ x.marks v j ≤ x.marks v i + (j - i) := by
  have sub := List.drop_sublist_drop_left (l := x.val) (Nat.sub_le_sub_left le m)
  obtain ⟨rest, eq⟩ := sub.exists_perm_append
  have len := eq.length_eq
  rw [List.length_append, List.length_drop, List.length_drop, x.property] at len
  have count := eq.count_eq v
  rw [List.count_append] at count
  have := List.count_le_length (l := rest) (a := v)
  unfold marks
  omega

theorem shrink_mono (x : Panel m) (v : Vote) (e : ℕ) : Monotone (x.shrink v e) := by
  intro i j le
  have := x.marks_bounds v le
  unfold shrink
  omega

theorem shrink_le (x : Panel m) (v : Vote) (e i : ℕ) : x.shrink v e i ≤ i := by
  have := List.count_le_length (l := x.val.drop (m - i)) (a := v)
  rw [List.length_drop, x.property] at this
  unfold shrink marks
  omega

/-- An additional round absorbs up to `e+1` extra positions, unless
all marks have already disappeared. -/
theorem shrink_distance (x : Panel m) (v : Vote) (e u s : ℕ) :
    (x.shrink v e)^[s] u ≤ u - s * (e + 1) ∨
      x.marks v ((x.shrink v e)^[s] u) = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    let t := (x.shrink v e)^[s] u
    have few := (x.marks_bounds v (x.shrink_le v e t)).1
    by_cases done : x.marks v t = 0
    · exact Or.inr (Nat.eq_zero_of_le_zero (few.trans done.le))
    have rem := ih.resolve_right done
    have len : x.marks v t ≤ t := by
      have bound := List.count_le_length (l := x.val.drop (m - t)) (a := v)
      rw [List.length_drop, x.property] at bound
      unfold marks
      omega
    left
    change x.shrink v e t ≤ _
    unfold shrink
    omega

end Panel

namespace Cutoff

variable (c : Cutoff)

/-- On the two extremal histograms, missing round `r` is equivalent to
leaving a mark in the suffix after `r` applications of `shrink`. -/
theorem residual_iff (side : v ≠ .tie) (binary : x.val.count .tie = 0)
    (exactly : x.val.count v = c.quota m v) (e r : ℕ) :
    r < c.rounds x e ↔ 0 < x.marks v ((x.shrink v e)^[r] m) := by
  have gap (i : ℕ) := c.quota_gap side binary exactly (c.bought_le x e i)
  have actual (i : ℕ) : c.rounds x e ≤ i ↔ x.marks v (m - c.bought x e i) = 0 := by
    rw [rounds_le_iff, Panel.marks, Nat.sub_sub_self (c.bought_le x e i)]
    exact (gap i).2
  have track : (x.shrink v e)^[r] m = m - c.bought x e r ∨
      c.rounds x e ≤ r ∧ x.marks v ((x.shrink v e)^[r] m) = 0 := by
    induction r with
    | zero => left; simp [bought, trace]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      by_cases done : c.rounds x e ≤ i
      · right
        refine ⟨by omega, ?_⟩
        have decr := (x.marks_bounds v (x.shrink_le v e ((x.shrink v e)^[i] m))).1
        rcases ih with eq | ⟨_, zero⟩
        · rw [eq] at decr ⊢
          exact Nat.eq_zero_of_le_zero (decr.trans ((actual i).mp done).le)
        · exact Nat.eq_zero_of_le_zero (decr.trans zero.le)
      · left
        have prev := ih.resolve_right fun h => done h.1
        have pending := Nat.lt_of_not_ge (mt c.rounds_le_iff.mpr done)
        rw [prev, c.bought_next pending, (gap i).1]
        simp only [Panel.shrink, Panel.marks, Nat.sub_sub_self (c.bought_le x e i)]
        have := List.count_le_length (l := x.val.drop (c.bought x e i)) (a := v)
        rw [List.length_drop, x.property] at this
        omega
  rcases track with eq | done
  · rw [eq]
    have := actual r
    omega
  · omega

/-- A deterministic sequence of suffix lengths certifies the first `j`
rounds. A final suffix of length `t` suffices for the last `r` rounds,
with `s` extra rounds covering any overrun in the first stage. -/
theorem suffix_certificate (side : v ≠ .tie) (binary : x.val.count .tie = 0)
    (exactly : x.val.count v = c.quota m v) (u : ℕ → ℕ) (start : m ≤ u 0)
    (step : ∀ i < j, x.shrink v e (u i) ≤ u (i + 1))
    {t s : ℕ} (distance : u j ≤ t + s * (e + 1))
    (finish : x.marks v ((x.shrink v e)^[r] t) = 0) :
    c.rounds x e ≤ j + s + r := by
  have mono := x.shrink_mono v e
  have front : (x.shrink v e)^[j] m ≤ u j := by
    clear distance
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (mono (ih (fun i hi => step i (by omega)))).trans (step j (by omega))
  by_contra! late
  have pending := (c.residual_iff side binary exactly e (j + s)).mp (by omega)
  rw [Nat.add_comm j, Function.iterate_add_apply] at pending
  have decr := (x.shrink_distance v e ((x.shrink v e)^[j] m) s).resolve_right pending.ne'
  have near : (x.shrink v e)^[j + s] m ≤ t := by
    rw [Nat.add_comm j, Function.iterate_add_apply]
    omega
  rw [c.residual_iff side binary exactly, Nat.add_comm (j + s), Function.iterate_add_apply] at late
  exact Nat.not_le.mpr late ((x.marks_bounds v ((mono.iterate r) near)).1.trans finish.le)

end Cutoff
end SameVerdict
