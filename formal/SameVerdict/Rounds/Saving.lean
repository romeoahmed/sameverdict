module

public import SameVerdict.Schedule

/-!
# How soon is a saving guaranteed?

With no slack and unlimited capacity the batches shrink. Each answer
after the first in a follow-up batch saves one round. To certify a
saving of `k + 1` rounds we need only the first `d + 2k` answers.
-/

public section

namespace SameVerdict.Decision

variable {α V : Type} {m d k : Nat} (D : Decision α V m) {x y : Word α m}

/-- Zero allowance and unit prices make the earliest stop the next endpoint. -/
theorem next_unit (x : Word α m) (i : Nat) :
    (D.audit (.unit m) 0).greedy (i + 1) x =
      D.earliest x ((D.audit (.unit m) 0).greedy i x) := by
  let A := D.audit (.unit m) 0
  by_cases done : D.stop x ≤ A.greedy i x
  · have paid : A.greedy i x ≤ D.stop x := A.greedy_legal.paid i x
    rw [A.greedy_stops ((D.decided_iff _).mpr done), D.earliest_of_done done]
    exact Nat.le_antisymm paid done
  · have fit := Nat.le_trans (D.earliest_le (x := x) (t := A.greedy i x) rfl) (D.stop_le x)
    rw [Audit.greedy, D.step_eq _ (Nat.lt_of_not_ge done), Schedule.unit_endpoint,
      Nat.add_zero, Nat.min_eq_right fit]

/-- The first batch buys exactly the minimum certificate size. -/
theorem first_unit (least : D.Minimum d) (x : Word α m) :
    (D.audit (.unit m) 0).greedy 1 x = d := by
  rw [D.next_unit x 0, Audit.greedy]
  obtain ⟨y, eq⟩ := least.2
  obtain ⟨lower, z, hit⟩ := D.minimum x
  exact Nat.le_antisymm (eq ▸ lower y) (hit ▸ least.1 z)

/-- If a request buys at least `w` answers, so did every earlier request. -/
theorem before_batch (least : D.Minimum d) (i : Nat) {w : Nat}
    (step : (D.audit (.unit m) 0).greedy (i + 1) x + w ≤
      (D.audit (.unit m) 0).greedy (i + 1 + 1) x) :
    w ≤ d ∧ d + i * w ≤ (D.audit (.unit m) 0).greedy (i + 1) x := by
  induction i with
  | zero =>
    have dec := (D.staircase x ((D.audit (.unit m) 0).greedy_advance 0 x)).2
    rw [← D.next_unit, ← D.next_unit] at dec
    have first : (D.audit (.unit m) 0).greedy (0 + 1) x = d := D.first_unit least x
    omega
  | succ i ih =>
    have mono := (D.audit (.unit m) 0).greedy_advance (i + 1) x
    have dec := (D.staircase x mono).2
    rw [← D.next_unit, ← D.next_unit] at dec
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

/-- Until a decision each round buys at least one answer. This bounds
the work left after any request, even if that request overshot the stop. -/
theorem rounds_le_from (S : Schedule) (x : Word α m) (e i : Nat) :
    D.rounds S x e ≤ i + (D.stop x - (D.audit S e).greedy i x) := by
  let A := D.audit S e
  suffices go : ∀ n j, D.stop x ≤ A.greedy j x + n → D.rounds S x e ≤ j + n from
    go (D.stop x - A.greedy i x) i (by omega)
  intro n
  induction n with
  | zero => exact fun _ hit => (D.rounds_le_iff S).mpr hit
  | succ n ih =>
    intro j le
    by_cases done : D.stop x ≤ A.greedy j x
    · exact Nat.le_trans ((D.rounds_le_iff S).mpr done) (Nat.le_add_right ..)
    have advance : A.greedy j x < A.greedy (j + 1) x := by
      rw [Audit.greedy]
      exact A.step_progress _ (mt (D.decided_iff S).mp done)
    exact Nat.le_trans (ih (j + 1) (by omega)) (by omega)

/-- A saving of more than `k` rounds is witnessed by an order issued
after reading at most `d + 2k` answers. No further outcomes are needed. -/
theorem saving_iff (least : D.Minimum d) (pos : 0 < d) (x : Word α m) (k : Nat) :
    D.rounds (.unit m) x 0 + k < D.stop x + 1 - d ↔
      ∃ i, (D.audit (.unit m) 0).greedy i x ≤ d + 2 * k ∧
        d + i + k < (D.audit (.unit m) 0).greedy (i + 1) x := by
  let A := D.audit (.unit m) 0
  let r := D.rounds (.unit m) x 0
  have endAt : D.stop x ≤ A.greedy r x := (D.rounds_le_iff _).mp (Nat.le_refl _)
  constructor
  · intro saved
    -- The first crossing must come from a batch of width at least two.
    have first (i : Nat) (hit : d + i + k < A.greedy (i + 1) x) :
        ∃ j, A.greedy j x ≤ d + 2 * k ∧ d + j + k < A.greedy (j + 1) x := by
      induction i with
      | zero => rw [D.first_unit least] at hit; omega
      | succ i ih =>
        by_cases prev : d + i + k < A.greedy (i + 1) x
        · exact ih prev
        · have step : A.greedy (i + 1) x + 2 ≤ A.greedy (i + 1 + 1) x := by omega
          have : d + i * 2 ≤ A.greedy (i + 1) x := (D.before_batch least i step).2
          exact ⟨i + 1, by omega, hit⟩
    have live : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero, Audit.greedy] at endAt
      exact Nat.not_le.mpr pos (Nat.le_trans (least.1 x) endAt)
    apply first (r - 1)
    rw [Nat.sub_add_cancel live]
    omega
  · rintro ⟨i, _, hit⟩
    change d + i + k < A.greedy (i + 1) x at hit
    have left := D.rounds_le_from (.unit m) x 0 (i + 1)
    have paid : A.greedy (i + 1) x ≤ D.stop x := A.greedy_legal.paid (i + 1) x
    change r ≤ i + 1 + (D.stop x - A.greedy (i + 1) x) at left
    omega

/-- A prefix determines the entire lower tail of the saving, including
whether there is any saving at all. This holds on each ordered word. -/
theorem saving_prefix (least : D.Minimum d) (pos : 0 < d)
    (same : x.val.take (d + 2 * k) = y.val.take (d + 2 * k)) :
    D.rounds (.unit m) x 0 + k < D.stop x + 1 - d ↔
      D.rounds (.unit m) y 0 + k < D.stop y + 1 - d := by
  rw [D.saving_iff least pos, D.saving_iff least pos]
  apply exists_congr
  intro i
  let A := D.audit (.unit m) 0
  suffices go : ∀ u v : Word α m, u.val.take (d + 2 * k) = v.val.take (d + 2 * k) →
      A.greedy i u ≤ d + 2 * k ∧ d + i + k < A.greedy (i + 1) u →
      A.greedy i v ≤ d + 2 * k ∧ d + i + k < A.greedy (i + 1) v from
    ⟨go x y same, go y x same.symm⟩
  rintro u v agree ⟨bound, hit⟩
  have seen : A.view (A.greedy i u) u = A.view (A.greedy i u) v := prefix_eq bound agree
  have eq := A.greedy_legal.agree i u v seen
  exact ⟨eq ▸ bound, A.greedy_legal.causal i u v eq seen ▸ hit⟩

/-- A strict saving is equivalent to being able to order at least two
more units immediately after the first response. -/
theorem strict_saving_iff (least : D.Minimum d) (pos : 0 < d) (x : Word α m) :
    D.rounds (.unit m) x 0 < D.stop x + 1 - d ↔ d + 1 < D.earliest x d := by
  rw [← Nat.add_zero (D.rounds _ _ _), D.saving_iff least pos]
  simp only [Nat.mul_zero, Nat.add_zero]
  constructor
  · rintro ⟨i, bound, hit⟩
    cases i with
    | zero => rw [D.first_unit least] at hit; omega
    | succ i =>
      rw [D.next_unit] at hit
      have := (D.staircase x bound).1
      omega
  · intro gap
    refine ⟨1, Nat.le_of_eq (D.first_unit least x), ?_⟩
    rwa [D.next_unit, D.first_unit least]

end SameVerdict.Decision
