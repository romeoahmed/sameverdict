module

public import SameVerdict.Feedback
public import SameVerdict.Schedule

/-!
# Exact hard deadlines for symmetric decisions

On a single word, adaptive greedy reaches exactly the fixed checkpoints
and needs the whole panel. The word depends only on the decision rule.
This makes the fixed schedule optimal for a guarantee over all inputs.
-/

@[expose] public section

namespace SameVerdict

namespace Schedule

variable (S : Schedule) {m d e r : Nat}

/-- Fixed checkpoints, padded by the last position after the panel is exhausted. -/
def checkpoint (m d e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if d = 0 then 0 else
      let t := checkpoint m d e n
      S.endpoint m e n t (max d (t + 1))

theorem checkpoint_le (n : Nat) : S.checkpoint m d e n ≤ m := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [checkpoint]
    split
    · exact Nat.zero_le _
    · exact (S.le_endpoint_iff.mp (Nat.le_refl _)).1

theorem checkpoint_advance (n : Nat) : S.checkpoint m d e n ≤ S.checkpoint m d e (n + 1) := by
  rw [checkpoint]
  split
  · subst d
    cases n <;> simp [checkpoint]
  · apply S.le_endpoint_iff.mpr
    exact ⟨S.checkpoint_le n, Nat.le_add_right _ _, Nat.le_trans (S.mono (by omega))
      (Nat.le_add_right _ _)⟩

theorem checkpoint_mono {f : Nat} (le : e ≤ f) :
    S.checkpoint m d e r ≤ S.checkpoint m d f r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [checkpoint, checkpoint]
    split
    · exact Nat.le_refl _
    · exact S.endpoint_mono ih (by omega) le

/-- Compare two horizons on the same nondecreasing price list and capacity
calendar. A shorter panel with no more positions after its minimum stop
has no more positions left after any number of fixed checkpoints. -/
theorem checkpoint_shift {n d' : Nat} (sorted : S.Sorted n) (le : m ≤ n)
    (pos : 0 < d) (span : d' ≤ d + (n - m)) :
    S.checkpoint n d' e r ≤ S.checkpoint m d e r + (n - m) := by
  induction r with
  | zero => simp [checkpoint]
  | succ r ih =>
    rw [checkpoint, checkpoint, ite_eq_right (Nat.ne_of_gt pos)]
    split
    · exact Nat.zero_le _
    · exact S.endpoint_shift sorted (by omega) ih (by omega)

/-- Total capacity before round r. -/
def room : Nat → Nat
  | 0 => 0
  | r + 1 => room r + S.width r

theorem room_bound (m d e r : Nat) : S.checkpoint m d e r ≤ S.room r := by
  induction r with
  | zero => simp [checkpoint, room]
  | succ r ih =>
    rw [checkpoint, room]
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (S.le_endpoint_iff.mp (Nat.le_refl _)).2.1 (Nat.add_le_add_right ih _)

/-- At the price of a full panel only capacity can limit an order. -/
theorem full (pos : 0 < d) (m r : Nat) :
    S.checkpoint m d (S.price m - S.price d) r = min m (S.room r) := by
  induction r with
  | zero => simp [checkpoint, room]
  | succ r ih =>
    rw [checkpoint, ite_eq_right (Nat.ne_of_gt pos), ih]
    dsimp only
    apply eq_of_same_bounds
    intro i
    rw [le_endpoint_iff, room]
    constructor
    · rintro ⟨_, _, _⟩
      omega
    · intro le
      have := S.mono (show i ≤ m by omega)
      have := S.mono (Nat.le_max_left d (min m (S.room r) + 1))
      omega

/-- Remove the first d−1 slots across the calendar, then count at most
e+1 remaining slots per round. No checkpoint simulation is needed. -/
def usable (d e : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => usable d e r + min (e + 1) (S.width r - (d - 1 - S.room r))

/-- A sharp capacity test at unit price. In particular, the timing of the
available slots matters even when total capacity is fixed. -/
theorem calendar_iff {t : Nat} (linear : ∀ i ≤ m, S.price i = i)
    (pos : 0 < d) (init : d ≤ t) (fit : t ≤ m) :
    t ≤ S.checkpoint m d e r ↔ t + 1 - d ≤ S.usable d e r := by
  let a := d - 1
  have decompose (n : Nat) :
      a - S.checkpoint m d e n = a - S.room n ∧
      S.checkpoint m d e n - a = min (m - a) (S.usable d e n) := by
    induction n with
    | zero => simp [checkpoint, room, usable]
    | succ n ih =>
      rw [checkpoint, ite_eq_right (Nat.ne_of_gt pos)]
      dsimp only
      rw [S.endpoint_of_unit_price linear, room, usable]
      omega
  have := decompose r
  omega

end Schedule

namespace Audit

/-- Compare a stopped greedy trajectory to an advancing sequence of checkpoints
that prescribes the same next order whenever the trajectory is still open. -/
theorem meets_iff {X V D : Type} (A : Audit X V D) (x : X) (g : Nat → Nat)
    (start : g 0 = 0) (advance : ∀ n, g n ≤ g (n + 1))
    (next : ∀ n, ¬ A.Decided x (g n) → A.step x n (g n) = g (n + 1)) (r : Nat) :
    A.Decided x (A.greedy r x) ↔ A.Decided x (g r) := by
  have track : ∀ n, A.greedy n x ≤ g n ∧
      (¬ A.Decided x (A.greedy n x) → A.greedy n x = g n) := by
    intro n
    induction n with
    | zero => simp [greedy, start]
    | succ n ih =>
      by_cases done : A.Decided x (A.greedy n x)
      · rw [A.greedy_stops done]
        exact ⟨Nat.le_trans ih.1 (advance n), fun no => (no done).elim⟩
      · have eq := ih.2 done
        rw [greedy, eq, next n (eq ▸ done)]
        exact ⟨Nat.le_refl _, fun _ => rfl⟩
  obtain ⟨bound, eq⟩ := track r
  exact ⟨fun hd => A.decided_mono hd bound, fun hd =>
    Classical.byContradiction fun no => no ((eq no).symm ▸ hd)⟩

end Audit

namespace Decision

variable {α V : Type} {m d : Nat} (D : Decision α V m) (S : Schedule) {x : Word α m}

/-- No purchase policy can fit more observations into a calendar. -/
theorem policy_le_room {e : Nat} {q : Nat → Word α m → Nat}
    (policy : (D.audit S e).Policy q) (x : Word α m) (r : Nat) : q r x ≤ S.room r := by
  induction r with
  | zero => exact Nat.le_of_eq (policy.start x)
  | succ r ih => exact Nat.le_trans (policy.batch r x) (Nat.add_le_add_right ih _)

theorem zero_of_minimum (least : D.Minimum 0) (x : Word α m) : D.stop x = 0 := by
  obtain ⟨y, hy⟩ := least.2
  exact Nat.eq_zero_of_le_zero (D.stop_of_perm (Nat.le_of_eq hy) (by simp))

/-- At each length t some open history can settle at the earliest position
allowed by the initial certificate size and the fact that it is still open. -/
theorem blind_earliest (least : D.Minimum d) (pos : 0 < d) {t : Nat} (lt : t < m) :
    ∃ y, D.stop y = max d (t + 1) := by
  obtain ⟨x, _, hard⟩ := D.tight_word least pos
  rw [← hard t lt]
  exact (D.earliest_attained x t).imp fun _ h => h.2

/-- A continue signal alone gives exactly the fixed checkpoints. -/
theorem fixed_iff (least : D.Minimum d) (x : Word α m) (e r : Nat) :
    (∃ q, (D.audit S e).blind.restricted.Legal q ∧ D.stop x ≤ q r x) ↔
      D.stop x ≤ S.checkpoint m d e r := by
  let A := D.audit S e
  have decide (i : Nat) : A.blind.restricted.Decided x i ↔ D.stop x ≤ i :=
    A.blind.decided_iff.trans (D.decided_iff S)
  simp only [← decide]
  rw [← A.blind.restricted.deadline_iff]
  apply Audit.meets_iff _ _ _ rfl (fun n => S.checkpoint_advance n)
  intro n pending
  let t := S.checkpoint m d e n
  have lt : t < D.stop x := Nat.lt_of_not_ge (mt (decide _).mpr pending)
  have pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro zero
    subst d
    rw [D.zero_of_minimum least x] at lt
    omega
  obtain ⟨y, attain⟩ := D.blind_earliest least pos (Nat.lt_of_lt_of_le lt (D.stop_le x))
  rw [Schedule.checkpoint, ite_eq_right (Nat.ne_of_gt pos)]
  apply eq_of_same_bounds
  intro j
  have openX := mt A.blind.decided_iff.mpr pending
  rw [Audit.le_step_iff _ pending, A.blind_safe_iff openX, Schedule.le_endpoint_iff]
  constructor
  · rintro ⟨bound, cap, bill⟩
    have openY : ¬ A.Decided y t := by
      rw [show A.Decided y t ↔ D.stop y ≤ t from D.decided_iff S, attain]
      omega
    refine ⟨bound, cap, ?_⟩
    change S.price j ≤ S.price (max d (t + 1)) + e
    rw [← attain]
    exact bill y openY
  · rintro ⟨bound, cap, bill⟩
    refine ⟨bound, cap, fun z hz => ?_⟩
    have spend : t < D.stop z := Nat.lt_of_not_ge (mt (D.decided_iff S).mpr hz)
    exact Nat.le_trans bill (Nat.add_le_add_right
      (S.mono (Nat.max_le.mpr ⟨least.1 z, spend⟩)) e)

/-- Feedback can only improve on fixed checkpoints. Capacity still limits
the serial stops reachable by the same deadline. -/
theorem rounds_bounds (least : D.Minimum d) (x : Word α m) (e r : Nat) :
    (D.stop x ≤ S.checkpoint m d e r → D.rounds S x e ≤ r) ∧
    (D.rounds S x e ≤ r → D.stop x ≤ S.room r) := by
  rw [rounds_le_iff]
  refine ⟨fun hit => ?_, fun h => Nat.le_trans h
    (D.policy_le_room S (D.audit S e).greedy_legal.toPolicy x r)⟩
  obtain ⟨q, legal, done⟩ := (D.fixed_iff S least x e r).mpr hit
  exact (D.greedy_iff S).mpr ⟨q, (D.audit S e).blind.legal_of_restricted legal, done⟩

/-- Until the last serial answer, agreement with a tight word forces
exactly the fixed checkpoints, including the final request. -/
private theorem follows_tight {z : Word α m} (pos : 0 < d) (tight : D.Tight z d)
    (same : ∀ i < D.stop x, x.val.take i = z.val.take i) (e r : Nat) :
    D.rounds S x e ≤ r ↔ D.stop x ≤ S.checkpoint m d e r := by
  rw [rounds_le_iff, ← D.decided_iff S (e := e), ← D.decided_iff S (e := e)]
  apply (D.audit S e).meets_iff x _ rfl (fun n => S.checkpoint_advance n)
  intro n pending
  rw [D.decided_iff S, Nat.not_le] at pending
  have lt := Nat.lt_of_lt_of_le pending (D.stop_le x)
  have agree : (D.audit S e).view (S.checkpoint m d e n) x =
      (D.audit S e).view (S.checkpoint m d e n) z := same _ pending
  rw [(D.audit S e).step_congr n agree, Schedule.checkpoint,
    ite_eq_right (Nat.ne_of_gt pos), D.step_eq S (show _ < D.stop z by rwa [tight.1]),
    tight.2 _ lt]

/-- On a tight word even full feedback cannot improve the fixed deadline. -/
theorem tight_iff (pos : 0 < d) (tight : D.Tight x d) (e r : Nat) :
    (∃ q, (D.audit S e).Legal q ∧ D.stop x ≤ q r x) ↔ m ≤ S.checkpoint m d e r := by
  rw [← D.greedy_iff, ← D.rounds_le_iff, D.follows_tight S pos tight (fun _ _ => rfl), tight.1]

/-- For every attainable serial stop, one word attains the fixed round
bound for all prices, capacities, allowances and deadlines at once.
The policy must be legal on all inputs, even those with other stops. -/
theorem hard_at_stop (least : D.Minimum d) (pos : 0 < d) {t : Nat} (start : d ≤ t)
    (fit : t ≤ m) :
    ∃ x, D.stop x = t ∧ ∀ (S : Schedule) (e r : Nat),
      D.rounds S x e ≤ r ↔ t ≤ S.checkpoint m d e r := by
  obtain ⟨z, tight⟩ := D.tight_word least pos
  obtain ⟨x, same, stop⟩ := D.earliest_attained z (t - 1)
  rw [tight.2 _ (by omega)] at stop
  have hit : D.stop x = t := by omega
  refine ⟨x, hit, fun S e r => ?_⟩
  rw [D.follows_tight S pos tight (fun i _ => prefix_eq (by omega) same.symm), hit]

/-- The fixed checkpoint is the sharp guarantee for all words with
serial stop at most t. At t = m this is the hard deadline. -/
theorem covers_iff (least : D.Minimum d) (pos : 0 < d) {t : Nat} (start : d ≤ t)
    (fit : t ≤ m) (e r : Nat) :
    (∀ x, D.stop x ≤ t → D.rounds S x e ≤ r) ↔ t ≤ S.checkpoint m d e r := by
  obtain ⟨x, hit, hard⟩ := D.hard_at_stop least pos start fit
  exact ⟨fun all => (hard S e r).mp (all x (Nat.le_of_eq hit)),
    fun reach y hy => (D.rounds_bounds S least y e r).1 (Nat.le_trans hy reach)⟩

/-- Choose the witness before the prices, capacities, allowance and deadline.
Greedy meets a deadline on this word exactly when the fixed schedule can
guarantee it. A constant decision needs no purchases. -/
theorem hard_word (least : D.Minimum d) :
    ∃ x, ∀ (S : Schedule) (e r : Nat), D.stop x ≤ (D.audit S e).greedy r x ↔
      d = 0 ∨ m ≤ S.checkpoint m d e r := by
  by_cases zero : d = 0
  · subst d
    obtain ⟨x, done⟩ := least.2
    exact ⟨x, fun _ _ _ => iff_of_true (done ▸ Nat.zero_le _) (.inl rfl)⟩
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨x, tight⟩ := D.tight_word least pos
  refine ⟨x, fun S e r => ?_⟩
  rw [D.greedy_iff, D.tight_iff S pos tight, or_iff_right zero]

/-- All symmetric decisions with the same minimum certificate size have
the same hard deadline, even at varying prices and round capacities. -/
theorem deadline_iff (least : D.Minimum d) (e r : Nat) :
    (∃ q, (D.audit S e).Legal q ∧ ∀ x, D.stop x ≤ q r x) ↔
      d = 0 ∨ m ≤ S.checkpoint m d e r := by
  constructor
  · rintro ⟨q, legal, done⟩
    obtain ⟨x, hard⟩ := D.hard_word least
    exact (hard S e r).mp ((D.greedy_iff S).mpr ⟨q, legal, done x⟩)
  · intro h
    refine ⟨_, (D.audit S e).greedy_legal, fun x => ?_⟩
    rw [← D.rounds_le_iff]
    apply (D.rounds_bounds S least x e r).1
    rcases h with rfl | bound
    · rw [D.zero_of_minimum least x]
      exact Nat.zero_le _
    · exact Nat.le_trans (D.stop_le x) bound

end Decision

/-- With unit prices and unlimited capacity, the first batch reaches
`min m (d + e)`. Later batches advance `e + 1` places until the panel ends.
The maximum on the left accounts for the initial state at round zero. -/
theorem Schedule.unit_checkpoints {m d e r : Nat} (pos : 0 < d) (fit : d ≤ m) :
    max (d - 1) ((unit m).checkpoint m d e r) = min m (d - 1 + r * (e + 1)) := by
  induction r with
  | zero => simp [checkpoint]; omega
  | succ r ih =>
    rw [checkpoint, ite_eq_right (Nat.ne_of_gt pos), Nat.succ_mul]
    dsimp only
    rw [unit_endpoint]
    lia

/-- The closed form applies to every target between d and m, including a
particular word's serial stop as well as the hard target m. -/
theorem Schedule.unit_reaches {m d t e r : Nat} (pos : 0 < d) (init : d ≤ t) (fit : t ≤ m) :
    t ≤ (unit m).checkpoint m d e r ↔ t + 1 - d ≤ r * (e + 1) := by
  have := unit_checkpoints (e := e) (r := r) pos (Nat.le_trans init fit)
  omega

theorem Decision.unit_deadline_iff {α V : Type} {m d : Nat} (D : Decision α V m)
    (least : D.Minimum d) (pos : 0 < d) (e r : Nat) :
    (∃ q, (D.audit (Schedule.unit m) e).Legal q ∧ ∀ x, D.stop x ≤ q r x) ↔
      m + 1 - d ≤ r * (e + 1) := by
  rw [D.deadline_iff _ least]
  obtain ⟨x, eq⟩ := least.2
  have fit : d ≤ m := eq ▸ D.stop_le x
  rw [or_iff_right (Nat.ne_of_gt pos)]
  exact Schedule.unit_reaches pos fit (Nat.le_refl _)

/-- Fix a public prefix of length `t` and count only future rounds.
The remaining size is `m - t` and the new minimum is `D.earliest x t - t`.
Subtracting cancels `t`. The allowance `e` stays fixed. -/
theorem Decision.remaining_iff {α V : Type} {m t : Nat} (D : Decision α V m)
    {x : Word α m} (pending : t < D.stop x) (e r : Nat) :
    (∃ q, ((D.after x t).audit (Schedule.unit (m - t)) e).Legal q ∧
      ∀ y, D.stop (x.fill t y) ≤ t + q r y) ↔ m + 1 - D.earliest x t ≤ r * (e + 1) := by
  have openX := D.open_earliest pending
  have fit := D.stop_le x
  simp only [← Nat.sub_le_iff_le_add']
  refine ((D.after x t).unit_deadline_iff (D.minimum_after x t) (by omega) e r).trans ?_
  omega

end SameVerdict
