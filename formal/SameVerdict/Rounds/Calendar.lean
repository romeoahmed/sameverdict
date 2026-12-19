module

public import SameVerdict.Rounds.Paths
public import SameVerdict.Rounds.Saving

/-!
# Capacity for exact finish times and deadlines

At zero allowance, a calendar preserves every round count precisely when
it accommodates every unconstrained request. For vote cutoffs the largest
request in each round depends only on panel size and the initial minimum.
For several protected deadlines only the next one matters in each round.
When all words must finish, the only constraint is on total capacity in
the early rounds.

With unit prices and a positive allowance, the sorted residual capacities
give a family of linear inequalities for the cost of a hard deadline.
-/

@[expose] public section

namespace SameVerdict

variable {m i H w : Nat}

namespace Decision

variable {α V : Type} (D : Decision α V m) (S : Schedule)
  (strict : ∀ a b, a < b → b ≤ m → S.price a < S.price b)

include strict in
private theorem clipped (x : Word α m) (i : Nat) :
    let t := (D.audit S 0).greedy i x
    (D.audit S 0).greedy (i + 1) x = min (D.earliest x t) (t + S.width i) := by
  intro t
  have fit : t ≤ m := (D.audit S 0).greedy_legal.bound i x
  by_cases done : D.stop x ≤ t
  · have bill : S.price t ≤ S.price (D.stop x) := (D.audit S 0).greedy_legal.paid i x
    have le : t ≤ D.stop x := Nat.le_of_not_gt fun h => Nat.not_le.mpr (strict _ _ h fit) bill
    rw [(D.audit S 0).greedy_stops ((D.decided_iff S).mpr done), D.earliest_of_done done]
    omega
  rw [Audit.greedy, D.step_eq _ (Nat.lt_of_not_ge done)]
  have bound : D.earliest x t ≤ m := Nat.le_trans (D.earliest_le rfl) (D.stop_le x)
  apply eq_of_same_bounds
  intro j
  rw [Schedule.le_endpoint_iff]
  constructor
  · rintro ⟨len, cap, cost⟩
    exact Nat.le_min.mpr ⟨Nat.le_of_not_gt fun h => Nat.not_le.mpr (strict _ _ h len) cost, cap⟩
  · intro h
    exact ⟨by omega, by omega, S.mono (by omega)⟩

include strict in
private theorem behind (y : Word α m) (j : Nat) :
    (D.audit S 0).greedy j y ≤ (D.audit (.unit m) 0).greedy j y := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [D.clipped S strict, D.next_unit]
    exact Nat.le_trans (Nat.min_le_left ..) (D.staircase y ih).1

include strict in
/-- If no order can pass u by more than one unit at a time, failing to
reach u by round j forces a miss even with unlimited later capacity. -/
private theorem lag {x : Word α m} {j u : Nat} (fit : u ≤ D.stop x)
    (slow : ∀ t < D.stop x, D.earliest x t ≤ max u (t + 1))
    (short : (D.audit S 0).greedy j x < u) :
    j + (D.stop x - u) < D.rounds S x 0 := by
  let B := D.audit S 0
  have behind (n : Nat) (bound : u + n ≤ D.stop x) : B.greedy (j + n) x < u + n := by
    induction n with
    | zero => exact short
    | succ n ih =>
      have prev := ih (by omega)
      rw [← Nat.add_assoc, D.clipped S strict]
      refine Nat.lt_of_le_of_lt (Nat.min_le_left ..) (Nat.lt_of_le_of_lt (slow _ ?_) ?_)
      · change B.greedy (j + n) x < D.stop x
        omega
      · change max u (B.greedy (j + n) x + 1) < u + n.succ
        omega
  rw [← Nat.not_le, D.rounds_le_iff]
  have last := behind (D.stop x - u) (by omega)
  rw [Nat.add_sub_of_le fit] at last
  exact Nat.not_le.mpr last

include strict in
/-- With no extra spending a hard deadline splits the calendar in two.
Reserve the last m − d rounds for singletons. Earlier slots must cover d. -/
theorem zero_deadline_iff {d : Nat} (least : D.Minimum d) (H : Nat) :
    (∀ x, D.rounds S x 0 ≤ H) ↔ d ≤ S.room (H - (m - d)) := by
  by_cases zero : d = 0
  · subst d
    simp [D.rounds_le_iff, D.zero_of_minimum least]
  let j := H - (m - d)
  let B := D.audit S 0
  constructor
  · intro done
    obtain ⟨x, last, hard⟩ := D.tight_word least (Nat.pos_of_ne_zero zero)
    have room : B.greedy j x ≤ S.room j := D.policy_le_room S B.greedy_legal.toPolicy x j
    apply Nat.le_of_not_gt
    intro small
    have slow (t : Nat) (lt : t < D.stop x) : D.earliest x t ≤ max d (t + 1) :=
      Nat.le_of_eq (hard t (by omega))
    have miss := D.lag S strict (least.1 x) slow (Nat.lt_of_le_of_lt room small)
    have := done x
    unfold j at miss
    omega
  · intro capacity x
    have buy (r : Nat) : min d (S.room r) ≤ B.greedy r x := by
      induction r with
      | zero => simp [Schedule.room]
      | succ r ih =>
        obtain ⟨y, _, hit⟩ := D.earliest_attained x (B.greedy r x)
        have lower : d ≤ D.earliest x (B.greedy r x) := hit ▸ least.1 y
        rw [Schedule.room, D.clipped S strict]
        change _ ≤ min (D.earliest x (B.greedy r x)) (B.greedy r x + S.width r)
        omega
    have reach : d ≤ B.greedy j x := Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, capacity⟩)
      (buy j)
    have := D.stop_le x
    have enough := D.rounds_le_from S x 0 j
    change _ ≤ j + (D.stop x - B.greedy j x) at enough
    have early : m - d < H := by
      apply Nat.lt_of_not_ge
      intro h
      rw [Nat.sub_eq_zero_of_le h, Schedule.room] at capacity
      omega
    unfold j at *
    omega

include strict in
/-- Missing even one unconstrained order delays some completion that
decides at its endpoint. This holds for every symmetric decision. -/
theorem no_delay_iff :
    (∀ x, D.rounds S x 0 = D.rounds (.unit m) x 0) ↔
    ∀ i x, (D.audit (.unit m) 0).greedy (i + 1) x ≤
      (D.audit (.unit m) 0).greedy i x + S.width i := by
  let A := D.audit (.unit m) 0
  constructor
  · intro exactTime i x
    obtain ⟨y, same, hit⟩ := D.earliest_attained x (A.greedy i x)
    have eq : A.greedy i x = A.greedy i y := A.greedy_legal.agree i x y same
    rw [D.next_unit, ← hit]
    have done : D.rounds (.unit m) y 0 ≤ i + 1 := by
      rw [rounds_le_iff, ← A.greedy_legal.causal i x y eq same, D.next_unit]
      exact Nat.le_of_eq hit
    rw [← exactTime] at done
    exact Nat.le_trans ((D.rounds_le_iff S).mp done)
      (Nat.le_trans ((D.audit S 0).greedy_legal.batch i y)
        (Nat.add_le_add_right (Nat.le_trans (D.behind S strict y i) (Nat.le_of_eq eq.symm)) _))
  · intro room x
    have equal (i : Nat) : (D.audit S 0).greedy i x = (D.audit (.unit m) 0).greedy i x := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have fit := room i x
        rw [D.next_unit] at fit
        rw [D.clipped S strict, ih, D.next_unit, Nat.min_eq_left fit]
    unfold rounds
    simp only [equal]

end Decision

namespace Cutoff

variable (c : Cutoff)

/-- Peak demand in round `i`, indexing the first round by zero. -/
def peak (m i : Nat) : Nat :=
  min (c.minimum m) ((m + 1 - c.minimum m) / (i + 1))

/-- If the only target is round H, the last few units may be bought
one at a time. Use for `i < H ≤ m + 1 - d`. -/
def slots (m H i : Nat) : Nat :=
  if i = 0 then c.minimum m
  else min (c.peak m i) (1 + (m + 1 - c.minimum m - H) / i)

private theorem le_peak :
    w ≤ c.peak m i ↔ w ≤ c.minimum m ∧ (i + 1) * w ≤ m + 1 - c.minimum m := by
  rw [peak, Nat.le_min, Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm w]

private theorem le_slots (fit : H ≤ m + 1 - c.minimum m) :
    w ≤ c.slots m H i ↔ w ≤ c.peak m i ∧ i * w + H ≤ m + 1 - c.minimum m + i := by
  cases i with
  | zero =>
    have : 2 * c.minimum m ≤ m + 1 := by rw [minimum_eq]; omega
    simp [slots, le_peak]
    omega
  | succ i =>
    have bound : w ≤ 1 + (m + 1 - c.minimum m - H) / (i + 1) ↔
        w - 1 ≤ (m + 1 - c.minimum m - H) / (i + 1) := by
      rw [Nat.sub_le_iff_le_add, Nat.add_comm 1]
    rw [slots, ite_eq_right (Nat.succ_ne_zero _), Nat.le_min, bound,
      Nat.le_div_iff_mul_le (show 0 < i + 1 by omega), Nat.mul_comm (w - 1),
      Nat.mul_sub, Nat.mul_one]
    omega

/-- No unrestricted request exceeds the peak in its round. -/
theorem request_le_peak (x : Panel m) (i : Nat) :
    (c.audit (.unit m) m 0).greedy (i + 1) x ≤
      (c.audit (.unit m) m 0).greedy i x + c.peak m i := by
  cases i with
  | zero =>
    have init : 2 * c.minimum m ≤ m + 1 := by rw [minimum_eq]; omega
    rw [(c.decision m).first_unit (c.isMinimum m), Audit.greedy, peak, Nat.div_one]
    omega
  | succ i =>
    let A := c.audit (.unit m) m 0
    let w := A.greedy (i + 1 + 1) x - A.greedy (i + 1) x
    have pay : A.greedy (i + 1) x ≤ c.stop x := A.greedy_legal.paid (i + 1) x
    have step : A.greedy (i + 1) x + w = A.greedy (i + 1 + 1) x :=
      Nat.add_sub_of_le (A.greedy_advance (i + 1) x)
    have prior := (c.decision m).before_batch (c.isMinimum m) i (Nat.le_of_eq step)
    have ceiling := (c.path_of_panel x).ceiling _ pay
    rw [← Decision.next_unit] at ceiling
    have control : w ≤ c.peak m (i + 1) := by
      rw [le_peak, Nat.succ_mul, Nat.succ_mul]
      simp only [A, audit] at *
      omega
    exact Nat.le_trans (Nat.le_of_eq step.symm)
      (Nat.add_le_add_left control _)

variable (S : Schedule) (strict : ∀ a b, a < b → b ≤ m → S.price a < S.price b)

include strict in
/-- A witness buys d units, i batches of width w, then singletons
through round H. A shortfall in batch i cannot be recovered. -/
private theorem required (before : i < H) (pos : 0 < w) (peak : w ≤ c.peak m i)
    (room : i * w + H ≤ m + 1 - c.minimum m + i)
    (keep : ∀ x : Panel m, c.rounds x 0 ≤ H → c.rounds x 0 S ≤ H) : w ≤ S.width i := by
  let d := c.minimum m
  let u := d + i * w
  let s := u + (H - (i + 1))
  obtain ⟨small, size⟩ := c.le_peak.mp peak
  rw [Nat.succ_mul] at size
  have init : 2 * d ≤ m + 1 := by unfold d; rw [minimum_eq]; omega
  have base : d ≤ u := Nat.le_add_right ..
  have bound : u + w ≤ m + 1 := by unfold u d; omega
  have fit : s ≤ m := by unfold s u d; omega
  have path := anchor_path fit (show d = 0 → s = 0 by unfold d; omega)
    small base (show u ≤ s from Nat.le_add_right ..) init bound
  obtain ⟨x, _, hit, eq⟩ := c.panel_of_path path
  unfold anchor at eq
  let A := c.audit (.unit m) m 0
  let B := c.audit S m 0
  have visit (j : Nat) (hj : j ≤ i) : A.greedy (j + 1) x = d + j * w := by
    induction j with
    | zero => simp [(c.decision m).first_unit (c.isMinimum m), d, A, audit]
    | succ j ih =>
      have fits := Nat.mul_le_mul_right w hj
      rw [Nat.succ_mul] at fits
      rw [Decision.next_unit, ih (by omega), Nat.succ_mul, eq _ (by unfold s u; omega)]
      unfold s u
      omega
  have fast : c.rounds x 0 ≤ H := by
    rw [rounds_eq]
    have left := (c.decision m).rounds_le_from (.unit m) x 0 (i + 1)
    change _ ≤ i + 1 + (c.stop x - A.greedy (i + 1) x) at left
    rw [visit i (Nat.le_refl _), hit] at left
    unfold s u at left
    omega
  apply Nat.le_of_not_gt
  intro short
  have prev : A.greedy i x + w ≤ u := by
    cases i with
    | zero => simpa [A, Audit.greedy, u, d] using small
    | succ i =>
      rw [visit i (by omega)]
      unfold u
      rw [Nat.succ_mul]
      omega
  have behind : B.greedy i x ≤ A.greedy i x := (c.decision m).behind S strict x i
  have cap : B.greedy (i + 1) x ≤ B.greedy i x + S.width i := B.greedy_legal.batch i x
  have slow (t : Nat) (lt : t < c.stop x) : (c.decision m).earliest x t ≤ max u (t + 1) := by
    rw [eq _ (by omega)]
    omega
  have miss := (c.decision m).lag S strict (x := x) (j := i + 1)
    (show u ≤ c.stop x by rw [hit]; exact Nat.le_add_right ..) slow
    (show B.greedy (i + 1) x < u by omega)
  rw [← rounds_eq] at miss
  change i + 1 + (c.stop x - u) < c.rounds x 0 S at miss
  have := keep x fast
  unfold s at hit
  omega

include strict in
/-- Preserve precisely the set of panels finishing by H. A smaller
earlier order is harmless if one answer per remaining round suffices. -/
theorem by_deadline_iff (fit : H ≤ m + 1 - c.minimum m) :
    (∀ x : Panel m, c.rounds x 0 ≤ H ↔ c.rounds x 0 S ≤ H) ↔
      ∀ i < H, c.slots m H i ≤ S.width i := by
  constructor
  · intro keep i before
    by_cases pos : 0 < c.slots m H i
    · obtain ⟨peak, room⟩ := (c.le_slots fit).mp (Nat.le_refl (c.slots m H i))
      exact c.required S strict before pos peak room (fun x => (keep x).mp)
    · omega
  intro room x
  have unlimited (hit : c.rounds x 0 S ≤ H) : c.rounds x 0 ≤ H := by
    rw [rounds_le_iff, trace_eq_greedy] at hit ⊢
    exact Nat.le_trans hit ((c.decision m).behind S strict x H)
  refine ⟨?_, unlimited⟩
  intro fast
  apply Nat.le_of_not_gt
  intro miss
  let A := c.audit (.unit m) m 0
  let B := c.audit S m 0
  -- Before a miss, no request could have been clipped.
  have agree (j : Nat) (hj : j ≤ H) : B.greedy j x = A.greedy j x := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have eq := ih (by omega)
      rw [Decision.clipped _ S strict, eq, ← Decision.next_unit]
      apply Nat.min_eq_left
      apply Nat.le_of_not_gt
      intro short
      change A.greedy i x + S.width i < A.greedy (i + 1) x at short
      have peak : S.width i + 1 ≤ c.peak m i := by
        have le : A.greedy (i + 1) x ≤ A.greedy i x + c.peak m i := c.request_le_peak x i
        omega
      refine Nat.not_succ_le_self _ (Nat.le_trans ((c.le_slots fit).mpr ⟨peak, ?_⟩) (room i hj))
      have bill : B.greedy (i + 1) x = A.greedy i x + S.width i := by
        rw [Decision.clipped _ S strict, eq, ← Decision.next_unit]
        exact Nat.min_eq_right (Nat.le_of_lt short)
      have left := (c.decision m).rounds_le_from S x 0 (i + 1)
      rw [← rounds_eq, bill] at left
      change c.rounds x 0 S ≤ i + 1 + (c.stop x - (A.greedy i x + S.width i)) at left
      have := c.stop_le x
      cases i with
      | zero => simpa using fit
      | succ j =>
        rw [Nat.lt_iff_add_one_le, Nat.add_assoc] at short
        have prior := ((c.decision m).before_batch (c.isMinimum m) j (x := x)
          (w := S.width (j + 1) + 1) short).2
        rw [Nat.succ_mul, Nat.mul_succ]
        rw [Nat.mul_add, Nat.mul_one] at prior
        change _ ≤ A.greedy (j + 1) x at prior
        omega
  apply Nat.not_le.mpr miss
  rw [rounds_le_iff, trace_eq_greedy, agree H (Nat.le_refl _)]
  rwa [rounds_le_iff, trace_eq_greedy] at fast

include strict in
/-- Covering every peak preserves every completion time. Conversely,
protecting the deadline of the peak's own round requires its full width. -/
theorem no_delay_iff :
    (∀ x : Panel m, c.rounds x 0 S = c.rounds x 0) ↔ ∀ i, c.peak m i ≤ S.width i := by
  constructor
  · intro keep i
    by_cases pos : 0 < c.peak m i
    · have bound := (c.le_peak.mp (Nat.le_refl (c.peak m i))).2
      rw [Nat.succ_mul] at bound
      exact c.required S strict (Nat.lt_succ_self i) pos (Nat.le_refl _) (by omega)
        (fun x hit => by rwa [keep])
    · omega
  · intro room
    simp only [rounds_eq, Decision.no_delay_iff _ _ strict]
    exact fun i x => Nat.le_trans (c.request_le_peak x i) (Nat.add_le_add_left (room i) _)

/-- The smallest positive capacity at index `i` for a list of deadlines.
Only deadlines after `i` can constrain this purchase. -/
def reserved (m : Nat) (deadlines : List Nat) (i : Nat) :=
  (1 :: deadlines.map (fun h => if i < h then c.slots m h i else 0)).max (by simp)

private theorem reserved_le {deadlines : List Nat} {k : Nat} :
    c.reserved m deadlines i ≤ k ↔ 1 ≤ k ∧ ∀ h ∈ deadlines, i < h → c.slots m h i ≤ k := by
  simp only [reserved, List.max_le_iff, List.forall_mem_cons, List.forall_mem_map]
  grind

include strict in
/-- Covering a collection of deadlines is equivalent to meeting one
pointwise capacity floor, regardless of the order in which they are given. -/
theorem reservations_iff {deadlines : List Nat}
    (fit : ∀ h ∈ deadlines, h ≤ m + 1 - c.minimum m) :
    (∀ h ∈ deadlines, ∀ x : Panel m, c.rounds x 0 ≤ h ↔ c.rounds x 0 S ≤ h) ↔
      ∀ i, c.reserved m deadlines i ≤ S.width i := by
  constructor
  · intro keep i
    exact c.reserved_le.mpr ⟨S.pos i, fun h mem =>
      (c.by_deadline_iff S strict (fit h mem)).mp (keep h mem) i⟩
  · intro room h mem
    exact (c.by_deadline_iff S strict (fit h mem)).mpr fun i =>
      (c.reserved_le.mp (room i)).2 h mem

/-- The next protected deadline sets the maximum for this round. -/
theorem reserved_eq {deadlines : List Nat} (mem : H ∈ deadlines) (after : i < H)
    (first : ∀ h ∈ deadlines, i < h → H ≤ h) :
    c.reserved m deadlines i = max 1 (c.slots m H i) := by
  apply Nat.le_antisymm
  · refine c.reserved_le.mpr ⟨by omega, fun h hh hi => ?_⟩
    have le := Nat.div_le_div_right (Nat.sub_le_sub_left (first h hh hi) (m + 1 - c.minimum m))
      (c := i)
    unfold slots
    split <;> omega
  · have bounds := c.reserved_le.mp (Nat.le_refl (c.reserved m deadlines i))
    exact Nat.max_le.mpr ⟨bounds.1, bounds.2 H mem after⟩

/-- Minimum total capacity through the last protected deadline. -/
def reservation (m : Nat) (deadlines : List Nat) :=
  ((List.range (deadlines.max?.getD 0)).map (fun i => c.reserved m deadlines i)).sum

/-- The coordinatewise minima are jointly attainable at unit prices.
With positive unit costs no schedule can use fewer slots. -/
theorem reservation_le_iff {deadlines : List Nat}
    (fit : ∀ h ∈ deadlines, h ≤ m + 1 - c.minimum m) (budget : Nat) :
    c.reservation m deadlines ≤ budget ↔ ∃ T : Schedule,
      (∀ a b, a < b → b ≤ m → T.price a < T.price b) ∧
      (∀ h ∈ deadlines, ∀ x : Panel m, c.rounds x 0 ≤ h ↔ c.rounds x 0 T ≤ h) ∧
      ((List.range (deadlines.max?.getD 0)).map T.width).sum ≤ budget := by
  constructor
  · intro cap
    have pos (i : Nat) : 0 < c.reserved m deadlines i :=
      (c.reserved_le.mp (Nat.le_refl _)).1
    let T := { Schedule.unit m with width := c.reserved m deadlines, pos }
    have inc : ∀ a b, a < b → b ≤ m → T.price a < T.price b := fun _ _ lt _ => lt
    exact ⟨T, inc, (c.reservations_iff T inc fit).mpr fun _ => Nat.le_refl _, cap⟩
  · rintro ⟨T, inc, keep, cap⟩
    have le := (c.reservations_iff T inc fit).mp keep
    refine Nat.le_trans ?_ cap
    unfold reservation
    generalize List.range _ = xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih => exact Nat.add_le_add (le i) ih

end Cutoff

namespace Schedule

/-- A capped sum is the least of the bounds obtained by charging a sorted
prefix at face value and every remaining item at the cap. -/
private theorem capped_sum_iff {xs : List Nat} (sorted : xs.Pairwise (· ≤ ·)) (c n : Nat) :
    n ≤ (xs.map (min c)).sum ↔
      ∀ j ≤ xs.length, n ≤ (xs.take j).sum + (xs.length - j) * c := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    specialize ih tail
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    constructor
    · intro le j hj
      cases j with
      | zero =>
        have bound := (ih _).mp (Nat.le_refl _) 0 (Nat.zero_le _)
        simp only [List.take_zero, List.sum_nil, Nat.zero_add, Nat.sub_zero, Nat.succ_mul] at *
        omega
      | succ j =>
        have bound := (ih (n - x)).mp (by omega) j (by omega)
        rw [List.take_succ_cons, List.sum_cons, Nat.succ_sub_succ]
        omega
    · intro cuts
      by_cases small : x ≤ c
      · rw [Nat.min_eq_right small, Nat.add_comm, ← Nat.sub_le_iff_le_add, ih]
        intro j hj
        have bound := cuts (j + 1) (Nat.succ_le_succ hj)
        rw [List.take_succ_cons, List.sum_cons, Nat.succ_sub_succ] at bound
        omega
      · have eq : xs.map (min c) = List.replicate xs.length c :=
          List.map_eq_replicate_iff.mpr fun y hy =>
            Nat.min_eq_left (Nat.le_trans (by omega) (first y hy))
        have bound := cuts 0 (Nat.zero_le _)
        rw [eq, List.sum_replicate_nat]
        simp only [List.take_zero, List.sum_nil, Nat.zero_add, Nat.sub_zero, Nat.succ_mul] at bound
        omega

/-- Cross out the first d − 1 slots in calendar order, then sort what remains. -/
def residualWidths (S : Schedule) (d r : Nat) : List Nat :=
  ((List.range r).map fun i => S.width i - (d - 1 - S.room i)).mergeSort

private theorem usable_eq (S : Schedule) (d e r : Nat) :
    S.usable d e r = ((S.residualWidths d r).map (min (e + 1))).sum := by
  unfold residualWidths
  rw [((List.mergeSort_perm _ _).map _).sum_nat]
  induction r with
  | zero => rfl
  | succ r ih => simp [usable, List.range_succ, ih]

end Schedule

/-- Each split gives a lower bound on the total allowance. They are jointly
sufficient. The last split checks that capacity alone can cover the panel. -/
theorem Decision.calendar_price_iff {α V : Type} {m d : Nat} (D : Decision α V m)
    (S : Schedule) (least : D.Minimum d) (pos : 0 < d)
    (linear : ∀ i ≤ m, S.price i = i) (e r : Nat) :
    (∃ q, (D.audit S e).Legal q ∧ ∀ x, D.stop x ≤ q r x) ↔
      ∀ j ≤ r, m + 1 - d ≤ ((S.residualWidths d r).take j).sum + (r - j) * (e + 1) := by
  obtain ⟨x, eq⟩ := least.2
  have fit : d ≤ m := eq ▸ D.stop_le x
  have sorted (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) xs
  have len : (S.residualWidths d r).length = r := by simp [Schedule.residualWidths]
  rw [D.deadline_iff _ least, or_iff_right (Nat.ne_of_gt pos),
    S.calendar_iff linear pos fit (Nat.le_refl _), S.usable_eq,
    Schedule.capped_sum_iff (show (S.residualWidths d r).Pairwise (· ≤ ·) from sorted _), len]

end SameVerdict
