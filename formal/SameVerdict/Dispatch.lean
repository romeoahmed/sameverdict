module

public import SameVerdict.Panel
public import SameVerdict.Schedule

/-!
# Executable cutoff scheduling

The two gaps compute the abstract greedy endpoint from the purchased prefix.
-/

@[expose] public section

namespace SameVerdict.Cutoff

variable (c : Cutoff) (S : Schedule) {m n t e r : Nat} {x : Panel m}

/-- The prefix problem for this cutoff, panel size and extra allowance. -/
abbrev audit (m e : Nat) := (c.decision m).audit S e

theorem decided_iff : (c.audit S m e).Decided x t ↔ c.stop x ≤ t :=
  (c.decision m).decided_iff S

/-- Compute the next endpoint from purchased observations only. -/
def dispatch (m e n : Nat) (xs : List Vote) : Nat :=
  let t := xs.length
  let d := c.gap xs (m - t)
  if d = 0 then t else S.endpoint m e n t (t + d)

theorem dispatch_eq_step (le : t ≤ m) :
    c.dispatch S m e n (x.val.take t) = (c.audit S m e).step x n t := by
  simp only [dispatch, List.length_take, x.property, Nat.min_eq_left le]
  by_cases done : c.stop x ≤ t
  · rw [ite_eq_left (c.known_iff.mp (c.stop_le_iff.mp done)),
      Audit.step_of_decided _ _ ((c.decided_iff S).mpr done)]
  have pending := Nat.lt_of_not_ge done
  rw [ite_eq_right (mt (c.stop_le_iff.mpr ∘ c.known_iff.mpr) done)]
  rw [(c.decision m).step_eq S pending, c.earliest_eq pending]

/-- Executable order trajectory. Repeating the last endpoint pads a stopped run. -/
def trace (e : Nat) : Nat → Panel m → Nat
  | 0, _ => 0
  | n + 1, x => c.dispatch S m e n (x.val.take (trace e n x))

theorem trace_eq_greedy (m e : Nat) :
    c.trace S (m := m) e = (c.audit S m e).greedy := by
  funext n x
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace, ih, Audit.greedy]
    exact c.dispatch_eq_step S ((c.audit S m e).greedy_bounds n x).1

theorem trace_legal (m e : Nat) : (c.audit S m e).Legal (c.trace S e) := by
  rw [trace_eq_greedy]
  exact Audit.greedy_legal _

/-- The executable trajectory attains every attainable prefix deadline. -/
theorem trace_optimal (x : Panel m) (e r : Nat) :
    c.stop x ≤ c.trace S e r x ↔
      ∃ q, (c.audit S m e).Legal q ∧ c.stop x ≤ q r x := by
  rw [trace_eq_greedy]
  exact (c.decision m).greedy_iff S

theorem trace_finishes (x : Panel m) (e : Nat) : c.stop x ≤ c.trace S e m x := by
  rw [trace_eq_greedy, ← c.decided_iff S (e := e)]
  exact (c.audit S m e).greedy_finishes x

/-- Without ties only the last row of the cutoff table affects the
orders. This holds even if the original buyer allowed for future ties. -/
theorem binary_trace (binary : x.val.count .tie = 0) (e i : Nat) :
    c.trace S e i x = (threshold (c.atCount m)).trace S e i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [trace, trace, ← ih]
    let t := c.trace S e i x
    let ys := x.val.take t
    have len : ys.length ≤ m := by
      simp only [ys, List.length_take, x.property]
      omega
    have ties : ys.count .tie = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans ((List.take_sublist t x.val).count_le .tie)
        (Nat.le_of_eq binary))
    have gap : c.gap ys (m - ys.length) =
        (threshold (c.atCount m)).gap ys (m - ys.length) := by
      simp only [gap_eq, Nat.add_sub_of_le len, ties, Nat.sub_zero, threshold]
      omega
    change c.dispatch S m e i ys = (threshold (c.atCount m)).dispatch S m e i ys
    simp only [dispatch, gap]

theorem trace_mono {i j : Nat} (le : i ≤ j) :
    c.trace S e i x ≤ c.trace S e j x := by
  rw [trace_eq_greedy]
  exact Audit.greedy_mono _ le x

/-- First decisive feedback round. The default schedule has unit prices
and room for the entire panel in each request. -/
def rounds (x : Panel m) (e : Nat) (schedule : Schedule := .unit m) : Nat :=
  first m fun r => c.stop x ≤ c.trace schedule e r x

/-- The executable count realizes the optimum for this symmetric decision. -/
theorem rounds_eq (x : Panel m) (e : Nat) :
    c.rounds x e S = (c.decision m).rounds S x e := by
  rw [rounds, c.trace_eq_greedy]
  rfl

theorem rounds_le_iff {schedule : Schedule} :
    c.rounds x e schedule ≤ r ↔ c.stop x ≤ c.trace schedule e r x := by
  rw [c.rounds_eq, c.trace_eq_greedy, Decision.rounds_le_iff]
  rfl

theorem trace_bill (done : c.stop x ≤ c.trace S e r x) :
    S.price (c.stop x) ≤ S.price (c.trace S e r x) ∧
    S.price (c.trace S e r x) ≤ S.price (c.stop x) + e :=
  ⟨S.mono done, (c.trace_legal S m e).paid r x⟩

/-- The Boolean returned by the audit at a decisive prefix. -/
def report (m : Nat) (xs : List Vote) : Bool :=
  decide (c.atCount (m - xs.count .tie) ≤ xs.count .win)

theorem report_eq (le : t ≤ m) (done : c.stop x ≤ t) :
    c.report m (x.val.take t) = c.approve x.val := by
  let xs := x.val.take t
  let ys := x.val.drop t
  have len : xs.length = t := by simp [xs, x.property, le]
  have rest : ys.length = m - t := by simp [ys, x.property]
  have h : m - xs.count .tie = xs.count .win + xs.count .loss + (m - t) := by
    have := Vote.counts xs
    omega
  have ended := c.gap_zero_iff.mp (c.known_iff.mp (c.stop_le_iff.mp done))
  change c.report m xs = _
  rw [report, h]
  rcases ended with win | lose
  · have yes := (c.wins_iff_suffix.mp win) ys rest
    rw [show x.val.take t ++ ys = x.val from List.take_append_drop _ _] at yes
    rw [yes, decide_eq_true_eq]
    exact c.wins_iff.mp win
  · have no := (c.loses_iff_suffix.mp lose) ys rest
    rw [show x.val.take t ++ ys = x.val from List.take_append_drop _ _] at no
    rw [no, decide_eq_false_iff_not]
    have bound := c.loses_iff.mp lose
    unfold xs
    omega

/-- After at most m orders the returned decision is exactly the terminal one. -/
theorem trace_verdict (x : Panel m) (e : Nat) :
    c.report m (x.val.take (c.trace S e m x)) = c.approve x.val :=
  c.report_eq ((c.trace_legal S m e).bound m x) (c.trace_finishes S x e)

/-- An order is empty exactly when its starting prefix already forces the verdict. -/
theorem trace_stops_iff (x : Panel m) (e r : Nat) :
    c.trace S e (r + 1) x = c.trace S e r x ↔ c.stop x ≤ c.trace S e r x := by
  rw [trace_eq_greedy, ← c.decided_iff S (e := e)]
  constructor
  · intro eq
    apply Classical.byContradiction
    intro pending
    rw [Audit.greedy] at eq
    exact (Nat.ne_of_lt ((c.audit S m e).step_progress r pending)) eq.symm
  · exact (c.audit S m e).greedy_stops

end SameVerdict.Cutoff
