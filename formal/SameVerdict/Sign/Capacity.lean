module

public import SameVerdict.Sign.Power
public import SameVerdict.Counting.Population
public import SameVerdict.Rounds.Paths

/-!
# How much capacity can a statistical deadline require?

Fixing every unread vote to a loss counts forced approvals. Fixing them
to wins counts possible approvals. When the allowance is free to vary,
design for a deadline reduces to ordinary panel design up to the cumulative
capacity. All comparisons use prefixes of the same ordered population.
-/

public section

namespace SameVerdict

variable {N m t k : ℕ}

namespace Cutoff

variable (c : Cutoff)

/-- Padding by losses implements the universal quantifier over completions. -/
theorem shorten_iff (x : Panel m) (t : ℕ) :
    (c.given 0 (m - t)).approve (x.val.take t) ↔ c.approve x.val ∧ c.stop x ≤ t := by
  rw [approve, decide_eq_true_eq]
  simp only [given, Nat.zero_add, Nat.sub_zero]
  rw [← wins_iff, wins_iff_suffix, stop_le_iff]
  constructor
  · intro yes
    have all (y : Panel m) (eq : x.val.take t = y.val.take t) : c.approve y.val := by
      obtain ⟨z, rfl⟩ := Word.fill_of_prefix x eq
      exact yes z.val z.property
    exact ⟨all x rfl, fun y eq => (all x rfl).trans (all y eq).symm⟩
  · rintro ⟨yes, known⟩ ys len
    exact (known _ (x.fill_prefix (t := t) ⟨ys, len⟩)).symm.trans yes

/-- The serial reviewer is still working precisely on the difference of
the two prefix approval events. No sampling assumption is needed. -/
theorem pending_iff (x : Panel m) (t : ℕ) :
    t < c.stop x ↔ (c.given (m - t) 0).approve (x.val.take t) ∧
      ¬(c.given 0 (m - t)).approve (x.val.take t) := by
  rw [← Nat.not_le, stop_le_iff, known_iff, gap_zero_iff, wins_iff, loses_iff]
  rw [approve, decide_eq_true_eq, approve, decide_eq_true_eq]
  simp only [given, Nat.zero_add, Nat.add_zero, Nat.sub_zero]
  omega

/-- Unrestricted approval on the first `m` IDs of an ordered population. -/
def accepted (m : ℕ) : Set (Panel N) := {x | c.approve (x.val.take m)}

/-- Approval forced by the first t observations, even if capacity exceeds m. -/
def forced (m t : ℕ) : Set (Panel N) := (c.given 0 (m - t)).accepted (min m t)

/-- Approval at or before round `r`, without changing the final verdict. -/
def byRound (S : Schedule) (fit : m ≤ N) (e r : ℕ) : Set (Panel N) :=
  {x | c.approve (x.val.take m) ∧ c.rounds (x.sample fit) e S ≤ r}

variable (S : Schedule) {e r : ℕ}

private theorem mem_forced (fit : m ≤ N) (t : ℕ) (x : Panel N) :
    x ∈ c.forced m t ↔
      c.approve (x.val.take m) ∧ c.stop (x.sample fit) ≤ t := by
  simpa only [forced, accepted, Set.mem_ofPred_eq, Word.sample, List.take_take, Nat.min_comm t m]
    using c.shorten_iff (x.sample fit) t

/-- Compare timely approval with the two endpoint bounds, physical capacity
and terminal approval, all on the same ordered population. -/
theorem byRound_bounds (fit : m ≤ N) (e r : ℕ) :
    c.forced m (S.checkpoint m (c.minimum m) e r) ⊆ c.byRound S fit e r ∧
    c.byRound S fit e r ⊆ c.forced m (S.fastest m (c.minimum m) e r) ∧
    c.forced m (S.fastest m (c.minimum m) e r) ⊆ c.forced m (S.room r) (N := N) ∧
    c.forced m (S.room r) ⊆ c.accepted m (N := N) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_,
    fun x h => ((c.mem_forced fit _ x).mp h).1⟩
  · obtain ⟨yes, stop⟩ := (c.mem_forced fit _ x).mp h
    have bounds := (c.decision m).rounds_bounds S (c.isMinimum m) (x.sample fit) e r
    exact ⟨yes, (c.rounds_eq _ _ _).symm ▸ bounds.1 stop⟩
  · exact (c.mem_forced fit _ x).mpr ⟨h.1, c.fastest_bound _ S e r h.2⟩
  · obtain ⟨yes, stop⟩ := (c.mem_forced fit _ x).mp h
    exact (c.mem_forced fit _ x).mpr ⟨yes, stop.trans (S.fastest_le_room _ _ _ _)⟩

/-- Reaching the capacity limit at a fixed checkpoint suffices for
attaining the ceiling on every population, at the given allowance. -/
theorem byRound_eq (fit : m ≤ N) (enough : c.minimum m = 0 ∨
    min m (S.room r) ≤ S.checkpoint m (c.minimum m) e r) :
    c.byRound S fit e r = c.forced m (S.room r) := by
  obtain ⟨lo, hi, room, _⟩ := c.byRound_bounds S fit e r
  refine Set.Subset.antisymm (hi.trans room) fun x h => lo ?_
  obtain ⟨yes, stop⟩ := (c.mem_forced fit _ x).mp h
  refine (c.mem_forced fit _ x).mpr ⟨yes, ?_⟩
  rcases enough with zero | le
  · have done := (c.decision m).zero_of_minimum (zero ▸ c.isMinimum m) (x.sample fit)
    exact done.le.trans (Nat.zero_le _)
  · exact le_trans (le_min (c.stop_le _) stop) le

/-- Design with a free allowance. A smaller approval event preserves
the size constraint, a larger one preserves power. Both can be specified
under any family of laws on the ordered population. The admissible tests
must be closed under padding by losses. -/
theorem capacity_iff (r : ℕ) {valid : ℕ → Cutoff → Prop}
    (closed : ∀ {c m t}, t ≤ m → m ≤ N → valid m c → valid t (c.given 0 (m - t)))
    {size power : Set (Panel N) → Prop} (null : Antitone size) (alt : Monotone power) :
    (∃ (m : ℕ) (fit : m ≤ N) (c : Cutoff) (e : ℕ),
      valid m c ∧ size (c.accepted m) ∧ power (c.byRound S fit e r)) ↔
    ∃ (m : ℕ) (c : Cutoff), m ≤ N ∧ m ≤ S.room r ∧
      valid m c ∧ size (c.accepted m) ∧ power (c.accepted m) := by
  constructor
  · rintro ⟨m, fit, c, e, ok, level, target⟩
    obtain ⟨_, left, room, right⟩ := c.byRound_bounds S fit e r
    refine ⟨min m (S.room r), c.given 0 (m - S.room r), by omega, by omega, ?_,
      null right level, alt (left.trans room) target⟩
    simpa only [show m - min m (S.room r) = m - S.room r by omega] using
      closed (Nat.min_le_left m (S.room r)) fit ok
  · rintro ⟨m, c, fit, room, ok, level, target⟩
    refine ⟨m, fit, c, S.price m - S.price (c.minimum m), ok, level, ?_⟩
    rw [c.byRound_eq S fit, forced, Nat.sub_eq_zero_of_le room, Nat.min_eq_left room]
    · exact target
    · by_cases zero : c.minimum m = 0
      · exact .inl zero
      · exact .inr (S.full (Nat.pos_of_ne_zero zero) m r).ge

end Cutoff

/-- Padding preserves row-wise conditional validity. The shortened cutoff
need not be the least valid cutoff on the shorter row. -/
theorem Level.shorten_valid (α : Level) {c : Cutoff} (le : t ≤ m) (fit : m ≤ N)
    (valid : ∀ h ≤ m, α.Valid (N - m) h (c.atCount h) k) :
    ∀ h ≤ t, α.Valid (N - t) h ((c.given 0 (m - t)).atCount h) k := by
  intro h hh
  have mono := α.no_tie_mono (N := h + (N - t)) (Nat.le_add_right h (m - t)) (by omega) k
  rw [Nat.add_sub_cancel_left, show h + (N - t) - (h + (m - t)) = N - m by omega] at mono
  simpa only [Cutoff.given, Nat.zero_add, Nat.sub_zero] using
    α.critical_le_iff.mp (mono.trans (α.critical_le_iff.mpr (valid _ (by omega))))

end SameVerdict
