module

public import SameVerdict.Dispatch
public import SameVerdict.Frontier

/-!
# Which paths of earliest decisions can occur?

Until the serial stop, the two quotas sum to one more than the unread length.
The smaller quota can stay put or drop by one, subject only to that sum.
Every admissible path has a tie-free witness. The fastest path even
preserves the serial stop and the verdict simultaneously.
-/

@[expose] public section

namespace SameVerdict

open Vote

variable {m d e r t s : Nat}

namespace Cutoff

/-- A candidate path of earliest stops through the first decision at `s`.
Its values after `s` are immaterial. -/
structure StopPath (m d s : Nat) (b : Nat → Nat) : Prop where
  fit : s ≤ m
  start : b 0 = d
  finish : b s = s
  pending : ∀ t < s, t < b t
  step : ∀ t < s, b t ≤ b (t + 1) ∧ b (t + 1) ≤ b t + 1
  ceiling : ∀ t ≤ s, 2 * b t ≤ m + 1 + t

variable (c : Cutoff) {b : Nat → Nat}

/-- Every word satisfies the staircase and quota bounds, even with ties. -/
theorem path_of_panel (x : Panel m) :
    StopPath m (c.minimum m) (c.stop x) ((c.decision m).earliest x) := by
  have finish : (c.decision m).earliest x (c.stop x) = c.stop x :=
    (c.decision m).earliest_of_done (Nat.le_refl _)
  refine ⟨c.stop_le x, ?_, finish, fun _ lt => (c.decision m).open_earliest lt,
    fun t _ => ?_, fun t le => ?_⟩
  · obtain ⟨y, eq⟩ := (c.isMinimum m).2
    obtain ⟨lower, z, hit⟩ := (c.decision m).minimum x
    exact Nat.le_antisymm (Nat.le_trans (lower y) (Nat.le_of_eq eq))
      (Nat.le_trans (c.minimum_le z) (Nat.le_of_eq hit))
  · simpa using (c.decision m).staircase x (Nat.le_succ t)
  · have fit := c.stop_le x
    by_cases hit : t = c.stop x
    · rw [hit, finish]
      omega
    rw [c.earliest_eq (by omega), gap_eq]
    have counts := Vote.counts (x.val.take t)
    simp only [List.length_take, x.property, Nat.min_eq_left (by omega : t ≤ m),
      Nat.add_sub_of_le (by omega : t ≤ m)] at counts ⊢
    omega

private theorem StopPath.bounds (p : StopPath m d s b) (le : t ≤ s) :
    d ≤ b t ∧ b t ≤ t + d ∧ t ≤ b t := by
  induction t with
  | zero => simp [p.start]
  | succ t ih =>
    have prev := ih (by omega)
    have step := p.step _ le
    by_cases done : t + 1 = s
    · have finish := p.finish
      rw [← done] at finish
      omega
    · have := p.pending (t + 1) (by omega)
      omega

/-- A staircase of win counts is a binary word. Pad the suffix with losses. -/
private theorem binary_word (fit : s ≤ m) (w : Nat → Nat) (zero : w 0 = 0)
    (step : ∀ t < s, w t ≤ w (t + 1) ∧ w (t + 1) ≤ w t + 1) :
    ∃ x : Panel m, x.val.count tie = 0 ∧ x.val.count win = w s ∧
      ∀ t ≤ s, (x.val.take t).count win = w t := by
  let vote (i : Nat) := if w i = w (i + 1) then loss else win
  let prefixOf (i : Nat) := (List.range i).map vote
  have count (t : Nat) (le : t ≤ s) : (prefixOf t).count win = w t := by
    induction t with
    | zero => exact zero.symm
    | succ t ih =>
      have := step t le
      rw [show prefixOf (t + 1) = prefixOf t ++ [vote t] by simp [prefixOf, List.range_succ],
        List.count_append, ih (by omega)]
      unfold vote
      split <;> simp <;> omega
  refine ⟨⟨prefixOf s ++ List.replicate (m - s) loss, by simp [prefixOf, fit]⟩, ?_,
    by simp [count s (Nat.le_refl _), List.count_replicate], fun t le => ?_⟩
  · simp [List.count_replicate, List.count_eq_zero, prefixOf, vote]
    intro i _
    split <;> decide
  · rw [List.take_append_of_le_length (by simpa [prefixOf] using le)]
    unfold prefixOf
    rw [← List.map_take, List.take_range, Nat.min_eq_left le]
    exact count t le

/-- To finish on a prescribed side, spend as much of that quota as
the path permits. This works if it starts on the smaller side or
the path rises at full speed until the quotas meet. -/
private theorem realize (p : StopPath m (c.minimum m) s b) (yes : Bool)
    (rise : ∀ t ≤ s, (if yes then c.atCount m else m + 1 - c.atCount m) ≤ b t ∨
      b t = t + c.minimum m ∧ t < s) :
    ∃ x : Panel m, c.approve x.val = yes ∧ x.val.count tie = 0 ∧ c.stop x = s ∧
      ∀ t ≤ s, (c.decision m).earliest x t = b t := by
  -- A gap of b(t) - t limits how many times each side can occur by t.
  let w (t : Nat) := if yes then t - (b t - c.atCount m) else b t - (m + 1 - c.atCount m)
  have start : w 0 = 0 := by simp [w, p.start, minimum_eq]; omega
  have step (t : Nat) (lt : t < s) : w t ≤ w (t + 1) ∧ w (t + 1) ≤ w t + 1 := by
    have next := p.step t lt
    unfold w
    split <;> omega
  obtain ⟨x, binary, final, counts⟩ := binary_word p.fit w start step
  have fit := p.fit
  have eq (t : Nat) (le : t ≤ s) : t + c.gap (x.val.take t) (m - t) = b t := by
    have no := Nat.le_trans ((List.take_sublist t x.val).count_le tie) (Nat.le_of_eq binary)
    have length : (x.val.take t).length = t := by simp [x.property, show t ≤ m by omega]
    have sum := Vote.counts (x.val.take t)
    have limit := rise t le
    have bounds := p.bounds le
    have ceiling := p.ceiling t le
    rw [gap_eq]
    simp only [length, counts t le, Nat.eq_zero_of_le_zero no, Nat.add_zero,
      Nat.add_sub_of_le (by omega : t ≤ m), Nat.sub_zero, minimum_eq, w] at sum limit bounds ⊢
    cases yes <;> simp only [reduceCtorEq, ↓reduceIte] at * <;> omega
  have hit : c.stop x = s := by
    apply Nat.le_antisymm
    · rw [stop_le_iff, known_iff]
      have := (eq s (Nat.le_refl s)).trans p.finish
      omega
    · apply Nat.le_of_not_gt
      intro h
      have done := c.known_iff.mp (c.stop_le_iff.mp (Nat.le_refl (c.stop x)))
      have gap := eq _ (Nat.le_of_lt h)
      have pending := p.pending _ h
      omega
  refine ⟨x, ?_, binary, hit, fun t le => ?_⟩
  · have sum := Vote.counts x.val
    rw [approve, show x.val.count win + x.val.count loss = m by rw [x.property] at sum; omega,
      final]
    have limit := rise s (Nat.le_refl s)
    cases yes <;> simp [w, p.finish, minimum_eq] at limit ⊢ <;> omega
  · by_cases done : t = s
    · rw [done, (c.decision m).earliest_of_done (Nat.le_of_eq hit), p.finish]
      exact hit
    rw [c.earliest_eq (by omega), eq t le]

/-- Every admissible path occurs for this cutoff. No ties are needed. -/
theorem panel_of_path (p : StopPath m (c.minimum m) s b) :
    ∃ x : Panel m, x.val.count tie = 0 ∧ c.stop x = s ∧
      ∀ t ≤ s, (c.decision m).earliest x t = b t := by
  let yes := decide (c.atCount m ≤ m + 1 - c.atCount m)
  obtain ⟨x, _, h⟩ := c.realize p yes (by
    intro t le
    have := (p.bounds le).1
    simp only [yes, decide_eq_true_eq, minimum_eq] at *
    split <;> omega)
  exact ⟨x, h⟩

end Cutoff

/-- The latest possible value of the earliest stop at an open prefix of length `t`. -/
def Schedule.fastBase (m d t : Nat) : Nat := min (t + d) ((m + 1 + t) / 2)

/-- Endpoints obtained by keeping the smaller quota as large as possible.
The first crossing of a serial stop gives its fastest possible deadline. -/
def Schedule.fastest (S : Schedule) (m d e : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let t := S.fastest m d e i
    S.endpoint m e i t (Schedule.fastBase m d t)

theorem Schedule.fastest_le_room (S : Schedule) (m d e r : Nat) :
    S.fastest m d e r ≤ S.room r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [fastest, room]
    exact Nat.le_trans (S.le_endpoint_iff.mp (Nat.le_refl _)).2.1 (Nat.add_le_add_right ih _)

private theorem Schedule.clip (S : Schedule) (n b : Nat) :
    min s (S.endpoint m e n t b) ≤ S.endpoint m e n t (min s b) := by
  by_cases early : b ≤ s
  · rw [Nat.min_eq_right early]
    exact Nat.min_le_right _ _
  rw [Nat.min_eq_left (by omega : s ≤ b)]
  obtain ⟨fit, width, _⟩ := S.le_endpoint_iff.mp (Nat.le_refl (S.endpoint m e n t b))
  exact S.le_endpoint_iff.mpr ⟨by omega, by omega,
    Nat.le_trans (S.mono (Nat.min_le_left _ _)) (Nat.le_add_right _ _)⟩

namespace Cutoff

variable (c : Cutoff)

private theorem earliest_bound {x : Panel m} (pending : t < c.stop x) :
    (c.decision m).earliest x t ≤ Schedule.fastBase m (c.minimum m) t := by
  have path := c.path_of_panel x
  have step := path.bounds (Nat.le_of_lt pending)
  have ceiling := path.ceiling _ (Nat.le_of_lt pending)
  unfold Schedule.fastBase
  omega

/-- Greedy cannot pass the upper sequence of endpoints on any panel. -/
theorem greedy_le_fastest (x : Panel m) (S : Schedule) (e r : Nat) :
    (c.audit S m e).greedy r x ≤ S.fastest m (c.minimum m) e r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [Schedule.fastest]
    dsimp only
    by_cases pending : (c.audit S m e).greedy r x < c.stop x
    · rw [Audit.greedy, (c.decision m).step_eq S pending]
      have := c.earliest_bound pending
      exact S.endpoint_mono ih (by unfold Schedule.fastBase at *; omega) (Nat.le_refl _)
    · rw [(c.audit S m e).greedy_stops ((c.decided_iff S (e := e)).mpr (Nat.le_of_not_gt pending))]
      have fit := (c.audit S m e).greedy_legal.bound r x
      change (c.audit S m e).greedy r x ≤ m at fit
      exact S.le_endpoint_iff.mpr ⟨fit, by omega,
        Nat.le_trans (S.mono (by unfold Schedule.fastBase; omega)) (Nat.le_add_right _ _)⟩

/-- A necessary condition for finishing by round r. -/
theorem fastest_bound (x : Panel m) (S : Schedule) (e r : Nat)
    (done : c.rounds x e S ≤ r) :
    c.stop x ≤ S.fastest m (c.minimum m) e r := by
  rw [rounds_eq, Decision.rounds_le_iff] at done
  exact Nat.le_trans done (c.greedy_le_fastest x S e r)

private theorem fast_path (x : Panel m) :
    StopPath m (c.minimum m) (c.stop x)
      (fun t => min (c.stop x) (Schedule.fastBase m (c.minimum m) t)) := by
  have fit := c.stop_le x
  have start := c.minimum_le x
  have zero := c.minimum_zero_iff x
  have short : 2 * c.minimum m ≤ m + 1 := by rw [minimum_eq]; omega
  refine ⟨fit, ?_, ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    unfold Schedule.fastBase <;> omega

/-- Each observation pays down at most one unit of the deciding quota. -/
theorem quota_le_stop (x : Panel m) :
    (if c.approve x.val then c.atCount m else m + 1 - c.atCount m) ≤ c.stop x := by
  have fit := c.stop_le x
  have counts := Vote.counts (x.val.take (c.stop x))
  have done := Nat.le_refl (c.stop x)
  have gap := c.known_iff.mp (c.stop_le_iff.mp done)
  rw [gap_eq] at gap
  simp only [List.length_take, x.property, Nat.min_eq_left fit,
    Nat.add_sub_of_le fit] at counts gap
  have := c.bounds (Nat.sub_le m ((x.val.take (c.stop x)).count tie))
  rw [← c.report_eq fit done, report]
  simp only [decide_eq_true_eq]
  split <;> omega

/-- One word preserves both the serial stop and verdict and realizes the
fastest round count for every price list, calendar and allowance at once. -/
theorem fast_at_stop (z : Panel m) :
    ∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      ∀ (S : Schedule) (e r : Nat),
        c.rounds x e S ≤ r ↔ c.stop z ≤ S.fastest m (c.minimum m) e r := by
  obtain ⟨x, yes, _, hit, best⟩ := c.realize (c.fast_path z) (c.approve z.val) (by
    intro t le
    have quota := c.quota_le_stop z
    have fit := c.stop_le z
    by_cases side : c.approve z.val = true <;>
      simp only [Schedule.fastBase, minimum_eq, side, reduceCtorEq, ↓reduceIte] at quota ⊢ <;>
      omega)
  refine ⟨x, yes, hit, fun S e r => ⟨fun done => hit ▸ c.fastest_bound x S e r done, ?_⟩⟩
  intro reach
  rw [rounds_eq, Decision.rounds_le_iff]
  change c.stop x ≤ (c.audit S m e).greedy r x
  suffices min (c.stop z) (S.fastest m (c.minimum m) e r) ≤ (c.audit S m e).greedy r x by omega
  clear reach
  induction r with
  | zero => simp [Schedule.fastest]
  | succ r ih =>
    by_cases pending : (c.audit S m e).greedy r x < c.stop x
    · have advance : S.fastest m (c.minimum m) e r ≤ (c.audit S m e).greedy r x := by omega
      rw [Audit.greedy, (c.decision m).step_eq S pending, best _ (by omega), Schedule.fastest]
      dsimp only
      exact Nat.le_trans (S.clip _ _)
        (S.endpoint_mono advance (by unfold Schedule.fastBase; omega) (Nat.le_refl _))
    · have := (c.audit S m e).greedy_advance r x
      omega

end Cutoff
end SameVerdict
