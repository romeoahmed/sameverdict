module

public import SameVerdict.Dispatch
public import SameVerdict.Frontier

/-!
# Which paths of earliest decisions can occur?

Until the serial stop, the two quotas sum to one more than the unread length.
The smaller quota can stay put or drop by one, subject only to that sum.
For a fixed cutoff, every admissible path has a tie-free witness.
Conversely, varying the cutoff realizes every path on ties alone.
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

theorem StopPath.compare (p : StopPath m d s b) {i j : Nat} (ij : i ≤ j) (le : j ≤ s) :
    b i ≤ b j ∧ b j ≤ b i + (j - i) := by
  induction ij with
  | refl => omega
  | @step j ij ih =>
    have before : i ≤ j := ij
    specialize ih (by omega)
    have := p.step _ le
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem StopPath.bounds (p : StopPath m d s b) (le : t ≤ s) :
    d ≤ b t ∧ b t ≤ t + d ∧ t ≤ b t := by
  have start := p.compare (Nat.zero_le _) le
  have stop := p.compare le (Nat.le_refl _)
  rw [p.start] at start
  rw [p.finish] at stop
  omega

/-- The smallest staircase with b(u − w) ≥ u. This single constraint
produces both calendar witnesses and the slow paths for a serial log. -/
def anchor (d s u w t : Nat) : Nat :=
  min s (max d (max (t + 1) (min u (t + w))))

theorem anchor_path {u w : Nat} (fit : s ≤ m) (live : d = 0 → s = 0)
    (sw : w ≤ d) (lower : d ≤ u) (upper : u ≤ s) (init : 2 * d ≤ m + 1)
    (bound : u + w ≤ m + 1) : StopPath m d s (anchor d s u w) := by
  refine ⟨fit, ?_, ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩ <;>
    unfold anchor <;> omega

theorem StopPath.anchor_le (p : StopPath m d s b) {u w : Nat} (le : u ≤ s)
    (hit : u ≤ b (u - w)) (t : Nat) (ht : t ≤ s) : anchor d s u w t ≤ b t := by
  have start := p.bounds ht
  have finish := p.finish
  by_cases done : t = s
  · rw [done, finish]
    exact Nat.min_le_left ..
  have openAt := p.pending t (by omega)
  unfold anchor
  rcases Nat.le_total t (u - w) with before | after
  · have := p.compare before (by omega)
    omega
  · have := p.compare after ht
    omega

private theorem StopPath.of_gap (p : StopPath m d s b) (x : Panel m)
    (eq : ∀ t ≤ s, t + c.gap (x.val.take t) (m - t) = b t) :
    c.stop x = s ∧ ∀ t ≤ s, (c.decision m).earliest x t = b t := by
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
  refine ⟨hit, fun t le => ?_⟩
  by_cases done : t = s
  · rw [done, (c.decision m).earliest_of_done (Nat.le_of_eq hit), p.finish]
    exact hit
  rw [c.earliest_eq (by omega), eq t le]

/-- Shuffling alone cannot exclude any admissible path. On a panel of ties,
set the retention gap after `t` observations to `b t - t`. The ceiling makes
this the smaller gap. Once the path ends, reject every remaining row. -/
theorem StopPath.on_ties (p : StopPath m d s b) :
    let x : Panel m := ⟨List.replicate m tie, List.length_replicate⟩
    ∃ c : Cutoff, c.minimum m = d ∧ c.approve x.val = false ∧ c.stop x = s ∧
      ∀ t ≤ s, (c.decision m).earliest x t = b t := by
  intro x
  let rule : Cutoff := {
    atCount := fun h => min (h + 1) (m + 1 - b (min s (m - h)))
    slope := fun h => by
      have := p.compare (i := min s (m - (h + 1))) (j := min s (m - h)) (by omega) (by omega)
      omega
  }
  refine ⟨rule, ?_, ?_, p.of_gap rule x ?_⟩
  · have init := p.ceiling 0 (Nat.zero_le _)
    simp only [minimum_eq, rule, Nat.sub_self, Nat.min_zero, p.start] at init ⊢
    omega
  · have := p.fit
    simp [approve, x, rule, List.count_replicate, Nat.min_eq_left p.fit, p.finish]
    omega
  intro t le
  have fit := p.fit
  have := p.bounds le
  have := p.ceiling t le
  simp [x, gap, distance, rule, List.take_replicate, List.count_replicate,
    Nat.sub_sub_self (show t ≤ m by omega), Nat.min_eq_right le]
  omega

/-- For every feasible positive minimum there is a cutoff whose all-tie
panel attains the hard deadline on every schedule (`Decision.tight_iff`). -/
theorem tight_on_ties (pos : 0 < d) (bound : 2 * d ≤ m + 1) :
    let x : Panel m := ⟨List.replicate m tie, List.length_replicate⟩
    ∃ c : Cutoff, c.minimum m = d ∧ (c.decision m).Tight x d := by
  have path : StopPath m d m (anchor d m d 0) :=
    anchor_path (Nat.le_refl _) (by omega) (Nat.zero_le _) (Nat.le_refl _) (by omega)
      bound (by omega)
  obtain ⟨c, least, _, stop, follows⟩ := path.on_ties
  refine ⟨c, least, stop, fun t lt => ?_⟩
  rw [follows t (Nat.le_of_lt lt)]
  unfold anchor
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

/-- Initial quota on the side of the recorded verdict. -/
def deciding (m : Nat) (v : Bool) : Nat :=
  if v then c.atCount m else m + 1 - c.atCount m

/-- A path can finish on a side starting with the larger quota exactly
when the quotas meet. At a meeting the smaller side can change identity. -/
def CanEnd (m s : Nat) (v : Bool) (b : Nat → Nat) : Prop :=
  2 * c.deciding m v ≤ m + 1 ∨ ∃ t ≤ s, 2 * b t = m + 1 + t

/-- Read the smaller quota off the path. Choose the deciding side as
the smaller one after the meeting, and the other side before it. -/
theorem realize (p : StopPath m (c.minimum m) s b) (v : Bool)
    (side : c.CanEnd m s v b) :
    ∃ x : Panel m, c.approve x.val = v ∧ x.val.count tie = 0 ∧ c.stop x = s ∧
      ∀ t ≤ s, (c.decision m).earliest x t = b t := by
  obtain ⟨u, le, turn⟩ : ∃ u ≤ s, (u = 0 ∧ 2 * c.deciding m v ≤ m + 1) ∨
      2 * c.deciding m v > m + 1 ∧ 2 * b u = m + 1 + u := by
    by_cases small : 2 * c.deciding m v ≤ m + 1
    · exact ⟨0, Nat.zero_le _, .inl ⟨rfl, small⟩⟩
    · obtain ⟨u, le, eq⟩ := side.resolve_left small
      exact ⟨u, le, .inr ⟨Nat.lt_of_not_ge small, eq⟩⟩
  let w (t : Nat) :=
    if (if t < u then !v else v) then t - (b t - c.atCount m) else b t - (m + 1 - c.atCount m)
  have init := p.start
  rw [minimum_eq] at init
  have zero : w 0 = 0 := by
    cases v <;> simp [w, deciding] at turn ⊢ <;> omega
  have step (t : Nat) (lt : t < s) : w t ≤ w (t + 1) ∧ w (t + 1) ≤ w t + 1 := by
    have next := p.step t lt
    have bounds := p.bounds (Nat.le_of_lt lt)
    rw [minimum_eq] at bounds
    have touch : t + 1 = u → 2 * b (t + 1) = m + 1 + (t + 1) := by
      rintro rfl
      omega
    cases v <;> simp [w] <;> split <;> split <;> omega
  obtain ⟨x, binary, final, counts⟩ := binary_word p.fit w zero step
  have fit := p.fit
  have enough (t : Nat) (ht : t ≤ s) (after : u ≤ t) : c.deciding m v ≤ b t := by
    have limits := p.bounds le
    rw [minimum_eq] at limits
    have := p.compare after ht
    cases v <;> simp [deciding] at turn ⊢ <;> omega
  have eq (t : Nat) (le : t ≤ s) : t + c.gap (x.val.take t) (m - t) = b t := by
    have no := Nat.le_trans ((List.take_sublist t x.val).count_le tie) (Nat.le_of_eq binary)
    have length : (x.val.take t).length = t := by simp [x.property, show t ≤ m by omega]
    have sum := Vote.counts (x.val.take t)
    have bounds := p.bounds le
    have ceiling := p.ceiling t le
    have after := enough t le
    rw [gap_eq]
    simp only [length, counts t le, Nat.eq_zero_of_le_zero no, Nat.add_zero,
      Nat.add_sub_of_le (by omega : t ≤ m), Nat.sub_zero, minimum_eq, w] at sum bounds ⊢
    by_cases before : t < u <;> cases v <;>
      simp only [deciding, before, reduceCtorEq, ↓reduceIte, Bool.not_true, Bool.not_false]
        at turn after sum ⊢ <;> omega
  refine ⟨x, ?_, binary, p.of_gap c x eq⟩
  have sum := Vote.counts x.val
  rw [approve, show x.val.count win + x.val.count loss = m by rw [x.property] at sum; omega,
    final]
  have := enough s (Nat.le_refl s) le
  cases v <;> simp [w, deciding, p.finish, Nat.not_lt.mpr le, le] at this ⊢ <;> omega

/-- Every admissible path occurs for this cutoff. No ties are needed. -/
theorem panel_of_path (p : StopPath m (c.minimum m) s b) :
    ∃ x : Panel m, x.val.count tie = 0 ∧ c.stop x = s ∧
      ∀ t ≤ s, (c.decision m).earliest x t = b t := by
  let yes := decide (c.atCount m ≤ m + 1 - c.atCount m)
  obtain ⟨x, _, h⟩ := c.realize p yes (.inl (by
    simp only [yes, deciding, decide_eq_true_eq]
    split <;> omega))
  exact ⟨x, h⟩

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

/-- Full projected endpoint for approval at prefix t, with ties credited by the rule.
The projected retention endpoint is its reflection in (m + 1 + t) / 2. -/
private def line (x : Panel m) (t : Nat) : Nat :=
  let xs := x.val.take t
  t + c.atCount (m - xs.count tie) - xs.count win

private theorem line_step (x : Panel m) (lt : t < m) :
    c.line x t ≤ c.line x (t + 1) ∧ c.line x (t + 1) ≤ c.line x t + 1 := by
  have size : (x.val.take t).count tie ≤ (x.val.take t).length := List.count_le_length
  rw [List.length_take, x.property] at size
  have slope := c.slope (m - (x.val.take t).count tie - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m - (x.val.take t).count tie)] at slope
  have fit : t < x.val.length := by rw [x.property]; exact lt
  unfold line
  rw [List.take_succ_eq_append_getElem fit]
  cases h : x.val[t] <;> simp [Nat.sub_add_eq] <;> omega

private theorem line_open (x : Panel m) (openAt : t < c.stop x) :
    t < c.line x t ∧ c.line x t < m + 1 ∧
      (c.decision m).earliest x t = min (c.line x t) (m + 1 + t - c.line x t) := by
  have fit := c.stop_le x
  have gap := (c.decision m).open_earliest openAt
  have eq := c.earliest_eq openAt
  rw [eq] at gap
  have sum := Vote.counts (x.val.take t)
  simp only [gap_eq, List.length_take, x.property, Nat.min_eq_left (by omega : t ≤ m),
    Nat.add_sub_of_le (by omega : t ≤ m)] at sum gap eq
  unfold line
  dsimp only
  omega

private theorem line_stop (x : Panel m) (pos : 0 < c.stop x) :
    c.line x (c.stop x) = if c.approve x.val then c.stop x else m + 1 := by
  have fit := c.stop_le x
  have prev := (c.line_open x (show c.stop x - 1 < c.stop x by omega))
  have step := c.line_step x (show c.stop x - 1 < m by omega)
  rw [Nat.sub_add_cancel pos] at step
  have done := c.known_iff.mp (c.stop_le_iff.mp (Nat.le_refl (c.stop x)))
  rw [← c.report_eq fit (Nat.le_refl _), report]
  have sum := Vote.counts (x.val.take (c.stop x))
  simp only [gap_eq, List.length_take, x.property, Nat.min_eq_left fit, Nat.add_sub_of_le fit]
    at sum done
  simp only [line, decide_eq_true_eq] at prev step ⊢
  split <;> omega

/-- At the first decision the deciding quota is hit exactly, without overshoot. -/
theorem wins_at_stop (x : Panel m) (pos : 0 < c.stop x) :
    let xs := x.val.take (c.stop x)
    xs.count win + (if c.approve x.val then 0 else m + 1 - c.stop x) =
      c.atCount (m - xs.count tie) := by
  have fit := c.stop_le x
  have eq := c.line_stop x pos
  unfold line at eq
  dsimp only at eq ⊢
  cases hv : c.approve x.val <;> simp [hv] at eq ⊢ <;> omega

/-- A change of the smaller side must pass through equal remaining quotas. -/
theorem canEnd_of_panel (x : Panel m) :
    c.CanEnd m (c.stop x) (c.approve x.val) ((c.decision m).earliest x) := by
  apply Classical.byContradiction
  intro no
  have large := Nat.lt_of_not_ge fun small => no (.inl small)
  have start : c.line x 0 = c.atCount m := by simp [line]
  have side (t : Nat) (ht : t ≤ c.stop x) :
      if c.approve x.val then m + 1 + t < 2 * c.line x t else 2 * c.line x t < m + 1 + t := by
    induction t with
    | zero =>
      rw [start]
      cases hv : c.approve x.val <;> simp [deciding, hv] at large ⊢ <;> omega
    | succ t ih =>
      have prev := ih (by omega)
      have fit := c.stop_le x
      have step := c.line_step x (show t < m by omega)
      have ne : 2 * c.line x (t + 1) ≠ m + 1 + (t + 1) := by
        intro eq
        by_cases last : t + 1 = c.stop x
        · have stop := c.line_stop x (by omega)
          rw [last, stop] at eq
          split at eq <;> omega
        apply no
        refine .inr ⟨t + 1, ht, ?_⟩
        rw [(c.line_open x (by omega)).2.2]
        omega
      cases hv : c.approve x.val <;> simp [hv] at prev ⊢ <;> omega
  have finish := side _ (Nat.le_refl _)
  have quota := c.quota_le_stop x
  have pos : 0 < c.stop x := by
    unfold deciding at large
    omega
  rw [c.line_stop x pos] at finish
  have := c.stop_le x
  split at finish <;> omega

end Cutoff

/-- The latest possible value of the earliest stop at an open prefix of length `t`. -/
def Schedule.fastBase (m d t : Nat) : Nat := min (t + d) ((m + 1 + t) / 2)

namespace Cutoff

variable (c : Cutoff)

theorem fast_path (x : Panel m) :
    StopPath m (c.minimum m) (c.stop x)
      (fun t => min (c.stop x) (Schedule.fastBase m (c.minimum m) t)) := by
  have fit := c.stop_le x
  have start := c.minimum_le x
  have zero := c.minimum_zero_iff x
  have short : 2 * c.minimum m ≤ m + 1 := by rw [minimum_eq]; omega
  refine ⟨fit, ?_, ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    unfold Schedule.fastBase <;> omega

/-- Raising a path cannot lose a feasible verdict. An existing meeting
is pinned to the ceiling. -/
theorem CanEnd.mono {c : Cutoff} {v : Bool} {b g : Nat → Nat} (side : c.CanEnd m s v b)
    (p : StopPath m d s g) (le : ∀ t ≤ s, b t ≤ g t) : c.CanEnd m s v g := by
  rcases side with small | ⟨t, fit, meet⟩
  · exact .inl small
  · have := le t fit
    have := p.ceiling t fit
    exact .inr ⟨t, fit, by omega⟩

end Cutoff
end SameVerdict
