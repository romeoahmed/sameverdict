module

public import SameVerdict.Rounds.Checkpoints
public import SameVerdict.Rounds.Interpolation

/-!
# The sharp range of round counts given a serial stop and verdict

When the deciding side starts with the larger quota, the two quotas must
meet. Fixing the height at that meeting gives a least path. One run per
height bounds every possible stop, under any prices and capacities.
Binary realizations of both extremes share their stopped histogram,
so the general permutation theorem fills all intermediate rounds.
-/

@[expose] public section

namespace SameVerdict.Cutoff

open Vote

variable (c : Cutoff) {m s u : Nat} {v : Bool} {b : Nat → Nat}

/-- Possible heights at which the deciding side takes over. If it already
starts with the smaller quota, only the initial height is needed. -/
def Pivot (m s : Nat) (v : Bool) (u : Nat) : Prop :=
  c.deciding m v ≤ u ∧ u ≤ s ∧ (2 * c.deciding m v ≤ m + 1 → u = c.deciding m v)

/-- The least path for a given pivot. At a meeting, both quotas equal m + 1 − u. -/
def lower (m s u : Nat) : Nat → Nat :=
  anchor (c.minimum m) s u (min (c.minimum m) (m + 1 - u))

theorem minimum_deciding (m : Nat) (v : Bool) :
    c.minimum m = min (c.deciding m v) (m + 1 - c.deciding m v) := by
  rw [minimum_eq]
  cases v <;> simp [deciding]
  omega

theorem lower_path (z : Panel m) (ok : c.Pivot m (c.stop z) (c.approve z.val) u) :
    StopPath m (c.minimum m) (c.stop z) (c.lower m (c.stop z) u) := by
  have := c.minimum_deciding m (c.approve z.val)
  obtain ⟨le, fit, _⟩ := ok
  exact anchor_path (c.stop_le z) (c.minimum_zero_iff z).mp (Nat.min_le_left ..)
    (by omega) fit (by omega) (by have := c.stop_le z; omega)

theorem lower_side (size : s ≤ m) (ok : c.Pivot m s v u) : c.CanEnd m s v (c.lower m s u) := by
  by_cases small : 2 * c.deciding m v ≤ m + 1
  · exact .inl small
  have := c.minimum_deciding m v
  obtain ⟨le, fit, _⟩ := ok
  refine .inr ⟨u - (m + 1 - u), by omega, ?_⟩
  unfold lower anchor
  omega

/-- Every compatible path dominates a least path with the same verdict. -/
theorem exists_lower (z : Panel m) :
    ∃ u, c.Pivot m (c.stop z) (c.approve z.val) u ∧
      ∀ t ≤ c.stop z, c.lower m (c.stop z) u t ≤ (c.decision m).earliest z t := by
  have p := c.path_of_panel z
  have size := c.stop_le z
  have d := c.minimum_deciding m (c.approve z.val)
  have quota : c.deciding m (c.approve z.val) ≤ c.stop z := c.quota_le_stop z
  by_cases small : 2 * c.deciding m (c.approve z.val) ≤ m + 1
  · refine ⟨_, ⟨Nat.le_refl _, quota, fun _ => rfl⟩, p.anchor_le quota ?_⟩
    rw [show c.deciding m (c.approve z.val) -
      min (c.minimum m) (m + 1 - c.deciding m (c.approve z.val)) = 0 by omega, p.start]
    omega
  · obtain ⟨t, le, meet⟩ := (c.canEnd_of_panel z).resolve_left small
    have bound := p.bounds le
    have last := p.compare le (Nat.le_refl _)
    rw [p.finish] at last
    refine ⟨(c.decision m).earliest z t, ⟨by omega, last.1, by omega⟩,
      p.anchor_le last.1 ?_⟩
    rw [show (c.decision m).earliest z t - min (c.minimum m)
      (m + 1 - (c.decision m).earliest z t) = t by omega]
    exact Nat.le_refl _

/-- To test whether a delay can occur on several schedules at once, it
suffices to test the same pivot on all of them. The event can be any
predicate preserved by increasing the round counts. -/
theorem delay_iff (z : Panel m) (P : (Schedule → Nat → Nat) → Prop)
    (up : ∀ {f g}, (∀ S e, f S e ≤ g S e) → P f → P g) :
    (∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      P (fun S e => c.rounds x e S)) ↔
    ∃ u, c.Pivot m (c.stop z) (c.approve z.val) u ∧
      P (fun S e => S.time (c.stop z) e (c.lower m (c.stop z) u)) := by
  constructor
  · rintro ⟨x, verdict, stop, late⟩
    rw [← verdict, ← stop]
    obtain ⟨u, ok, le⟩ := c.exists_lower x
    have p := c.path_of_panel x
    refine ⟨u, ok, up (fun S e => ?_) late⟩
    rw [← c.time_eq x S e p rfl (fun _ _ => rfl)]
    exact S.time_anti (c.lower_path x ok) p le e
  · rintro ⟨u, ok, late⟩
    have p := c.lower_path z ok
    obtain ⟨x, verdict, _, stop, path⟩ := c.realize p _ (c.lower_side p.fit ok)
    exact ⟨x, verdict, stop, up (fun S e => Nat.le_of_eq (c.time_eq x S e p stop path)) late⟩

/-- A lower bound on the round count is achievable exactly when one of
the pivot paths witnesses it. This needs no price or capacity order. -/
theorem slow_at_stop_iff (z : Panel m) (S : Schedule) (e r : Nat) :
    (∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      r ≤ c.rounds x e S) ↔
    ∃ u, c.Pivot m (c.stop z) (c.approve z.val) u ∧
      r ≤ S.time (c.stop z) e (c.lower m (c.stop z) u) :=
  c.delay_iff z (fun f => r ≤ f S e) fun le late => Nat.le_trans late (le _ _)

/-- One word is slowest on every schedule exactly when the deciding
quota is no larger, the stop equals that quota, or the last vote is
needed. Otherwise two distinct pivots meet the ceiling at different
positions. -/
theorem universal_slowest_iff (z : Panel m) :
    (∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      ∀ y : Panel m, c.approve y.val = c.approve z.val → c.stop y = c.stop z →
        ∀ S e, c.rounds y e S ≤ c.rounds x e S) ↔
    2 * c.deciding m (c.approve z.val) ≤ m + 1 ∨
      c.stop z = c.deciding m (c.approve z.val) ∨ c.stop z = m := by
  let q := c.deciding m (c.approve z.val)
  let s := c.stop z
  have quota : q ≤ s := c.quota_le_stop z
  have size : s ≤ m := c.stop_le z
  have d : c.minimum m = min q (m + 1 - q) := c.minimum_deciding m _
  constructor
  · rintro ⟨x, verdict, stop, all⟩
    by_cases small : 2 * q ≤ m + 1
    · exact .inl small
    have side := c.canEnd_of_panel x
    rw [verdict, stop] at side
    obtain ⟨t, fit, meet⟩ := side.resolve_left small
    have touch (a : Nat) (lo : q ≤ a) (hi : a ≤ s) : a = (c.decision m).earliest x t ∨ s = m := by
      have ok : c.Pivot m s (c.approve z.val) a := ⟨lo, hi, fun h => (small h).elim⟩
      obtain ⟨y, yes, _, hit, path⟩ :=
        c.realize (c.lower_path z ok) _ (c.lower_side size ok)
      have order := ((c.decision m).path_order_iff y _ x (hit.trans stop.symm)).mp (by
        simpa only [rounds_eq] using all y yes hit)
      have slow := order t (show t ≤ c.stop y by rwa [hit])
      rw [path t fit] at slow
      unfold lower anchor at slow
      unfold s at *
      omega
    have lo := touch q (Nat.le_refl _) quota
    have hi := touch s quota (Nat.le_refl _)
    exact .inr (show s = q ∨ s = m by omega)
  · intro cases
    let a := if 2 * q ≤ m + 1 then q else s
    have ok : c.Pivot m s (c.approve z.val) a := by
      change q ≤ a ∧ a ≤ s ∧ (2 * q ≤ m + 1 → a = q)
      unfold a
      split <;> omega
    obtain ⟨x, verdict, _, stop, path⟩ :=
      c.realize (c.lower_path z ok) _ (c.lower_side size ok)
    refine ⟨x, verdict, stop, fun y yes hit => ?_⟩
    simp only [rounds_eq]
    apply ((c.decision m).path_order_iff y _ x (hit.trans stop.symm)).mpr
    intro t ht
    have fit : t ≤ c.stop z := hit ▸ ht
    obtain ⟨u, pivot, le⟩ := c.exists_lower y
    specialize le t ht
    rw [hit, yes] at pivot
    rw [hit] at le
    rw [path t fit]
    obtain ⟨lo, hi, init⟩ := pivot
    have eq : a = u ∨ a = m := by unfold a q s; split <;> omega
    rcases eq with eq | eq
    · rwa [eq]
    apply Nat.le_trans _ le
    rw [eq]
    unfold lower anchor
    omega

instance : Decidable (c.Pivot m s v u) := by
  unfold Pivot
  infer_instance

/-- The last serial stop covered by all pivot paths. All stops below a
pivot are covered automatically. Only the reach at horizon m is needed. -/
def guaranteed (m : Nat) (v : Bool) (S : Schedule) (e r : Nat) : Nat :=
  last m fun s => ∀ u ≤ m, c.Pivot m m v u →
    s ≤ max (u - 1) (S.reach m e (c.lower m m u) r)

/-- The same checkpoints cover all stops with a given verdict. A pivot
of height u can only constrain stops from u onwards. -/
theorem guaranteed_iff (z : Panel m) (S : Schedule) (e r : Nat) :
    (∀ x : Panel m, c.approve x.val = c.approve z.val → c.stop x = c.stop z →
      c.rounds x e S ≤ r) ↔
    c.stop z ≤ c.guaranteed m (c.approve z.val) S e r := by
  rw [guaranteed, le_last_iff (fun _ _ _ => Nat.zero_le _)
    (fun le h u fit ok => Nat.le_trans le (h u fit ok)), and_iff_right (c.stop_le z)]
  have clip (u : Nat) (ok : c.Pivot m (c.stop z) (c.approve z.val) u) :
      S.time (c.stop z) e (c.lower m (c.stop z) u) ≤ r ↔
        c.stop z ≤ S.reach m e (c.lower m m u) r := by
    apply S.time_iff_reach (c.lower_path z ok)
    intro t ht
    have := c.stop_le z
    unfold lower anchor
    omega
  constructor
  · intro all u _ ok
    by_cases le : u ≤ c.stop z
    · have pivot : c.Pivot m (c.stop z) (c.approve z.val) u := ⟨ok.1, le, ok.2.2⟩
      obtain ⟨x, verdict, stop, late⟩ :=
        (c.slow_at_stop_iff z S e _).mpr ⟨u, pivot, Nat.le_refl _⟩
      exact Nat.le_trans ((clip u pivot).mp (Nat.le_trans late (all x verdict stop)))
        (Nat.le_max_right ..)
    · omega
  · intro all x verdict stop
    obtain ⟨u, ok, late⟩ :=
      (c.slow_at_stop_iff z S e _).mp ⟨x, verdict, stop, Nat.le_refl _⟩
    have fit := Nat.le_trans ok.2.1 (c.stop_le z)
    have bound := all u fit ⟨ok.1, fit, ok.2.2⟩
    have le := ok.2.1
    exact Nat.le_trans late ((clip _ ok).mpr (by omega))

variable {c} {w : Panel m}

/-- The serial entry consists of the stopping position, verdict and tie
count through the stop. A binary log can omit the third field. -/
def entry (c : Cutoff) (w : Panel m) : Nat × Bool × Nat :=
  (c.stop w, c.approve w.val, (w.val.take (c.stop w)).count tie)

theorem entry_perm {z : Panel m} (same : c.entry w = c.entry z) :
    (w.val.take (c.stop w)).Perm (z.val.take (c.stop z)) := by
  simp only [entry, Prod.mk.injEq] at same
  obtain ⟨len, verdict, ties⟩ := same
  by_cases zero : c.stop w = 0
  · simp [← len, zero]
  have a := c.wins_at_stop w (by omega)
  have b := c.wins_at_stop z (by omega)
  dsimp only at a b
  rw [verdict, ties, show m + 1 - c.stop w = m + 1 - c.stop z by rw [len]] at a
  have wins := Nat.add_right_cancel (a.trans b.symm)
  have sizes (u : Panel m) := List.length_take_of_le
    (show c.stop u ≤ u.val.length by rw [u.property]; exact c.stop_le u)
  have left := Vote.counts (w.val.take (c.stop w))
  have right := Vote.counts (z.val.take (c.stop z))
  rw [sizes] at left right
  apply List.perm_iff_count.mpr
  intro v
  cases v <;> omega

/-- Keeping the prefix through the stop preserves the record, the
stopping round and the bill, even if the last batch extends past it. -/
theorem replay_prefix {z : Panel m}
    (same : w.val.take (c.stop w) = z.val.take (c.stop w)) :
    c.entry w = c.entry z ∧
      ∀ S e, c.rounds w e S = c.rounds z e S ∧ c.trace S e m w = c.trace S e m z := by
  obtain ⟨stop, vote, cost⟩ := (c.decision m).replay_prefix (x := w) (y := z) same
  change c.stop w = c.stop z at stop
  change c.approve w.val = c.approve z.val at vote
  refine ⟨by rw [entry, entry, ← stop, same, vote], fun S e => ?_⟩
  rw [c.rounds_eq, c.rounds_eq, c.trace_eq_greedy]
  exact cost S e

/-- Recording ties through the stop fixes the stopped histogram. All
intermediate times remain attainable within that smaller class. -/
theorem rounds_at_entry {z : Panel m} (same : c.entry w = c.entry z)
    (S : Schedule) (stable : S.Stable m) (e r : Nat)
    (early : c.rounds w e S ≤ r) (late : r ≤ c.rounds z e S) :
    ∃ x : Panel m, c.entry x = c.entry w ∧ c.rounds x e S = r := by
  rw [c.rounds_eq] at early late
  obtain ⟨x, hit, perm, tail, time⟩ :=
    (c.decision m).rounds_at_histogram (x := w) (y := z) (entry_perm same) S stable e r early late
  change c.stop x = c.stop w at hit
  have full := perm.append (List.Perm.of_eq tail)
  rw [List.take_append_drop, List.take_append_drop] at full
  have vote : c.approve x.val = c.approve w.val := (c.decision m).invariant (x := x) (y := w) full
  change (x.val.take (c.stop w)).Perm (w.val.take (c.stop w)) at perm
  exact ⟨x, by rw [entry, entry, hit, vote, perm.count_eq], (c.rounds_eq S x e).trans time⟩

variable (c)

private theorem attain (z : Panel m) (S : Schedule) (stable : S.Stable m) (e r : Nat)
    (early : c.stop z ≤ S.fastest m (c.minimum m) e r)
    (ok : c.Pivot m (c.stop z) (c.approve z.val) u)
    (late : r ≤ S.time (c.stop z) e (c.lower m (c.stop z) u)) :
    ∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      c.rounds x e S = r ∧ (x.val.take (c.stop x)).count tie = 0 := by
  have p := c.lower_path z ok
  have upper := c.fast_path z
  obtain ⟨x, vx, fx, sx, px⟩ := c.realize upper _
    ((c.canEnd_of_panel z).mono upper (c.path_of_panel z).upper)
  obtain ⟨y, vy, fy, sy, py⟩ := c.realize p _ (c.lower_side p.fit ok)
  have binary {a : Panel m} (free : a.val.count tie = 0) :
      (a.val.take (c.stop a)).count tie = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans ((List.take_sublist _ _).count_le tie) (Nat.le_of_eq free))
  have same : c.entry x = c.entry y := by
    rw [entry, entry, binary fx, binary fy, vx, vy, sx, sy]
  obtain ⟨a, log, time⟩ := rounds_at_entry same S stable e r
    (by rw [← c.time_eq x S e upper sx px, S.fast_time_iff upper]; exact early)
    (by rw [← c.time_eq y S e p sy py]; exact late)
  simp only [entry, Prod.mk.injEq] at log
  exact ⟨a, log.2.1.trans vx, log.1.trans sx, time, log.2.2.trans (binary fx)⟩

/-- Under either stability condition the sharp upper and lower bounds
describe the entire support, even when the verdict is fixed. -/
theorem rounds_at_stop_iff (z : Panel m) (S : Schedule) (stable : S.Stable m) (e r : Nat) :
    (∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      c.rounds x e S = r) ↔
    c.stop z ≤ S.fastest m (c.minimum m) e r ∧
      ∃ u, c.Pivot m (c.stop z) (c.approve z.val) u ∧
        r ≤ S.time (c.stop z) e (c.lower m (c.stop z) u) := by
  constructor
  · rintro ⟨x, verdict, stop, rfl⟩
    exact ⟨stop ▸ c.fastest_bound x S e _ (Nat.le_refl _),
      (c.slow_at_stop_iff z S e _).mp ⟨x, verdict, stop, Nat.le_refl _⟩⟩
  · rintro ⟨early, u, ok, late⟩
    obtain ⟨x, verdict, stop, hit, _⟩ := c.attain z S stable e r early ok late
    exact ⟨x, verdict, stop, hit⟩

variable {c}

/-- With no ties through the stop, the entire interval remains attainable
even with a fixed tally. The suffix beyond the stop can stay unchanged. -/
theorem reorder_at_stop_iff (c : Cutoff) (z : Panel m)
    (free : (z.val.take (c.stop z)).count tie = 0) (S : Schedule) (stable : S.Stable m)
    (e r : Nat) :
    (∃ x : Panel m, x.val.Perm z.val ∧ c.entry x = c.entry z ∧ c.rounds x e S = r) ↔
    c.stop z ≤ S.fastest m (c.minimum m) e r ∧
      ∃ u, c.Pivot m (c.stop z) (c.approve z.val) u ∧
        r ≤ S.time (c.stop z) e (c.lower m (c.stop z) u) := by
  constructor
  · rintro ⟨x, _, same, time⟩
    simp only [entry, Prod.mk.injEq] at same
    exact (c.rounds_at_stop_iff z S stable e r).mp ⟨x, same.2.1, same.1, time⟩
  · rintro ⟨early, u, ok, late⟩
    obtain ⟨x, verdict, hit, time, binary⟩ := c.attain z S stable e r early ok late
    have eq : c.entry x = c.entry z := by
      unfold entry
      rw [binary, free, hit, verdict]
    let tail : Panel (m - c.stop x) := ⟨z.val.drop (c.stop x), by simp [z.property]⟩
    obtain ⟨log, cost⟩ := replay_prefix (x.fill_prefix tail)
    refine ⟨x.fill (c.stop x) tail, ?_, log.symm.trans eq, (cost _ _).1.symm.trans time⟩
    have perm := entry_perm eq
    rw [← hit] at perm
    exact (perm.append_right (z.val.drop (c.stop x))).trans
      (List.Perm.of_eq (List.take_append_drop ..))

end SameVerdict.Cutoff
