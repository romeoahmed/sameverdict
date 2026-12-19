module

public import SameVerdict.Rounds.Paths
public import SameVerdict.Rounds.Timing

/-!
# From earliest stops to completion rounds

Clipping a purchase at the serial stop preserves its finishing round.
The fastest word therefore works for every schedule and allowance,
and one sequence of checkpoints covers every possible stop.
-/

@[expose] public section

namespace SameVerdict

open Cutoff

variable {m d s e i t : Nat} {b f : Nat → Nat}

namespace Schedule

variable (S : Schedule)

/-- First round reaching the stop on path b. -/
def time (s e : Nat) (b : Nat → Nat) : Nat :=
  first s fun r => s ≤ S.reach s e b r

theorem progress (p : StopPath m d s b) (e i : Nat) :
    min s (S.reach s e b i + 1) ≤ S.reach s e b (i + 1) := by
  have width := S.pos i
  have enough : min s (S.reach s e b i + 1) ≤ b (S.reach s e b i) := by
    rcases Nat.eq_or_lt_of_le S.reach_le with done | lt
    · rw [done, p.finish]
      exact Nat.min_le_left ..
    · have := p.pending _ lt
      omega
  rw [reach]
  exact S.le_endpoint_iff.mpr ⟨by omega, by omega, Nat.le_trans (S.mono enough)
    (Nat.le_add_right _ _)⟩

theorem time_le_iff (p : StopPath m d s b) :
    S.time s e b ≤ i ↔ s ≤ S.reach s e b i := by
  apply first_le_iff
  · intro a j le h
    induction le with
    | refl => exact h
    | @step j _ ih =>
      have := S.progress p e j
      exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_succ_of_le ih⟩) this
  · suffices ∀ j, min s j ≤ S.reach s e b j from by simpa using this s
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact Nat.le_trans (by omega) (S.progress p e j)

theorem time_anti (p : StopPath m d s b) (q : StopPath m d s f)
    (le : ∀ t ≤ s, b t ≤ f t) (e : Nat) : S.time s e f ≤ S.time s e b := by
  have done := (S.time_le_iff p).mp (Nat.le_refl (S.time s e b))
  have ahead := S.reach_mono (v := s) (f := b) q.finish (fun _ _ ij hj => (q.compare ij hj).1)
    (fun t lt => Nat.le_trans (Nat.min_le_right ..) (le t (Nat.le_of_lt lt))) e (S.time s e b)
  exact (S.time_le_iff q).mpr (Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, done⟩) ahead)

/-- A single run of the upper envelope gives the first possible round
for every serial stop. -/
def fastest (m d e : Nat) : Nat → Nat :=
  S.reach m e (fastBase m d)

theorem fastest_le_room (m d e r : Nat) : S.fastest m d e r ≤ S.room r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have cap := (S.le_endpoint_iff.mp
      (Nat.le_refl (S.endpoint m e r (S.fastest m d e r) (fastBase m d (S.fastest m d e r))))).2.1
    exact Nat.le_trans cap (Nat.add_le_add_right ih _)

/-- Truncating a path at the recorded stop commutes with each round.
A single run out to m therefore prices all compatible stopping times. -/
theorem time_iff_reach (p : StopPath m d s b)
    (agree : ∀ t ≤ m, b (min s t) = min s (f t)) :
    S.time s e b ≤ i ↔ s ≤ S.reach m e f i := by
  have clip (j : Nat) : S.reach s e b j = min s (S.reach m e f j) := by
    induction j with
    | zero => simp [reach]
    | succ j ih =>
      rw [reach, ih, reach]
      dsimp only
      rw [agree _ S.reach_le]
      apply eq_of_same_bounds
      intro k
      rw [Nat.le_min, le_endpoint_iff, le_endpoint_iff]
      have fit := p.fit
      generalize f (S.reach m e f j) = u
      by_cases le : u ≤ s
      · rw [Nat.min_eq_right le]
        omega
      rw [Nat.min_eq_left (by omega : s ≤ u)]
      by_cases hi : k ≤ s
      · have := S.mono hi
        have := S.mono (by omega : s ≤ u)
        omega
      · omega
  rw [S.time_le_iff p, clip]
  exact Nat.le_min.trans (and_iff_right (Nat.le_refl _))

theorem fast_time_iff (p : StopPath m d s (fun t => min s (fastBase m d t))) :
    S.time s e (fun t => min s (fastBase m d t)) ≤ i ↔ s ≤ S.fastest m d e i :=
  S.time_iff_reach p (f := fastBase m d) (by
    intro t ht
    unfold fastBase
    omega)

end Schedule

namespace Cutoff

variable (c : Cutoff)

/-- Clipping the executable purchases to the stopping time preserves timing
even when the last purchase extends strictly past the decisive answer. -/
theorem time_eq (x : Panel m) (S : Schedule) (e : Nat)
    (p : StopPath m d s b) (hit : c.stop x = s)
    (path : ∀ t ≤ s, (c.decision m).earliest x t = b t) :
    S.time s e b = c.rounds x e S := by
  subst s
  have iff (r : Nat) : S.time (c.stop x) e b ≤ r ↔ c.rounds x e S ≤ r := by
    rw [S.time_le_iff p, c.rounds_eq, (c.decision m).rounds_le_reach x S e r path]
    rfl
  exact Nat.le_antisymm ((iff _).mpr (Nat.le_refl _)) ((iff _).mp (Nat.le_refl _))

theorem StopPath.upper (p : StopPath m d s b) (t : Nat) (ht : t ≤ s) :
    b t ≤ min s (Schedule.fastBase m d t) := by
  have bounds := p.bounds ht
  have ceiling := p.ceiling t ht
  have := (p.compare ht (Nat.le_refl _)).1
  rw [p.finish] at this
  unfold Schedule.fastBase
  omega

/-- A necessary condition for finishing by round r. -/
theorem fastest_bound (x : Panel m) (S : Schedule) (e r : Nat)
    (done : c.rounds x e S ≤ r) :
    c.stop x ≤ S.fastest m (c.minimum m) e r := by
  have p := c.path_of_panel x
  rw [← c.time_eq x S e p rfl (fun _ _ => rfl)] at done
  exact (S.fast_time_iff (c.fast_path x)).mp
    (Nat.le_trans (S.time_anti p (c.fast_path x) p.upper e) done)

/-- One binary word attains the fastest possible delivery for every
calendar, price list and allowance, keeping both stop and verdict. -/
theorem fast_at_stop (z : Panel m) :
    ∃ x : Panel m, c.approve x.val = c.approve z.val ∧ c.stop x = c.stop z ∧
      ∀ (S : Schedule) (e r : Nat),
        c.rounds x e S ≤ r ↔ c.stop z ≤ S.fastest m (c.minimum m) e r := by
  obtain ⟨x, yes, _, hit, path⟩ := c.realize (c.fast_path z) _
    ((c.canEnd_of_panel z).mono (c.fast_path z) (c.path_of_panel z).upper)
  refine ⟨x, yes, hit, fun S e r => ?_⟩
  rw [← c.time_eq x S e (c.fast_path z) hit path, S.fast_time_iff (c.fast_path z)]

end Cutoff

end SameVerdict
