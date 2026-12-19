module

public import SameVerdict.Schedule

/-!
# Comparing every schedule at once

Clip each order at the serial stop. An earlier stop and a larger path
of earliest decisions give a weakly faster review on every schedule.
Conversely, any failure of this order is visible by round two using
positive prices and a single surcharge.
-/

@[expose] public section

namespace SameVerdict

variable {m s v e i t k : Nat} {b f : Nat → Nat}

namespace Schedule

variable (S : Schedule)

/-- Progress through the serial stop. An order can buy more than this. -/
def reach (s e : Nat) (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    let t := reach s e b r
    S.endpoint s e r t (b t)

theorem reach_le : S.reach s e b i ≤ s := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact (S.le_endpoint_iff.mp (Nat.le_refl _)).1

/-- The comparison survives clipping at the target stop. -/
theorem reach_mono (finish : b s = s)
    (mono : ∀ i j, i ≤ j → j ≤ s → b i ≤ b j)
    (le : ∀ t < s, min s (f t) ≤ b t) (e i : Nat) :
    min s (S.reach v e f i) ≤ S.reach s e b i := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    let x := S.reach s e b i
    let y := S.reach v e f i
    have size : x ≤ s := S.reach_le
    change min s y ≤ x at ih
    change min s (S.endpoint v e i y (f y)) ≤ S.endpoint s e i x (b x)
    by_cases done : x = s
    · rw [done, finish]
      exact S.le_endpoint_iff.mpr ⟨Nat.min_le_left .., by omega,
        Nat.le_trans (S.mono (Nat.min_le_left ..)) (Nat.le_add_right _ _)⟩
    have path := Nat.le_trans (le y (by omega)) (mono y x (by omega) size)
    obtain ⟨_, width, cost⟩ := S.le_endpoint_iff.mp
      (Nat.le_refl (S.endpoint v e i y (f y)))
    apply S.le_endpoint_iff.mpr
    refine ⟨Nat.min_le_left .., by omega, ?_⟩
    rcases Nat.le_total s (f y) with high | low
    · exact Nat.le_trans (S.mono (by omega)) (Nat.le_add_right _ _)
    exact Nat.le_trans (S.mono (Nat.min_le_right ..)) (Nat.le_trans cost
      (Nat.add_le_add_right (S.mono (by omega)) _))

/-- Unit prices with one surcharge after k. Take t answers first if
t is positive, then lift the capacity limit. -/
def probe (m t k : Nat) : Schedule where
  price j := if j ≤ k then j else j + m
  zero := by simp
  mono := by intro a b le; split <;> split <;> omega
  width r := if r = 0 ∧ 0 < t then t else m + 1
  pos := by intro r; split <;> omega

end Schedule

namespace Decision

open Schedule

variable {α β V W : Type} (D : Decision α V m) (x : Word α m)

/-- Through the stop, the earliest compatible decision determines the
timing of every purchase, including a last order extending past the stop. -/
theorem rounds_le_reach (S : Schedule) (e r : Nat)
    (path : ∀ t ≤ D.stop x, D.earliest x t = b t) :
    D.rounds S x e ≤ r ↔ D.stop x ≤ S.reach (D.stop x) e b r := by
  let A := D.audit S e
  have track (i : Nat) :
      S.reach (D.stop x) e b i = min (D.stop x) (A.greedy i x) := by
    induction i with
    | zero => simp [reach, Audit.greedy]
    | succ i ih =>
      by_cases before : A.greedy i x < D.stop x
      · rw [reach, ih, Nat.min_eq_right (Nat.le_of_lt before)]
        dsimp only
        rw [← path _ (Nat.le_of_lt before), Audit.greedy, D.step_eq S before]
        apply eq_of_same_bounds
        intro j
        rw [Nat.le_min, le_endpoint_iff, le_endpoint_iff]
        have := D.stop_le x
        omega
      have past := Nat.le_trans (Nat.le_of_not_gt before) (A.greedy_advance i x)
      rw [reach, ih, Nat.min_eq_left (Nat.le_of_not_gt before), Nat.min_eq_left past]
      dsimp only
      rw [← path _ (Nat.le_refl _), D.earliest_of_done (Nat.le_refl _)]
      exact Nat.le_antisymm (S.le_endpoint_iff.mp (Nat.le_refl _)).1
        (S.le_endpoint_iff.mpr ⟨Nat.le_refl _, Nat.le_add_right .., Nat.le_add_right ..⟩)
  rw [rounds_le_iff, track, Nat.le_min, and_iff_right (Nat.le_refl _)]

private def opening (t : Nat) : Nat := if t = 0 then 0 else 1

private theorem probe_start (live : 0 < D.stop x) (le : t ≤ k) (fit : k ≤ m) :
    (D.audit (probe m t k) m).greedy (opening t) x = t := by
  by_cases zero : t = 0
  · simp [zero, opening, Audit.greedy]
  rw [opening, ite_eq_right zero, Audit.greedy, Audit.greedy, D.step_eq _ live]
  apply eq_of_same_bounds
  intro j
  rw [le_endpoint_iff]
  simp only [probe, Nat.zero_add, true_and, ite_eq_left (Nat.pos_of_ne_zero zero)]
  split <;> split <;> omega

/-- At allowance m the first t answers always fit. When the stop is
beyond k, one more order finishes exactly if its safe base clears k. -/
theorem probe_iff (le : t ≤ k) (before : k < D.stop x) :
    D.rounds (probe m t k) x m ≤ (if t = 0 then 0 else 1) + 1 ↔ k < D.earliest x t := by
  have fit := D.stop_le x
  change D.rounds (probe m t k) x m ≤ opening t + 1 ↔ _
  rw [rounds_le_iff, Audit.greedy, D.probe_start x (by omega) le (by omega),
    D.step_eq _ (by omega), le_endpoint_iff]
  have wide : (probe m t k).width (opening t) = m + 1 := by
    by_cases ht : t = 0 <;> simp [probe, opening, ht]
  rw [wide]
  simp only [probe]
  split <;> split <;> omega

private theorem stop_probe (le : t ≤ m) :
    D.rounds (probe m t m) x m ≤ opening t ↔ D.stop x ≤ t := by
  rw [rounds_le_iff]
  by_cases live : 0 < D.stop x
  · rw [D.probe_start x live le (Nat.le_refl _)]
  omega

variable (E : Decision β W m) (y : Word β m)

/-- If the first review never misses a deadline met by the second on
the probes, its stop is earlier and its clipped path is higher. -/
theorem path_of_probes
    (test : ∀ t k r, t ≤ k → k ≤ m → r ≤ 2 →
      E.rounds (probe m t k) y m ≤ r → D.rounds (probe m t k) x m ≤ r) :
    D.stop x ≤ E.stop y ∧ ∀ t < D.stop x, min (D.stop x) (E.earliest y t) ≤ D.earliest x t := by
  have stops : D.stop x ≤ E.stop y := by
    have fit := E.stop_le y
    have short : opening (E.stop y) ≤ 2 := by unfold opening; split <;> decide
    exact (D.stop_probe x fit).mp (test _ _ _ fit (Nat.le_refl _) short
      ((E.stop_probe y fit).mpr (Nat.le_refl _)))
  refine ⟨stops, fun t ht => Nat.le_of_not_gt ?_⟩
  intro bad
  have le := Nat.le_of_lt (D.open_earliest ht)
  have := D.stop_le x
  have yes := (E.probe_iff y le (by omega)).mpr (by omega)
  have no := (D.probe_iff x le (by omega)).mp (test _ _ _ le (by omega) (by split <;> decide) yes)
  exact Nat.lt_irrefl _ no

/-- Universal timing order for any two symmetric decisions with the same
horizon. They may have different alphabets, verdict types and stops. -/
theorem rounds_le_all_iff :
    (∀ S e, D.rounds S x e ≤ E.rounds S y e) ↔
    D.stop x ≤ E.stop y ∧ ∀ t < D.stop x, min (D.stop x) (E.earliest y t) ≤ D.earliest x t := by
  constructor
  · intro h
    exact D.path_of_probes x E y fun _ _ _ _ _ _ => Nat.le_trans (h _ _)
  rintro ⟨stops, le⟩ S e
  let r := E.rounds S y e
  have hit := (E.rounds_le_reach y S e r (b := E.earliest y) (fun _ _ => rfl)).mp (Nat.le_refl _)
  have ahead := S.reach_mono (v := E.stop y) (D.earliest_of_done (Nat.le_refl _))
    (fun _ _ ij _ => (D.staircase x ij).1) le e r
  exact (D.rounds_le_reach x S e r (fun _ _ => rfl)).mpr
    (Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_trans stops hit⟩) ahead)

/-- At a common serial stop the timing order is exactly the reverse
pointwise order on the paths of earliest decisions. -/
theorem path_order_iff (same : D.stop x = E.stop y) :
    (∀ S e, D.rounds S x e ≤ E.rounds S y e) ↔
    ∀ t ≤ D.stop x, E.earliest y t ≤ D.earliest x t := by
  rw [D.rounds_le_all_iff x E y]
  constructor
  · rintro ⟨_, path⟩ t _
    have bound : E.earliest y t ≤ D.stop x := same.symm ▸ E.earliest_le rfl
    by_cases ht : t < D.stop x
    · simpa only [Nat.min_eq_right bound] using path t ht
    rwa [D.earliest_of_done (Nat.le_of_not_gt ht)]
  · exact fun path => ⟨Nat.le_of_eq same,
      fun t lt => Nat.le_trans (Nat.min_le_right ..) (path t (Nat.le_of_lt lt))⟩

/-- Checking deadlines through round two on the probe family is complete. -/
theorem probes_iff :
    (∀ t k r, t ≤ k → k ≤ m → r ≤ 2 →
      E.rounds (probe m t k) y m ≤ r → D.rounds (probe m t k) x m ≤ r) ↔
    ∀ S e, D.rounds S x e ≤ E.rounds S y e :=
  ⟨fun h => (D.rounds_le_all_iff x E y).mpr (D.path_of_probes x E y h),
    fun h _ _ _ _ _ _ => Nat.le_trans (h _ _)⟩

end Decision

end SameVerdict
