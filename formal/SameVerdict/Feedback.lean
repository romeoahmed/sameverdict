module

public import SameVerdict.Deadline

/-!
# How much feedback does the dispatcher receive?

The evaluator still sees the full purchased prefix. While the verdict is open,
the dispatcher sees a possibly coarser signal. The decision time stays fixed.
-/

public section

namespace SameVerdict.Audit

variable {X V D S : Type} {A : Audit X V D}

/-- A summary of purchased observations, including any memory needed for refinement. -/
structure Signal (A : Audit X V D) (S : Type) where
  /-- What the dispatcher receives after t purchases while the decision is open. -/
  read : Nat → X → S
  available : ∀ {t x y}, A.view t x = A.view t y → read t x = read t y
  refine : ∀ {i j x y}, i ≤ j → read j x = read j y → read i x = read i y

namespace Signal

variable (F : A.Signal S) {x y : X} {t i j : Nat}

open scoped Classical in
/-- After a verdict, keep the full view so that all earlier views can be recovered.
A stopped dispatcher never needs to inspect it. -/
noncomputable def observed (t : Nat) (x : X) : V ⊕ S :=
  if A.Decided x t then .inl (A.view t x) else .inr (F.read t x)

theorem observed_of_view (h : A.view t x = A.view t y) :
    F.observed t x = F.observed t y := by
  by_cases hx : A.Decided x t
  · simp only [observed, ite_eq_left hx, ite_eq_left ((A.decided_congr h).mp hx), h]
  · have hy := mt (A.decided_congr h).mpr hx
    simp only [observed, ite_eq_right hx, ite_eq_right hy, F.available h]

theorem view_of_decided (h : F.observed t x = F.observed t y) (done : A.Decided x t) :
    A.view t x = A.view t y := by
  by_cases hy : A.Decided y t <;> simp [observed, done, hy] at h
  exact h

theorem observed_refine (le : i ≤ j) (h : F.observed j x = F.observed j y) :
    F.observed i x = F.observed i y := by
  by_cases hx : A.Decided x j
  · exact F.observed_of_view (A.refine le (F.view_of_decided h hx))
  by_cases hy : A.Decided y j
  · exact F.observed_of_view (A.refine le (F.view_of_decided h.symm hy).symm)
  have hxi : ¬ A.Decided x i := fun hd => hx (A.decided_mono hd le)
  have hyi : ¬ A.Decided y i := fun hd => hy (A.decided_mono hd le)
  simp only [observed, ite_eq_right hx, ite_eq_right hy, Sum.inr.injEq] at h
  simp only [observed, ite_eq_right hxi, ite_eq_right hyi, F.refine le h]

/-- Restrict feedback while preserving the decision, prices, capacity and budget. -/
@[expose] noncomputable def restricted : Audit X (V ⊕ S) D where
  horizon := A.horizon
  view := F.observed
  refine := F.observed_refine
  verdict := A.verdict
  full h := A.full (F.view_of_decided h (fun _ hv => A.full hv))
  price := A.price
  zero := A.zero
  mono := A.mono
  cap := A.cap
  cover := by
    intro t x y h ne
    by_cases done : A.Decided x t
    · exact False.elim (ne (done y (F.view_of_decided h done)))
    · exact (A.serial_safe 0 done).2.2 x rfl
  width := A.width
  pos := A.pos

theorem decided_iff : F.restricted.Decided x t ↔ A.Decided x t :=
  ⟨fun hd y hv => hd y (F.observed_of_view hv),
   fun hd y hv => hd y (F.view_of_decided hv hd)⟩

theorem legal_of_restricted {q : Nat → X → Nat} (hq : F.restricted.Legal q) :
    A.Legal q where
  start := hq.start
  advance := hq.advance
  bound := hq.bound
  batch := hq.batch
  paid := hq.paid
  causal n x y eq h := hq.causal n x y eq (F.observed_of_view h)

/-- On open prefixes the next order can be reconstructed from the signal. -/
@[expose] def Determines (q : Nat → X → Nat) : Prop :=
  ∀ n x y, ¬ A.Decided x (q n x) → ¬ A.Decided y (q n x) →
    F.read (q n x) x = F.read (q n x) y → q (n + 1) x = q (n + 1) y

theorem legal_iff {q : Nat → X → Nat} :
    F.restricted.Legal q ↔ A.Legal q ∧ F.Determines q := by
  constructor
  · intro hq
    refine ⟨F.legal_of_restricted hq, ?_⟩
    intro n x y hx hy eq
    have same : F.observed (q n x) x = F.observed (q n x) y := by
      simp only [observed, ite_eq_right hx, ite_eq_right hy, eq]
    exact hq.causal n x y (hq.agree n x y same) same
  · rintro ⟨hq, info⟩
    refine ⟨⟨hq.start, hq.advance, hq.bound, hq.batch, ?_⟩, hq.paid⟩
    intro n x y prev eq
    change F.observed (q n x) x = F.observed (q n x) y at eq
    by_cases hx : A.Decided x (q n x)
    · exact hq.causal _ _ _ prev (F.view_of_decided eq hx)
    by_cases hy : A.Decided y (q n x)
    · exact hq.causal _ _ _ prev (F.view_of_decided eq.symm hy).symm
    apply info n x y hx hy
    simpa only [observed, ite_eq_right hx, ite_eq_right hy, Sum.inr.injEq] using eq

/-- A summary preserves the entire greedy purchase trajectory precisely when
it identifies the next endpoint at each reachable unresolved prefix. -/
theorem same_trace_iff : F.restricted.greedy = A.greedy ↔ F.Determines A.greedy := by
  constructor
  · intro eq
    exact (F.legal_iff.mp (eq ▸ F.restricted.greedy_legal : F.restricted.Legal A.greedy)).2
  · intro info
    have hfull := F.legal_of_restricted F.restricted.greedy_legal
    have hlimited := F.legal_iff.mpr ⟨A.greedy_legal, info⟩
    funext n x
    induction n with
    | zero => rw [F.restricted.greedy_legal.start, A.greedy_legal.start]
    | succ n ih =>
      by_cases hd : A.Decided x (A.greedy n x)
      · have hd' := F.decided_iff.mpr (show A.Decided x (F.restricted.greedy n x) from ih.symm ▸ hd)
        rw [F.restricted.greedy_stops hd', A.greedy_stops hd, ih]
      · refine Nat.le_antisymm (A.le_next_of_eq hfull ih hd) ?_
        apply F.restricted.le_next_of_eq hlimited ih.symm
        rw [F.decided_iff, ih]
        exact hd

/-- No loss of feedback can buy an earlier decision under the same pathwise cap. -/
theorem full_feedback_dominates (n : Nat)
    (h : A.Decided x (F.restricted.greedy n x)) : A.Decided x (A.greedy n x) :=
  (A.deadline_iff x n).mpr ⟨_, F.legal_of_restricted F.restricted.greedy_legal, h⟩

/-- Exact optimality among dispatchers with access to this signal. -/
theorem deadline_iff (n : Nat) :
    A.Decided x (F.restricted.greedy n x) ↔
      ∃ q, F.restricted.Legal q ∧ A.Decided x (q n x) := by
  simp only [← F.decided_iff]
  exact F.restricted.deadline_iff x n

end Signal

/-- No outcome information reaches the dispatcher while a verdict is pending. -/
def blind (A : Audit X V D) : A.Signal Unit where
  read _ _ := ()
  available _ := rfl
  refine _ _ := rfl

/-- With only a continue signal the budget must hold on every open run. -/
theorem blind_safe_iff (A : Audit X V D) {x : X} {n t j : Nat} (hx : ¬ A.Decided x t) :
    A.blind.restricted.Safe x n t j ↔
      j ≤ A.horizon ∧ j ≤ t + A.width n ∧ ∀ y, ¬ A.Decided y t → A.price j ≤ A.cap y := by
  have eq (y : X) : A.blind.observed t x = A.blind.observed t y ↔ ¬ A.Decided y t := by
    by_cases hy : A.Decided y t <;> simp [Signal.observed, hx, hy, blind]
  simp only [Safe, Signal.restricted, eq]

/-- All still-open worlds use the same next checkpoint. -/
theorem fixed_checkpoint (A : Audit X V D) (x y : X) (n : Nat)
    (hx : ¬ A.Decided x (A.blind.restricted.greedy n x))
    (hy : ¬ A.Decided y (A.blind.restricted.greedy n x)) :
    A.blind.restricted.greedy (n + 1) x = A.blind.restricted.greedy (n + 1) y := by
  exact (A.blind.legal_iff.mp A.blind.restricted.greedy_legal).2 n x y hx hy rfl

end SameVerdict.Audit
