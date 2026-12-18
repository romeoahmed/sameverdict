module

public import SameVerdict.Boundary

/-!
# Prefix decisions under a pathwise spending limit

A policy observes the next block only after ordering it. Each possible world has
its own spending limit. The policy can use only the current view of that world.
-/

public section

namespace SameVerdict

/-- A view can be any encoding of the information available after t purchases.
The cap covers the next serial purchase whenever a verdict is still open. -/
structure Audit (X V D : Type) where
  /-- Maximum number of purchases. The complete view determines the verdict. -/
  horizon : Nat
  /-- Information available after t purchases in a given world. -/
  view : Nat → X → V
  refine : ∀ {i j x y}, i ≤ j → view j x = view j y → view i x = view i y
  /-- The decision to reproduce on every world. -/
  verdict : X → D
  full : ∀ {x y}, view horizon x = view horizon y → verdict x = verdict y
  /-- Cumulative price of the first t purchases. -/
  price : Nat → Nat
  zero : price 0 = 0
  mono : ∀ {i j}, i ≤ j → price i ≤ price j
  /-- Total allowed spending in each world, possibly unknown to the buyer. -/
  cap : X → Nat
  cover : ∀ {t x y}, view t x = view t y → verdict x ≠ verdict y → price (t + 1) ≤ cap x
  /-- Maximum size of one order, indexed by round starting at zero. -/
  width : Nat → Nat
  pos : ∀ n, 0 < width n

namespace Audit

variable {X V D : Type} (A : Audit X V D) {x y : X} {i j t u : Nat}

/-- All worlds giving this view prescribe the same final verdict. -/
@[expose] def Decided (x : X) (t : Nat) : Prop :=
  ∀ y, A.view t x = A.view t y → A.verdict x = A.verdict y

theorem decided_mono (h : A.Decided x i) (hij : i ≤ j) : A.Decided x j :=
  fun y hy => h y (A.refine hij hy)

theorem decided_congr (h : A.view t x = A.view t y) :
    A.Decided x t ↔ A.Decided y t := by
  constructor
  · exact fun hx z hz => (hx y h).symm.trans (hx z (h.trans hz))
  · exact fun hy z hz => (hy x h.symm).symm.trans (hy z (h.symm.trans hz))

theorem before_end (h : ¬ A.Decided x t) : t < A.horizon := by
  apply Nat.lt_of_not_ge
  exact fun ht => h (A.decided_mono (fun _ he => A.full he) ht)

/-- The upper bounds on an endpoint at round n. Smaller endpoints inherit them. -/
@[expose] def Safe (x : X) (n t j : Nat) : Prop :=
  j ≤ A.horizon ∧ j ≤ t + A.width n ∧
  ∀ y, A.view t x = A.view t y → A.price j ≤ A.cap y

theorem safe_mono {n : Nat} (h : A.Safe x n t j) (htu : t ≤ u) (hij : i ≤ j) :
    A.Safe x n u i := by
  obtain ⟨hm, hw, hc⟩ := h
  exact ⟨Nat.le_trans hij hm, by omega,
    fun y hy => Nat.le_trans (A.mono hij) (hc y (A.refine htu hy))⟩

/-- The next serial request is always affordable on every compatible world. -/
theorem serial_safe (n : Nat) (h : ¬ A.Decided x t) : A.Safe x n t (t + 1) := by
  refine ⟨A.before_end h, Nat.add_le_add_left (A.pos n) t, ?_⟩
  intro y hy
  have hy' : ¬ A.Decided y t := fun hd => h ((A.decided_congr hy).mpr hd)
  apply Classical.byContradiction
  intro over
  exact hy' (fun _ hv => Classical.byContradiction fun ne => over (A.cover hv ne))

open scoped Classical in
/-- Stay at a decided prefix. Otherwise take the largest safe endpoint. -/
noncomputable def step (x : X) (n t : Nat) : Nat :=
  if A.Decided x t then t else last A.horizon (A.Safe x n t)

theorem step_of_decided (n : Nat) (h : A.Decided x t) : A.step x n t = t := by
  simp only [step, ite_eq_left h]

theorem le_step_iff {n : Nat} (h : ¬ A.Decided x t) :
    j ≤ A.step x n t ↔ A.Safe x n t j := by
  classical
  have zero : A.Safe x n t 0 := ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ => by
    rw [A.zero]
    exact Nat.zero_le _⟩
  rw [step, ite_eq_right h, le_last_iff zero (fun le hs => A.safe_mono hs (Nat.le_refl _) le)]
  exact ⟨And.right, fun hs => ⟨hs.1, hs⟩⟩

theorem step_safe (n : Nat) (h : ¬ A.Decided x t) : A.Safe x n t (A.step x n t) :=
  (A.le_step_iff h).mp (Nat.le_refl _)

theorem step_progress (n : Nat) (h : ¬ A.Decided x t) : t < A.step x n t :=
  (A.le_step_iff h).mpr (A.serial_safe n h)

theorem step_congr (n : Nat) (h : A.view t x = A.view t y) :
    A.step x n t = A.step y n t := by
  by_cases hx : A.Decided x t
  · simp only [step, ite_eq_left hx, ite_eq_left ((A.decided_congr h).mp hx)]
  have hy := mt (A.decided_congr h).mpr hx
  have transfer : ∀ j, A.Safe x n t j ↔ A.Safe y n t j := by
    intro j
    unfold Safe
    rw [h]
  exact Nat.le_antisymm
    ((A.le_step_iff hy).mpr ((transfer _).mp (A.step_safe n hx)))
    ((A.le_step_iff hx).mpr ((transfer _).mpr (A.step_safe n hy)))

/-- Total units purchased through n rounds on world x. -/
@[expose] noncomputable def greedy : Nat → X → Nat
  | 0, _ => 0
  | n + 1, x => A.step x n (greedy n x)

/-- A policy is specified by its cumulative purchases. Causality says agreeing on
what has been bought suffices to reproduce the next order. Empty rounds allow
padding a finished policy. -/
structure Policy (q : Nat → X → Nat) : Prop where
  start : ∀ x, q 0 x = 0
  advance : ∀ n x, q n x ≤ q (n + 1) x
  bound : ∀ n x, q n x ≤ A.horizon
  batch : ∀ n x, q (n + 1) x ≤ q n x + A.width n
  causal : ∀ n x y, q n x = q n y → A.view (q n x) x = A.view (q n x) y → q (n + 1) x = q (n + 1) y

/-- The bill condition mentions only the actual world. -/
structure Legal (q : Nat → X → Nat) : Prop extends A.Policy q where
  paid : ∀ n x, A.price (q n x) ≤ A.cap x

theorem Policy.mono {A : Audit X V D} {q : Nat → X → Nat} (hq : A.Policy q)
    (h : i ≤ j) (x : X) : q i x ≤ q j x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (hq.advance _ x)

/-- Agreement at the endpoint reached on x already forces the other run to
have reached that endpoint. No synchronization assumption is needed. -/
theorem Policy.agree {A : Audit X V D} {q : Nat → X → Nat} (hq : A.Policy q) (n : Nat) (x y : X)
    (h : A.view (q n x) x = A.view (q n x) y) : q n x = q n y := by
  induction n with
  | zero => rw [hq.start, hq.start]
  | succ n ih =>
    have prev := A.refine (hq.advance n x) h
    exact hq.causal n x y (ih prev) prev

/-- Causality turns actual bills into constraints on all indistinguishable worlds. -/
theorem safe_of_legal {q : Nat → X → Nat} (hq : A.Legal q) (n : Nat) (x : X) :
    A.Safe x n (q n x) (q (n + 1) x) := by
  refine ⟨hq.bound _ _, hq.batch _ _, fun y hy => ?_⟩
  rw [hq.causal n x y (hq.agree n x y hy) hy]
  exact hq.paid _ _

theorem greedy_advance (n : Nat) (x : X) : A.greedy n x ≤ A.greedy (n + 1) x := by
  rw [greedy]
  by_cases h : A.Decided x (A.greedy n x)
  · simp only [A.step_of_decided n h, Nat.le_refl]
  · exact Nat.le_of_lt (A.step_progress n h)

theorem greedy_bounds (n : Nat) (x : X) :
    A.greedy n x ≤ A.horizon ∧ A.price (A.greedy n x) ≤ A.cap x := by
  induction n with
  | zero => simp [greedy, A.zero]
  | succ n ih =>
    rw [greedy]
    by_cases h : A.Decided x (A.greedy n x)
    · rwa [A.step_of_decided _ h]
    · have hs := (A.step_safe n h)
      exact ⟨hs.1, hs.2.2 x rfl⟩

theorem greedy_legal : A.Legal A.greedy where
  start _ := rfl
  advance := A.greedy_advance
  bound n x := (A.greedy_bounds n x).1
  paid n x := (A.greedy_bounds n x).2
  causal n x y eq h := by rw [greedy, greedy, ← eq, A.step_congr n h]
  batch n x := by
    rw [greedy]
    by_cases h : A.Decided x (A.greedy n x)
    · simp [A.step_of_decided n h]
    · exact (A.step_safe n h).2.1

/-- Once the verdict is known, greedy issues no further requests. -/
theorem greedy_stops {n : Nat} (done : A.Decided x (A.greedy n x)) :
    A.greedy (n + 1) x = A.greedy n x := by
  rw [greedy, A.step_of_decided _ done]

theorem le_next_of_safe {n : Nat} (h : ¬ A.Decided x (A.greedy n x))
    (hs : A.Safe x n (A.greedy n x) j) : j ≤ A.greedy (n + 1) x := by
  rw [greedy]
  exact (A.le_step_iff h).mpr hs

/-- At a common unresolved prefix, greedy is maximal for the next dispatch. -/
theorem le_next_of_eq {q : Nat → X → Nat} {n : Nat} (hq : A.Legal q)
    (eq : q n x = A.greedy n x) (h : ¬ A.Decided x (A.greedy n x)) :
    q (n + 1) x ≤ A.greedy (n + 1) x := by
  have hs := A.safe_of_legal hq n x
  rw [eq] at hs
  exact A.le_next_of_safe h hs

/-- A certificate that r rounds cannot suffice. Each cut rules out crossing the
next mark, and the final mark still leaves opposite verdicts possible. -/
@[expose] def Barrier (x : X) (r : Nat) : Prop :=
  ∃ s : Nat → Nat, s 0 = 0 ∧ ¬ A.Decided x (s r) ∧
    ∀ n, n < r → s n < s (n + 1) ∧ ¬ A.Safe x n (s n) (s (n + 1) + 1)

theorem greedy_mono (h : i ≤ j) (x : X) : A.greedy i x ≤ A.greedy j x :=
  A.greedy_legal.mono h x

private theorem greedy_cut {r n : Nat} (miss : ¬ A.Decided x (A.greedy r x)) (hn : n < r) :
    A.greedy n x < A.greedy (n + 1) x ∧
      ¬ A.Safe x n (A.greedy n x) (A.greedy (n + 1) x + 1) := by
  have pending : ¬ A.Decided x (A.greedy n x) :=
    fun hd => miss (A.decided_mono hd (A.greedy_mono (Nat.le_of_lt hn) x))
  exact ⟨by rw [greedy]; exact A.step_progress n pending,
    fun hs => Nat.not_succ_le_self _ (A.le_next_of_safe pending hs)⟩

/-- Every failed greedy trajectory supplies its own certificate. -/
theorem barrier_of_miss {r : Nat} (h : ¬ A.Decided x (A.greedy r x)) :
    A.Barrier x r :=
  ⟨fun n => A.greedy n x, rfl, h, fun _ hn => A.greedy_cut h hn⟩

/-- It suffices to bound an arbitrary sequence on its open prefixes. -/
theorem blocked {q : Nat → Nat} {r : Nat} (start : q 0 = 0)
    (safe : ∀ n, ¬ A.Decided x (q n) → A.Safe x n (q n) (q (n + 1)))
    (hb : A.Barrier x r) : ¬ A.Decided x (q r) := by
  obtain ⟨s, h0, last, cuts⟩ := hb
  have behind : ∀ n, n ≤ r → ¬ A.Decided x (s n) → q n ≤ s n := by
    intro n
    induction n with
    | zero => simp [start, h0]
    | succ n ih =>
      intro hn openNow
      obtain ⟨advance, blocked⟩ := cuts n hn
      have openPrev := mt (fun h => A.decided_mono h (Nat.le_of_lt advance)) openNow
      have prev := ih (by omega) openPrev
      have openQ := mt (fun h => A.decided_mono h prev) openPrev
      exact Nat.le_of_not_lt fun lt => blocked (A.safe_mono (safe n openQ) prev lt)
  exact fun hd => last (A.decided_mono hd (behind r (Nat.le_refl _) last))

/-- An arbitrary legal policy stays behind every barrier, mark by mark. -/
theorem miss_of_barrier {q : Nat → X → Nat} {r : Nat} (hq : A.Legal q)
    (hb : A.Barrier x r) : ¬ A.Decided x (q r x) :=
  A.blocked (q := fun n => q n x) (hq.start x) (fun n _ => A.safe_of_legal hq n x) hb

/-- One policy attains every attainable deadline on every world. -/
theorem deadline_iff (x : X) (r : Nat) :
    A.Decided x (A.greedy r x) ↔ ∃ q, A.Legal q ∧ A.Decided x (q r x) := by
  refine ⟨fun h => ⟨_, A.greedy_legal, h⟩, ?_⟩
  rintro ⟨q, hq, done⟩
  exact Classical.byContradiction fun h =>
    A.miss_of_barrier hq (A.barrier_of_miss h) done

/-- Greedy terminates, including on constant decisions and empty panels. -/
theorem greedy_finishes (x : X) : A.Decided x (A.greedy A.horizon x) := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨s, _, last, cuts⟩ := A.barrier_of_miss miss
  have bound : ∀ n, n ≤ A.horizon → n ≤ s n := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      exact Nat.lt_of_le_of_lt (ih (by omega)) (cuts n hn).1
  exact Nat.not_lt_of_ge (bound _ (Nat.le_refl _)) (A.before_end last)

/-- When the cap equals the price at the first deciding position, every
successful legal policy pays exactly that price. -/
theorem exact_bill {q : Nat → X → Nat} {r : Nat} (hq : A.Legal q)
    (first : ∀ i, A.Decided x i → t ≤ i) (budget : A.cap x = A.price t)
    (done : A.Decided x (q r x)) : A.price (q r x) = A.price t := by
  exact Nat.le_antisymm (budget ▸ hq.paid r x) (A.mono (first _ done))

/-- Check a contested jump with a single completion or a capacity violation. -/
theorem blocked_iff {n : Nat} (hu : u < A.horizon) :
    ¬ A.Safe x n t (u + 1) ↔
      t + A.width n ≤ u ∨
        ∃ y, A.view t x = A.view t y ∧ A.cap y < A.price (u + 1) := by
  simp only [Safe, show u + 1 ≤ A.horizon from hu, true_and,
    Classical.not_and_iff_not_or_not, Classical.not_forall, Nat.not_le,
    Nat.lt_succ_iff, exists_prop]

/-- The allowance increases the total cap once on each world. -/
@[expose] def withExtra (e : Nat) : Audit X V D :=
  { A with cap := fun y => A.cap y + e
           cover := fun eq diff => Nat.le_trans (A.cover eq diff) (Nat.le_add_right _ _) }

/-- A deadline is impossible precisely when a chain ending before the verdict
blocks every round. Each cut either exceeds capacity or demands more than e
additional price units on one compatible world. -/
theorem price_certificate_iff (x : X) (r e : Nat) :
    (¬ ∃ q, (A.withExtra e).Legal q ∧ A.Decided x (q r x)) ↔
      ∃ s : Nat → Nat, s 0 = 0 ∧ ¬ A.Decided x (s r) ∧
        ∀ n, n < r → s n < s (n + 1) ∧
          (s n + A.width n ≤ s (n + 1) ∨
            ∃ y, A.view (s n) x = A.view (s n) y ∧
              e < A.price (s (n + 1) + 1) - A.cap y) := by
  let B := A.withExtra e
  constructor
  · intro never
    have miss : ¬ B.Decided x (B.greedy r x) :=
      fun done => never ⟨_, B.greedy_legal, done⟩
    refine ⟨fun n => B.greedy n x, rfl, miss, ?_⟩
    intro n hn
    have lt := B.before_end (x := x) (t := B.greedy (n + 1) x)
      (fun hd => miss (B.decided_mono hd (B.greedy_mono hn x)))
    obtain ⟨inc, block⟩ := B.greedy_cut miss hn
    refine ⟨inc, ?_⟩
    rcases (B.blocked_iff lt).mp block with cap | ⟨y, eq, over⟩
    · exact .inl cap
    · refine .inr ⟨y, eq, ?_⟩
      change A.cap y + e < A.price (B.greedy (n + 1) x + 1) at over
      dsimp only
      omega
  · rintro ⟨s, start, last, cuts⟩ ⟨q, legal, done⟩
    refine B.miss_of_barrier legal ⟨s, start, last, ?_⟩ done
    intro n hn
    obtain ⟨inc, blocked⟩ := cuts n hn
    refine ⟨inc, fun hs => ?_⟩
    rcases blocked with cap | ⟨y, eq, over⟩
    · exact Nat.not_succ_le_self _ (Nat.le_trans hs.2.1 cap)
    · have bill : A.price (s (n + 1) + 1) ≤ A.cap y + e := hs.2.2 y eq
      omega

end Audit
end SameVerdict
