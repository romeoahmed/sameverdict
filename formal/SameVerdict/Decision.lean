module

public import SameVerdict.Boundary

/-!
# Decisions that depend only on the multiset of answers

Use words rather than histograms to keep the purchase order visible. Symmetry
is a property of the verdict, not of the stopping time. Neither the alphabet
nor the set of verdicts needs a cardinality bound.
-/

@[expose] public section

namespace SameVerdict

abbrev Word (α : Type) (m : Nat) := {xs : List α // xs.length = m}

theorem prefix_eq {α : Type} {xs ys : List α} {i j : Nat} (le : i ≤ j)
    (h : xs.take j = ys.take j) : xs.take i = ys.take i := by
  simpa only [List.take_take, Nat.min_eq_left le] using congrArg (List.take i) h

/-- A symmetric verdict with a certified serial stopping time. Supplying the
time lets a concrete rule use its own executable test for a decisive prefix. -/
structure Decision (α V : Type) (m : Nat) where
  verdict : Word α m → V
  invariant : ∀ {x y}, x.val.Perm y.val → verdict x = verdict y
  stop : Word α m → Nat
  stop_le_iff : ∀ {x t}, stop x ≤ t ↔
    ∀ y : Word α m, x.val.take t = y.val.take t → verdict x = verdict y

namespace Decision

variable {α V : Type} {m d t j : Nat} (D : Decision α V m) {x y : Word α m}

open scoped Classical in
/-- Every symmetric function has such a stopping time. -/
noncomputable def of (f : Word α m → V)
    (symm : ∀ {x y : Word α m}, x.val.Perm y.val → f x = f y) : Decision α V m where
  verdict := f
  invariant := symm
  stop x := first m fun t => ∀ y : Word α m, x.val.take t = y.val.take t → f x = f y
  stop_le_iff := by
    intro x t
    apply first_le_iff
    · exact fun le known y eq => known y (prefix_eq le eq)
    · intro y eq
      rw [List.take_of_length_le (Nat.le_of_eq x.property),
        List.take_of_length_le (Nat.le_of_eq y.property)] at eq
      exact congrArg f (Subtype.ext eq)

theorem stop_le (x : Word α m) : D.stop x ≤ m := by
  apply D.stop_le_iff.mpr
  intro y eq
  rw [List.take_of_length_le (Nat.le_of_eq x.property),
    List.take_of_length_le (Nat.le_of_eq y.property)] at eq
  exact congrArg D.verdict (Subtype.ext eq)

/-- A prefix that contains a certificate, in any order, forces its verdict. -/
theorem certificate {rest : List α} (done : D.stop x ≤ t)
    (contains : (y.val.take j).Perm (x.val.take t ++ rest)) :
    D.stop y ≤ j ∧ D.verdict x = D.verdict y := by
  have forces (z : Word α m) (eq : y.val.take j = z.val.take j) : D.verdict x = D.verdict z := by
    have p := (contains.symm.append_right (z.val.drop j)).trans
      (List.Perm.of_eq (eq ▸ List.take_append_drop j z.val))
    rw [List.append_assoc] at p
    let w : Word α m := ⟨_, p.length_eq.trans z.property⟩
    refine (D.stop_le_iff.mp (Nat.le_refl (D.stop x)) w ?_).trans (D.invariant p)
    have len : D.stop x ≤ (x.val.take t).length := by
      rw [List.length_take, x.property]
      exact Nat.le_min.mpr ⟨done, D.stop_le x⟩
    simp only [w, List.take_append_of_le_length len, List.take_take, Nat.min_eq_left done]
  exact ⟨D.stop_le_iff.mpr fun z eq => (forces y rfl).symm.trans (forces z eq), forces y rfl⟩

theorem stop_of_perm (done : D.stop x ≤ t) (perm : (x.val.take t).Perm (y.val.take t)) :
    D.stop y ≤ t :=
  (D.certificate (rest := []) done (by simpa using perm.symm)).1

/-- An extension that settles one history still settles a longer one,
provided the same extra answers fit. This is the only exchange we need
to construct the worst path. -/
theorem extend {k : Nat} (same : x.val.take t = y.val.take t) (later : t ≤ j)
    (done : D.stop y ≤ t + k) (fit : j + k ≤ m) :
    ∃ z : Word α m, x.val.take j = z.val.take j ∧ D.stop z ≤ j + k ∧
      D.verdict y = D.verdict z := by
  let extra := (y.val.take (t + k)).drop t
  have len : extra.length = k := by
    simp only [extra, List.length_drop, List.length_take, y.property]
    omega
  let pre := x.val.take j ++ extra
  have size : pre.length = j + k := by
    simp only [pre, List.length_append, List.length_take, x.property, len]
    omega
  let z : Word α m := ⟨pre ++ x.val.drop (j + k), by
    simp only [List.length_append, size, List.length_drop, x.property]
    omega⟩
  have take : z.val.take (j + k) = pre := by
    simpa only [size] using List.take_left (l₁ := pre) (l₂ := x.val.drop (j + k))
  have eq : x.val.take t ++ extra = y.val.take (t + k) := by
    simpa only [same, List.take_take, Nat.min_eq_left (Nat.le_add_right t k)] using
      List.take_append_drop t (y.val.take (t + k))
  obtain ⟨rest, perm⟩ := ((List.take_sublist_take_left (l := x.val) later).append_right
    extra).exists_perm_append
  rw [eq] at perm
  refine ⟨z, ?_, D.certificate (rest := rest) done (by rw [take]; exact perm)⟩
  have lenX := List.length_take_of_le (show j ≤ x.val.length by rw [x.property]; omega)
  have firstPart := congrArg (List.take j) take
  simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right j k), pre,
    List.take_append_of_le_length (Nat.le_of_eq lenX.symm), Nat.min_self] using firstPart.symm

/-- Smallest certificate size across the whole panel. -/
def Minimum (d : Nat) : Prop := (∀ x, d ≤ D.stop x) ∧ ∃ x, D.stop x = d

open scoped Classical in
/-- Earliest serial stop among words agreeing with the observed prefix. -/
noncomputable def earliest (x : Word α m) (t : Nat) : Nat :=
  first m fun j => ∃ y : Word α m, x.val.take t = y.val.take t ∧ D.stop y ≤ j

theorem earliest_le_iff :
    D.earliest x t ≤ j ↔ ∃ y : Word α m, x.val.take t = y.val.take t ∧ D.stop y ≤ j := by
  classical
  apply first_le_iff
  · rintro i k le ⟨z, eq, done⟩
    exact ⟨z, eq, Nat.le_trans done le⟩
  · exact ⟨x, rfl, D.stop_le x⟩

theorem earliest_le (eq : x.val.take t = y.val.take t) : D.earliest x t ≤ D.stop y :=
  D.earliest_le_iff.mpr ⟨y, eq, Nat.le_refl _⟩

theorem earliest_attained (x : Word α m) (t : Nat) :
    ∃ y : Word α m, x.val.take t = y.val.take t ∧ D.stop y = D.earliest x t := by
  obtain ⟨y, eq, le⟩ := D.earliest_le_iff.mp (Nat.le_refl (D.earliest x t))
  exact ⟨y, eq, Nat.le_antisymm le (D.earliest_le eq)⟩

theorem minimum (x : Word α m) : D.Minimum (D.earliest x 0) := by
  obtain ⟨y, _, eq⟩ := D.earliest_attained x 0
  exact ⟨fun z => D.earliest_le (by simp), y, eq⟩

theorem open_earliest (pending : t < D.stop x) : t < D.earliest x t := by
  obtain ⟨y, eq, attain⟩ := D.earliest_attained x t
  rw [← attain]
  exact Nat.lt_of_not_ge fun done =>
    Nat.not_le.mpr pending (D.stop_of_perm done (List.Perm.of_eq eq.symm))

/-- As answers arrive, the earliest possible stop never recedes by more
than one position per answer. Thus the remaining distance never grows. -/
theorem staircase (x : Word α m) (le : t ≤ j) :
    D.earliest x t ≤ D.earliest x j ∧ D.earliest x j ≤ D.earliest x t + (j - t) := by
  obtain ⟨z, same, hit⟩ := D.earliest_attained x j
  refine ⟨hit ▸ D.earliest_le (prefix_eq le same), ?_⟩
  obtain ⟨y, eq, attain⟩ := D.earliest_attained x t
  have actual : D.earliest x j ≤ D.stop x := D.earliest_le rfl
  by_cases past : D.stop y ≤ t
  · have := D.stop_of_perm (Nat.le_refl (D.stop y)) (List.Perm.of_eq (prefix_eq past eq.symm))
    omega
  by_cases fit : j + (D.stop y - t) ≤ m
  · obtain ⟨w, agree, done, _⟩ := D.extend eq le (by omega) fit
    have := D.earliest_le agree
    omega
  · have := D.stop_le x
    omega

/-- A single word realizes all the worst checkpoints, independently of
prices and capacities. -/
def Tight (x : Word α m) (d : Nat) : Prop :=
  D.stop x = m ∧ ∀ t < m, D.earliest x t = max d (t + 1)

/-- Delete the last answer of a shortest certificate. Any completion of
the remainder with a different verdict is hard. Postponing the deleted
answer to any later position still certifies the original verdict. -/
theorem tight_word (least : D.Minimum d) (pos : 0 < d) : ∃ x, D.Tight x d := by
  obtain ⟨y, hy⟩ := least.2
  have unresolved : ¬ D.stop y ≤ d - 1 := by omega
  rw [D.stop_le_iff] at unresolved
  obtain ⟨x, eq, diff⟩ := Classical.not_forall.mp unresolved |>.imp
    fun _ h => Classical.not_imp.mp h
  have fit := D.stop_le y
  have witness (t : Nat) (lt : t < m) :
      ∃ z : Word α m, x.val.take t = z.val.take t ∧
        D.stop z ≤ max d (t + 1) ∧ D.verdict y = D.verdict z := by
    obtain ⟨z, same, done, val⟩ := D.extend (k := 1) eq.symm
      (Nat.le_max_left (d - 1) t) (by omega) (by omega)
    exact ⟨z, prefix_eq (Nat.le_max_right _ _) same, by omega, val⟩
  have pending (t : Nat) (lt : t < m) : t < D.stop x := by
    obtain ⟨z, same, _, val⟩ := witness t lt
    exact Nat.lt_of_not_ge fun done => diff (val.trans (D.stop_le_iff.mp done z same).symm)
  refine ⟨x, Nat.le_antisymm (D.stop_le x) (Nat.le_of_not_lt fun lt =>
    Nat.lt_irrefl _ (pending _ lt)), ?_⟩
  intro t lt
  obtain ⟨z, same, done, _⟩ := witness t lt
  obtain ⟨w, _, hit⟩ := D.earliest_attained x t
  exact Nat.le_antisymm (Nat.le_trans (D.earliest_le same) done)
    (Nat.max_le.mpr ⟨hit ▸ least.1 w, D.open_earliest (pending _ lt)⟩)

end Decision

/-- Fill the unread suffix while preserving the first t answers. -/
def Word.fill {α : Type} {m : Nat} (x : Word α m) (t : Nat) (y : Word α (m - t)) : Word α m :=
  ⟨x.val.take t ++ y.val, by
    rw [List.length_append, List.length_take, x.property, y.property]
    omega⟩

namespace Decision

variable {α V : Type} {m t : Nat} (D : Decision α V m) (x : Word α m)

private theorem take_fill (ht : t ≤ m) (y : Word α (m - t)) (j : Nat) :
    (x.fill t y).val.take (t + j) = x.val.take t ++ y.val.take j := by
  simp only [Word.fill, List.take_append, List.take_take, Nat.min_eq_right (Nat.le_add_right t j),
    List.length_take, x.property, Nat.min_eq_left ht, Nat.add_sub_cancel_left]

private theorem fill_prefix (ht : t ≤ m) (y : Word α (m - t)) :
    x.val.take t = (x.fill t y).val.take t := by
  simpa using (take_fill x ht y 0).symm

private theorem fill_of_prefix {z : Word α m} (eq : x.val.take t = z.val.take t) :
    ∃ y : Word α (m - t), x.fill t y = z :=
  ⟨⟨z.val.drop t, by rw [List.length_drop, z.property]⟩, Subtype.ext (by
    simp only [Word.fill, eq, List.take_append_drop])⟩

/-- Freeze an observed prefix. The remaining decision is again symmetric,
and its serial stop counts only further purchases. -/
def after (ht : t ≤ m) : Decision α V (m - t) where
  verdict y := D.verdict (x.fill t y)
  invariant p := D.invariant (p.append_left _)
  stop y := D.stop (x.fill t y) - t
  stop_le_iff := by
    intro y j
    rw [Nat.sub_le_iff_le_add', D.stop_le_iff]
    constructor
    · intro known z eq
      exact known (x.fill t z) (by rw [take_fill x ht, take_fill x ht, eq])
    · intro known z eq
      have same := (fill_prefix x ht y).trans (prefix_eq (Nat.le_add_right t j) eq)
      obtain ⟨w, rfl⟩ := fill_of_prefix x same
      rw [take_fill x ht, take_fill x ht] at eq
      exact known w (List.append_cancel_left eq)

/-- Reuse every hard-deadline theorem mid-run with the remaining gap
in place of the original minimum certificate size. -/
theorem minimum_after (ht : t ≤ m) :
    (D.after x ht).Minimum (D.earliest x t - t) := by
  refine ⟨fun y => Nat.sub_le_sub_right (D.earliest_le (fill_prefix x ht y)) t, ?_⟩
  obtain ⟨z, eq, hit⟩ := D.earliest_attained x t
  obtain ⟨y, rfl⟩ := fill_of_prefix x eq
  exact ⟨y, congrArg (· - t) hit⟩

end Decision
end SameVerdict
