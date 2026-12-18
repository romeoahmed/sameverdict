module

public import SameVerdict.Boundary

/-!
# Decisions that depend only on the multiset of answers

A word records answers in the order they arrive. Permuting a word preserves
its verdict but may change its serial stop. Only the word length must be finite.

The key construction is `pivotal_path`. One completion needs every answer.
Changing a single letter in that completion realizes any attainable stop.
The same construction drives both the deadline and the ID selection proofs.
-/

@[expose] public section

namespace SameVerdict

/-- A response sequence of length m. Its order records which answers arrive first. -/
abbrev Word (α : Type) (m : Nat) := {xs : List α // xs.length = m}

namespace Word

variable {α : Type} {m : Nat}

/-- The answer at a zero-based position in the word. -/
def read (x : Word α m) (i : Fin m) : α := x.val[i.val]'(by rw [x.property]; exact i.isLt)

/-- Replace one answer without changing any positions. -/
def write (x : Word α m) (i : Fin m) (a : α) : Word α m :=
  ⟨x.val.set i.val a, by simp [x.property]⟩

theorem take_succ (x : Word α m) (i : Fin m) :
    x.val.take (i.val + 1) = x.val.take i ++ [x.read i] :=
  List.take_succ_eq_append_getElem (by rw [x.property]; exact i.isLt)

theorem take_write (x : Word α m) (i : Fin m) (a : α) {t : Nat} (le : t ≤ i.val) :
    (x.write i a).val.take t = x.val.take t :=
  List.take_set_of_le le

theorem take_write_succ (x : Word α m) (i : Fin m) (a : α) :
    (x.write i a).val.take (i.val + 1) = x.val.take i ++ [a] := by
  rw [take_succ, take_write _ _ _ (Nat.le_refl _)]
  simp only [read, write, List.getElem_set_self]

theorem eq_of_take {x y : Word α m}
    (eq : x.val.take m = y.val.take m) : x = y := by
  rw [List.take_of_length_le (Nat.le_of_eq x.property),
    List.take_of_length_le (Nat.le_of_eq y.property)] at eq
  exact Subtype.ext eq

variable {t : Nat} (x : Word α m)

/-- Fill the unread suffix while preserving the first t answers. -/
def fill (t : Nat) (y : Word α (m - t)) : Word α m :=
  ⟨x.val.take t ++ y.val, by
    rw [List.length_append, List.length_take, x.property, y.property]
    omega⟩

theorem take_fill (y : Word α (m - t)) (j : Nat) :
    (x.fill t y).val.take (t + j) = x.val.take t ++ y.val.take j := by
  rw [fill, List.take_append, List.take_take, Nat.min_eq_right (Nat.le_add_right t j),
    List.length_take, x.property]
  by_cases ht : t ≤ m
  · rw [Nat.min_eq_left ht, Nat.add_sub_cancel_left]
  · have empty := List.length_eq_zero_iff.mp (y.property.trans (Nat.sub_eq_zero_of_le (by omega)))
    simp [empty]

theorem fill_prefix (y : Word α (m - t)) : x.val.take t = (x.fill t y).val.take t := by
  simpa using (x.take_fill y 0).symm

theorem fill_of_prefix {z : Word α m} (eq : x.val.take t = z.val.take t) :
    ∃ y : Word α (m - t), x.fill t y = z :=
  ⟨⟨z.val.drop t, by rw [List.length_drop, z.property]⟩, Subtype.ext (by
    simp only [fill, eq, List.take_append_drop])⟩

end Word

theorem prefix_eq {α : Type} {xs ys : List α} {i j : Nat} (le : i ≤ j)
    (h : xs.take j = ys.take j) : xs.take i = ys.take i := by
  simpa only [List.take_take, Nat.min_eq_left le] using congrArg (List.take i) h

/-- A symmetric verdict with a certified serial stopping time. Supplying the
time lets a concrete rule use its own executable test for a decisive prefix. -/
structure Decision (α V : Type) (m : Nat) where
  /-- Outcome of applying the rule to the full sequence. -/
  verdict : Word α m → V
  invariant : ∀ {x y}, x.val.Perm y.val → verdict x = verdict y
  /-- Length of the shortest prefix that determines the outcome. -/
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
    · exact fun _ eq => congrArg f (Word.eq_of_take eq)

/-- The verdict determines its first decisive prefix uniquely. -/
theorem ext {D E : Decision α V m} (same : ∀ x, D.verdict x = E.verdict x) : D = E := by
  have stops : D.stop = E.stop := by
    funext x
    have eq (t : Nat) : D.stop x ≤ t ↔ E.stop x ≤ t := by
      simp only [D.stop_le_iff, E.stop_le_iff, same]
    exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))
  cases D
  cases E
  rw [Decision.mk.injEq]
  exact ⟨funext same, stops⟩

theorem stop_le (x : Word α m) : D.stop x ≤ m :=
  D.stop_le_iff.mpr fun _ eq => congrArg D.verdict (Word.eq_of_take eq)

/-- A prefix is open exactly when a compatible completion changes the verdict. -/
theorem lt_stop_iff :
    t < D.stop x ↔
      ∃ y : Word α m, x.val.take t = y.val.take t ∧ D.verdict x ≠ D.verdict y := by
  rw [← Nat.not_le, D.stop_le_iff, Classical.not_forall]
  simp only [Classical.not_imp, ne_eq]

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

private theorem of_sublist (done : D.stop x ≤ t)
    (sub : (x.val.take t).Sublist (y.val.take j)) :
    D.stop y ≤ j ∧ D.verdict x = D.verdict y := by
  obtain ⟨rest, perm⟩ := sub.exists_perm_append
  exact D.certificate (rest := rest) done perm

/-- A deciding extension works after any history containing the original
observations, provided the extension still fits. -/
theorem extend_of_sublist {k : Nat} (later : t ≤ j)
    (sub : (y.val.take t).Sublist (x.val.take j))
    (done : D.stop y ≤ t + k) (fit : j + k ≤ m) :
    ∃ z : Word α m, x.val.take j = z.val.take j ∧ D.stop z ≤ j + k ∧
      D.verdict y = D.verdict z := by
  let extra := (y.val.drop t).take k
  have len : extra.length = k := List.length_take_of_le (by
    rw [List.length_drop, y.property]; omega)
  let suffix : Word α (m - j) := ⟨extra ++ x.val.drop (j + k), by
    rw [List.length_append, len, List.length_drop, x.property]; omega⟩
  refine ⟨x.fill j suffix, x.fill_prefix _, D.of_sublist done ?_⟩
  have head : suffix.val.take k = extra := List.take_left' len
  rw [List.take_add, x.take_fill, head]
  exact sub.append_right extra

theorem extend {k : Nat} (same : x.val.take t = y.val.take t) (later : t ≤ j)
    (done : D.stop y ≤ t + k) (fit : j + k ≤ m) :
    ∃ z : Word α m, x.val.take j = z.val.take j ∧ D.stop z ≤ j + k ∧
      D.verdict y = D.verdict z :=
  D.extend_of_sublist later (by rw [← same]; exact List.take_sublist_take_left later) done fit

/-- The shortest possible deciding prefix has length `d`, attained on some word. -/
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

/-- Once the outcome is forced, every completion has the same serial stop. -/
theorem earliest_of_done (done : D.stop x ≤ t) : D.earliest x t = D.stop x := by
  obtain ⟨y, eq, hit⟩ := D.earliest_attained x t
  have le : D.earliest x t ≤ D.stop x := D.earliest_le rfl
  rw [← hit] at le ⊢
  exact Nat.le_antisymm le (D.stop_of_perm (Nat.le_refl (D.stop y))
    (List.Perm.of_eq (prefix_eq (Nat.le_trans le done) eq.symm)))

/-- On open histories, adding observations cannot increase the number
of additional answers needed for the earliest possible decision. -/
theorem earliest_of_sublist (pending : t < D.stop x)
    (sub : (x.val.take t).Sublist (y.val.take j)) :
    D.earliest y j ≤ D.earliest x t + (j - t) := by
  obtain ⟨z, eq, attain⟩ := D.earliest_attained x t
  have := D.open_earliest pending
  by_cases fit : j + (D.stop z - t) ≤ m
  · rw [eq] at sub
    have len := sub.length_le
    rw [List.length_take, List.length_take, z.property, y.property] at len
    have := D.stop_le x
    obtain ⟨w, agree, done, _⟩ := D.extend_of_sublist (by omega) sub (by omega) fit
    have := D.earliest_le agree
    omega
  · have actual : D.earliest y j ≤ D.stop y := D.earliest_le rfl
    have := D.stop_le y
    omega

/-- One more answer moves the earliest possible stop forward by zero or one
position. A deciding extension of the shorter history still works if it fits. -/
theorem staircase (x : Word α m) (le : t ≤ j) :
    D.earliest x t ≤ D.earliest x j ∧ D.earliest x j ≤ D.earliest x t + (j - t) := by
  obtain ⟨z, same, hit⟩ := D.earliest_attained x j
  refine ⟨hit ▸ D.earliest_le (prefix_eq le same), ?_⟩
  by_cases past : D.stop x ≤ t
  · rw [D.earliest_of_done past]
    exact Nat.le_trans (D.earliest_le rfl) (Nat.le_add_right _ _)
  · exact D.earliest_of_sublist (Nat.lt_of_not_ge past) (List.take_sublist_take_left le)

/-- A word that stays open to the end while each proper prefix admits
the earliest stop compatible with the global minimum `d`. -/
def Tight (x : Word α m) (d : Nat) : Prop :=
  D.stop x = m ∧ ∀ t < m, D.earliest x t = max d (t + 1)

/-- Fix an open history. One completion `z` needs the whole panel, yet the
same letter `a` can force the same alternative verdict `v` at any attainable
stop. Position `i` is zero-based, so the edited word stops after `i.val + 1`
answers. The letter is the last answer of a shortest deciding extension. -/
theorem pivotal_path (pending : t < D.stop x) :
    ∃ (z : Word α m) (a : α) (v : V), x.val.take t = z.val.take t ∧
      D.stop z = m ∧ D.verdict z ≠ v ∧
      ∀ i : Fin m, D.earliest x t ≤ i.val + 1 →
        D.stop (z.write i a) = i.val + 1 ∧ D.verdict (z.write i a) = v := by
  obtain ⟨y, obs, hit⟩ := D.earliest_attained x t
  have openX := D.open_earliest pending
  have fit := D.stop_le y
  let j : Fin m := ⟨D.earliest x t - 1, by omega⟩
  have key : j.val + 1 = D.earliest x t := by dsimp [j]; omega
  obtain ⟨z, pre, diff⟩ := D.lt_stop_iff.mp (show j.val < D.stop y by omega)
  let a := y.read j
  -- Writing a at any later position restores the same certificate.
  have restore (i : Fin m) (le : D.earliest x t ≤ i.val + 1) :
      D.stop (z.write i a) = i.val + 1 ∧ D.verdict (z.write i a) = D.verdict y := by
    have sub : (y.val.take (j.val + 1)).Sublist ((z.write i a).val.take (i.val + 1)) := by
      rw [y.take_succ, pre, z.take_write_succ]
      exact (List.take_sublist_take_left (by omega)).append_right [a]
    obtain ⟨done, val⟩ := D.of_sublist (by omega) sub
    have late : i.val < D.stop (z.write i a) :=
      D.lt_stop_iff.mpr ⟨z, z.take_write i a (Nat.le_refl _), fun h => diff (val.trans h)⟩
    exact ⟨Nat.le_antisymm done late, val.symm⟩
  refine ⟨z, a, D.verdict y, obs.trans (prefix_eq (by omega) pre), ?_, Ne.symm diff, restore⟩
  -- In particular, changing the final letter changes the verdict.
  let i : Fin m := ⟨m - 1, by omega⟩
  have val := (restore i (by dsimp [i]; omega)).2
  have late : i.val < D.stop z :=
    D.lt_stop_iff.mpr ⟨z.write i a, (z.take_write i a (Nat.le_refl _)).symm,
      fun h => diff (h.trans val).symm⟩
  exact Nat.le_antisymm (D.stop_le z) (by dsimp [i] at late; omega)

/-- At any later open prefix of length `j`, the stop is bounded below by
both the original earliest stop and `j + 1`. One completion attains their
maximum as its earliest possible stop at every such prefix. -/
theorem tight_completion (pending : t < D.stop x) :
    ∃ z : Word α m, x.val.take t = z.val.take t ∧ D.stop z = m ∧
      ∀ j, t ≤ j → j < m → D.earliest z j = max (D.earliest x t) (j + 1) := by
  obtain ⟨z, a, _, same, last, _, restore⟩ := D.pivotal_path pending
  refine ⟨z, same, last, fun j later lt => Nat.le_antisymm ?_ ?_⟩
  · have fit := Nat.le_trans (D.earliest_le (x := x) (t := t) rfl) (D.stop_le x)
    let i : Fin m := ⟨max (D.earliest x t) (j + 1) - 1, by omega⟩
    have eq : i.val + 1 = max (D.earliest x t) (j + 1) := by dsimp [i]; omega
    have stop := (restore i (by omega)).1.trans eq
    exact stop ▸ D.earliest_le (z.take_write i a (by omega : j ≤ i.val)).symm
  · obtain ⟨w, eq, attain⟩ := D.earliest_attained z j
    exact Nat.max_le.mpr ⟨attain ▸ D.earliest_le (same.trans (prefix_eq later eq)),
      D.open_earliest (by rwa [last])⟩

/-- The possible serial stops after an open history form the full integer
interval from the earliest compatible stop through the panel size. -/
theorem attainable_iff (pending : t < D.stop x) :
    (∃ y : Word α m, x.val.take t = y.val.take t ∧ D.stop y = j) ↔
      D.earliest x t ≤ j ∧ j ≤ m := by
  constructor
  · rintro ⟨y, same, rfl⟩
    exact ⟨D.earliest_le same, D.stop_le y⟩
  · rintro ⟨le, fit⟩
    have openX := D.open_earliest pending
    obtain ⟨z, same, _, hard⟩ := D.tight_completion pending
    obtain ⟨y, pre, hit⟩ := D.earliest_attained z (j - 1)
    rw [hard _ (by omega) (by omega)] at hit
    exact ⟨y, same.trans (prefix_eq (by omega) pre), by omega⟩

theorem tight_word (least : D.Minimum d) (pos : 0 < d) : ∃ x, D.Tight x d := by
  obtain ⟨y, hit⟩ := least.2
  obtain ⟨x, _, last, hard⟩ := D.tight_completion (x := y) (t := 0) (hit ▸ pos)
  obtain ⟨w, attain⟩ := (D.minimum y).2
  have eq : D.earliest y 0 = d := Nat.le_antisymm (hit ▸ (D.minimum y).1 y) (attain ▸ least.1 w)
  exact ⟨x, last, fun t lt => eq ▸ hard t (Nat.zero_le t) lt⟩

/-- Freeze an observed prefix. The remaining decision is again symmetric,
and its serial stop counts only further purchases. -/
def after (x : Word α m) (t : Nat) : Decision α V (m - t) where
  verdict y := D.verdict (x.fill t y)
  invariant p := D.invariant (p.append_left _)
  stop y := D.stop (x.fill t y) - t
  stop_le_iff := by
    intro y j
    rw [Nat.sub_le_iff_le_add', D.stop_le_iff]
    constructor
    · intro known z eq
      exact known (x.fill t z) (by rw [x.take_fill, x.take_fill, eq])
    · intro known z eq
      have same := (x.fill_prefix y).trans (prefix_eq (Nat.le_add_right t j) eq)
      obtain ⟨w, rfl⟩ := x.fill_of_prefix same
      rw [x.take_fill, x.take_fill] at eq
      exact known w (List.append_cancel_left eq)

/-- Reuse every hard-deadline theorem mid-run with the remaining gap
in place of the original minimum certificate size. -/
theorem minimum_after (x : Word α m) (t : Nat) :
    (D.after x t).Minimum (D.earliest x t - t) := by
  refine ⟨fun y => Nat.sub_le_sub_right (D.earliest_le (x.fill_prefix y)) t, ?_⟩
  obtain ⟨z, eq, hit⟩ := D.earliest_attained x t
  obtain ⟨y, rfl⟩ := x.fill_of_prefix eq
  exact ⟨y, congrArg (· - t) hit⟩

end Decision
end SameVerdict
