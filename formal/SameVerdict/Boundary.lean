module

/-!
# A boundary in a finite increasing sequence of tests

The first true index in `[0, m)` defaults to `m`. The same search gives the
last affordable purchase by testing the price of the next unit.
-/

@[expose] public section

namespace SameVerdict

/-- Reference specification of a first crossing. -/
def first (m : Nat) (p : Nat → Prop) [DecidablePred p] : Nat :=
  (List.range m).findIdx (fun i => decide (p i))

variable {p : Nat → Prop} [DecidablePred p] {m i : Nat}

theorem lt_first_iff (mono : ∀ {a b}, a ≤ b → p a → p b) :
    i < first m p ↔ i < m ∧ ¬ p i := by
  simp only [first, List.lt_findIdx_iff, List.length_range, List.getElem_range,
    decide_eq_false_iff_not, exists_prop]
  exact and_congr_right fun _ => ⟨fun h => h _ (Nat.le_refl _),
    fun h _ le yes => h (mono le yes)⟩

theorem first_le_iff (mono : ∀ {a b}, a ≤ b → p a → p b) (last : p m) :
    first m p ≤ i ↔ p i := by
  rw [← Nat.not_lt, lt_first_iff mono]
  exact ⟨fun h => Classical.byContradiction fun no =>
    h ⟨Nat.lt_of_not_ge (fun ge => no (mono ge last)), no⟩, fun yes h => h.2 yes⟩

/-- The last index satisfying a downward-closed predicate, starting at zero. -/
def last (m : Nat) (p : Nat → Prop) [DecidablePred p] : Nat :=
  first m (fun i => ¬ p (i + 1))

theorem le_last_iff (zero : p 0) (down : ∀ {a b}, a ≤ b → p b → p a) :
    i ≤ last m p ↔ i ≤ m ∧ p i := by
  cases i with
  | zero => simp [zero]
  | succ i =>
    change i < first m (fun j => ¬ p (j + 1)) ↔ _
    rw [lt_first_iff (fun le h hp => h (down (Nat.succ_le_succ le) hp)), Decidable.not_not]
    rfl

theorem eq_of_same_bounds {i j : Nat} (h : ∀ k, k ≤ i ↔ k ≤ j) : i = j :=
  Nat.le_antisymm ((h i).mp (Nat.le_refl _)) ((h j).mpr (Nat.le_refl _))

end SameVerdict
