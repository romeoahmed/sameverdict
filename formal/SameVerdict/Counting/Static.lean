module

public import Mathlib.Data.Nat.Choose.Sum
public import SameVerdict.Counting.Orbit
public import SameVerdict.Counting.Words
public import SameVerdict.Dispatch
public import SameVerdict.Frontier

/-!
# Exact fixed-checkpoint law on the critical histogram

A decision by position t is equivalent to placing all d marks in those t
positions. Summing its distribution gives the mean serial bill and the
mean number of fixed rounds at zero allowance.
-/

@[expose] public section

namespace SameVerdict.Cutoff

open Finset Vote

variable (c : Cutoff) {m t : ℕ}

variable {x : Panel m}

/-- Mark the symbol with smaller initial quota, breaking a tie in favor of wins. -/
def mark (m : ℕ) : Vote :=
  if c.atCount m ≤ m + 1 - c.atCount m then win else loss

/-- The smaller quota is met exactly. -/
def Critical (x : Panel m) : Prop :=
  x.val.count tie = 0 ∧ x.val.count (c.mark m) = c.minimum m

/-- Marked votes still hidden after buying the first t positions. -/
def remaining (x : Panel m) (t : ℕ) := (x.val.drop t).count (c.mark m)

/-- When one sign reaches its quota exactly, the gaps count unread marks
and unread non-marks plus one. This works on either side of the cutoff. -/
theorem quota_gap {v : Vote} (side : v ≠ tie) (binary : x.val.count tie = 0)
    (exactly : x.val.count v = c.quota m v) (le : t ≤ m) :
    let marks := (x.val.drop t).count v
    c.gap (x.val.take t) (m - t) = min marks (m - t + 1 - marks) ∧
      (c.stop x ≤ t ↔ marks = 0) := by
  intro marks
  rw [stop_le_iff, known_iff, gap_eq]
  have ties := (List.take_sublist t x.val).count_le tie
  have sum := Vote.counts (x.val.take t)
  have rest := List.count_le_length (l := x.val.drop t) (a := v)
  rw [List.length_drop, x.property] at rest
  have eq := congrArg (List.count v) (List.take_append_drop t x.val)
  rw [List.count_append, exactly] at eq
  simp only [marks, List.length_take, x.property, Nat.min_eq_left le, Nat.add_sub_of_le le,
    show (x.val.take t).count tie = 0 by omega, Nat.sub_zero] at sum ⊢
  cases v with
  | tie => contradiction
  | _ => simp [quota] at eq; omega

theorem critical_gap (h : c.Critical x) (le : t ≤ m) :
    c.gap (x.val.take t) (m - t) ≤ c.remaining x t ∧
    (c.stop x ≤ t ↔ c.remaining x t = 0) := by
  have side : c.mark m ≠ tie := by unfold mark; split <;> decide
  have quota : c.minimum m = c.quota m (c.mark m) := by
    rw [minimum_eq, mark]
    split <;> simp [Cutoff.quota] <;> omega
  obtain ⟨gap, stop⟩ := c.quota_gap side h.1 (h.2.trans quota) le
  exact ⟨gap.le.trans (min_le_left ..), stop⟩

open scoped Classical in
/-- Uniform order of the critical binary histogram. -/
noncomputable def criticalSet (c : Cutoff) (m : ℕ) : Finset (Panel m) :=
  {x ∈ panels m | c.Critical x}

@[simp] theorem mem_criticalSet (x : Panel m) : x ∈ c.criticalSet m ↔ c.Critical x := by
  simp [criticalSet]

theorem critical_closed (m : ℕ) : PermutationClosed (c.criticalSet m) := by
  intro x hx y perm
  simpa only [mem_criticalSet, Critical, perm.count_eq] using hx

private def other (m : ℕ) := if c.mark m = win then loss else win

private theorem suffix {x : Panel m} (h : c.Critical x) (le : t ≤ m)
    (done : c.stop x ≤ t) : x.val.drop t = List.replicate (m - t) (c.other m) := by
  have unmarked := (c.critical_gap h le).2.mp done
  rw [remaining, List.count_eq_zero] at unmarked
  have noTie := List.count_eq_zero.mp h.1
  refine List.eq_replicate_iff.mpr ⟨by simp [x.property], ?_⟩
  intro v hv
  have ne : v ≠ tie := fun eq => noTie (eq ▸ List.mem_of_mem_drop hv)
  have diff : v ≠ c.mark m := fun eq => unmarked (eq ▸ hv)
  unfold other mark at *
  cases v <;> split_ifs at * <;> simp_all

/-- Exact CDF as a count. No division is needed at an empty panel. -/
theorem stop_card (le : t ≤ m) :
    #{x ∈ c.criticalSet m | c.stop x ≤ t} = t.choose (c.minimum m) := by
  have mark : c.mark m ≠ tie := by unfold Cutoff.mark; split <;> decide
  rw [← Words.marked_words mark]
  refine card_bij (fun x _ => x.val.take t) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h, done⟩ := mem_filter.mp hx
    have crit := (c.mem_criticalSet x).mp h
    have empty := (c.critical_gap crit le).2.mp done
    have add (v : Vote) := congrArg (List.count v) (List.take_append_drop t x.val)
    simp only [List.count_append] at add
    have := add (c.mark m)
    have := add tie
    unfold remaining at empty
    exact mem_filter.mpr ⟨mem_words.mpr (by simp [x.property, le]),
      by have := crit.2; omega, by have := crit.1; omega⟩
  · intro x hx y hy eq
    simp only [mem_filter, mem_criticalSet] at hx hy
    apply Subtype.ext
    rw [← List.take_append_drop t x.val, ← List.take_append_drop t y.val, eq,
      c.suffix hx.1 le hx.2, c.suffix hy.1 le hy.2]
  · intro xs hx
    obtain ⟨len, w, z⟩ := by simpa only [mem_filter, mem_words] using hx
    let y : Panel m := ⟨xs ++ List.replicate (m - t) (c.other m), by simp [len, le]⟩
    have hv : c.other m ≠ c.mark m := by unfold other; split <;> grind
    have ht : c.other m ≠ tie := by unfold other; split <;> decide
    have crit : c.Critical y := by simp [Critical, y, List.count_replicate, ht, hv, w, z]
    refine ⟨y, mem_filter.mpr ⟨(c.mem_criticalSet y).mpr crit, (c.critical_gap crit le).2.mpr ?_⟩,
      ?_⟩
    · simp only [remaining, y, ← len, List.drop_left]
      simp [List.count_replicate, hv]
    · simp only [y, ← len, List.take_left]

theorem critical_card (m : ℕ) : #(c.criticalSet m) = m.choose (c.minimum m) := by
  simpa [c.stop_le] using c.stop_card (Nat.le_refl m)

theorem critical_nonempty (m : ℕ) : (c.criticalSet m).Nonempty := by
  rw [← Finset.card_pos, critical_card]
  exact Nat.choose_pos (c.minimum_le_size m)

theorem fixed_iff (S : Schedule) (x : Panel m) (e r : ℕ) :
    (∃ q, (c.audit S m e).blind.restricted.Legal q ∧ c.stop x ≤ q r x) ↔
      c.stop x ≤ S.checkpoint m (c.minimum m) e r :=
  (c.decision m).fixed_iff S (c.isMinimum m) x e r

open scoped Classical in
/-- Exact number of placements on which a fixed schedule can meet r rounds. -/
theorem fixed_card (S : Schedule) (m e r : ℕ) :
    #{x ∈ c.criticalSet m | ∃ q, (c.audit S m e).blind.restricted.Legal q ∧ c.stop x ≤ q r x} =
      (S.checkpoint m (c.minimum m) e r).choose (c.minimum m) := by
  simp only [c.fixed_iff]
  exact c.stop_card (S.checkpoint_le r)

/-- Thus the optimal fixed round count is ⌈(T−d+1)/(e+1)⌉ on *every* word. -/
theorem unit_fixed_iff (pos : 0 < c.minimum m) (x : Panel m) (e r : ℕ) :
    (∃ q, (c.audit (Schedule.unit m) m e).blind.restricted.Legal q ∧ c.stop x ≤ q r x) ↔
      c.stop x - c.minimum m + 1 ≤ r * (e + 1) := by
  rw [fixed_iff]
  have init := c.minimum_le x
  rw [Schedule.unit_reaches pos init (c.stop_le x)]
  omega

/-- The mean serial stopping position is d(m+1)/(d+1). -/
theorem serial_mean (m : ℕ) :
    (c.minimum m + 1) * ∑ x ∈ c.criticalSet m, c.stop x =
      #(c.criticalSet m) * (c.minimum m * (m + 1)) := by
  let d := c.minimum m
  have count (x : Panel m) :
      ∑ i ∈ Icc d m, (if c.stop x ≤ i then 1 else 0) = m + 1 - c.stop x := by
    have eq : {i ∈ Icc d m | c.stop x ≤ i} = Icc (c.stop x) m := by
      ext i
      have le : d ≤ c.stop x := c.minimum_le x
      simp only [mem_filter, mem_Icc]
      omega
    rw [← card_filter, eq, Nat.card_Icc]
  have total : ∑ x ∈ c.criticalSet m, (m + 1 - c.stop x) = (m + 1).choose (d + 1) := by
    simp only [← count]
    rw [sum_comm, ← Nat.sum_Icc_choose]
    apply sum_congr rfl
    intro i hi
    rw [← card_filter, c.stop_card (mem_Icc.mp hi).2]
  have add : (∑ x ∈ c.criticalSet m, c.stop x) + (m + 1).choose (d + 1) =
      #(c.criticalSet m) * (m + 1) := by
    rw [← total, ← sum_add_distrib]
    have eq (x : Panel m) : c.stop x + (m + 1 - c.stop x) = m + 1 :=
      Nat.add_sub_of_le ((c.stop_le x).trans (Nat.le_succ _))
    exact sum_const_nat fun x _ => eq x
  rw [critical_card] at add ⊢
  unfold d at add
  linarith only [Nat.add_one_mul_choose_eq m (c.minimum m),
    congrArg ((c.minimum m + 1) * ·) add]

/-- Average fixed rounds at zero allowance, with denominators cleared. -/
theorem fixed_mean (pos : 0 < c.minimum m) :
    (c.minimum m + 1) * ∑ x ∈ c.criticalSet m, (c.stop x - c.minimum m + 1) =
      #(c.criticalSet m) * (c.minimum m * (m + 1 - c.minimum m) + 1) := by
  have eq : (∑ x ∈ c.criticalSet m, (c.stop x - c.minimum m + 1)) +
      #(c.criticalSet m) * (c.minimum m - 1) = ∑ x ∈ c.criticalSet m, c.stop x := by
    rw [← sum_const_nat (s := c.criticalSet m) (f := fun _ => c.minimum m - 1)
      (fun _ _ => rfl), ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := c.minimum_le x
    omega
  have fit := c.minimum_le_size m
  have serial := c.serial_mean m
  rw [← eq] at serial
  have a : c.minimum m - 1 + 1 = c.minimum m := by omega
  have b : m + 1 - c.minimum m + c.minimum m = m + 1 := by omega
  linarith only [serial, congrArg ((c.minimum m + 1) * #(c.criticalSet m) * ·) a,
    congrArg (#(c.criticalSet m) * c.minimum m * ·) b]

end SameVerdict.Cutoff
