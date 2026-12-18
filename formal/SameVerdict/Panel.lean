module

public import SameVerdict.Cutoff
public import SameVerdict.Decision

/-!
# From ordered observations to the first decisive prefix

Every word of length m is possible. A verdict is known when it is unchanged
by replacing the entire unread suffix. Both extreme suffixes are attainable.
-/

@[expose] public section

namespace SameVerdict

/-- The three possible contributions of a label to the comparison. -/
inductive Vote where
  | win | tie | loss
  deriving DecidableEq, Repr

open Vote

/-- A fixed number of ordered votes, including any ties. -/
abbrev Panel (m : Nat) := Word Vote m

theorem Vote.counts (xs : List Vote) :
    xs.count win + xs.count loss + xs.count tie = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih => cases v <;> simp <;> omega

namespace Cutoff

variable (c : Cutoff) {m n k t : Nat} {xs : List Vote} {x y : Panel m}

/-- Marks needed to decide on the chosen side. -/
def quota (m : Nat) (v : Vote) : Nat :=
  if v = win then c.atCount m else m + 1 - c.atCount m

/-- Full-panel decision. -/
def approve (xs : List Vote) : Bool :=
  decide (c.atCount (xs.count win + xs.count loss) ≤ xs.count win)

theorem threshold_approve (q : Nat) (xs : List Vote) :
    (threshold q).approve xs = true ↔ q ≤ xs.count win := by
  rw [approve, decide_eq_true_eq]
  simp only [threshold]
  omega

/-- The smaller of the two gaps after xs, with n answers still unread. -/
def gap (xs : List Vote) (n : Nat) : Nat :=
  c.distance (xs.count win) (xs.count loss) n

theorem gap_eq (xs : List Vote) (n : Nat) :
    let h := xs.length + n - xs.count tie
    c.gap xs n = min (c.atCount h - xs.count win) (h + 1 - c.atCount h - xs.count loss) := by
  have := Vote.counts xs
  simp only [gap, distance, show xs.length + n - xs.count tie =
    xs.count win + xs.count loss + n by omega]
  omega

theorem gap_zero_iff :
    c.gap xs n = 0 ↔ c.Wins (xs.count win) (xs.count loss) n ∨
      c.Loses (xs.count win) (xs.count loss) n := by
  simp only [gap, distance, wins_iff, loses_iff]
  omega

theorem approve_append (ys : List Vote) :
    c.approve (xs ++ ys) = true ↔
      c.atCount (xs.count win + xs.count loss + ys.count win + ys.count loss) ≤
        xs.count win + ys.count win := by
  simp only [approve, List.count_append, decide_eq_true_eq]
  rw [← Nat.add_assoc, Nat.add_right_comm (xs.count win) (ys.count win) (xs.count loss)]

/-- A positive or negative answer is forced exactly when all concrete suffixes
of the given length yield that answer. -/
theorem wins_iff_suffix :
    c.Wins (xs.count win) (xs.count loss) n ↔
      ∀ ys : List Vote, ys.length = n → c.approve (xs ++ ys) = true := by
  constructor
  · intro h ys len
    have := Vote.counts ys
    exact (c.approve_append ys).mpr (h _ _ (by omega))
  · intro h
    have hw := (c.approve_append _).mp (h (List.replicate n loss) (by simp))
    rw [wins_iff]
    simpa [List.count_replicate] using hw

theorem loses_iff_suffix :
    c.Loses (xs.count win) (xs.count loss) n ↔
      ∀ ys : List Vote, ys.length = n → c.approve (xs ++ ys) = false := by
  simp only [← Bool.not_eq_true, approve_append, Nat.not_le]
  constructor
  · intro h ys len
    have := Vote.counts ys
    exact h _ _ (by omega)
  · intro h
    rw [loses_iff]
    simpa [List.count_replicate] using h (List.replicate n win) (by simp)

/-- The gap is a minimum over actual extensions, including mixed signs and ties. -/
theorem gap_le_iff :
    c.gap xs n ≤ k ↔ ∃ ys : List Vote, ys.length ≤ k ∧ ys.length ≤ n ∧
      c.gap (xs ++ ys) (n - ys.length) = 0 := by
  rw [gap, ← canForce_iff]
  simp only [gap_zero_iff, List.count_append]
  constructor
  · rintro ⟨s, w, l, hs, hn, fit, forced⟩
    let ys := List.replicate w win ++ List.replicate l loss ++ List.replicate (s - w - l) tie
    have len : ys.length = s := by simp [ys]; omega
    refine ⟨ys, len ▸ hs, len ▸ hn, ?_⟩
    rw [len]
    simpa [ys, List.count_replicate] using forced
  · rintro ⟨ys, hk, hn, forced⟩
    have := Vote.counts ys
    exact ⟨_, _, _, hk, hn, by omega, forced⟩

/-- The ordered prefix seen so far forces the full-panel verdict. -/
def Known (x : Panel m) (t : Nat) : Prop :=
  ∀ y : Panel m, x.val.take t = y.val.take t → c.approve x.val = c.approve y.val

theorem known_mono {i j : Nat} (le : i ≤ j) (h : c.Known x i) : c.Known x j :=
  fun y he => h y (prefix_eq le he)

theorem known_iff :
    c.Known x t ↔ c.gap (x.val.take t) (m - t) = 0 := by
  rw [gap_zero_iff, wins_iff_suffix, loses_iff_suffix]
  constructor
  · intro h
    have forced (u : List Vote) (hu : u.length = m - t) :
        c.approve (x.val.take t ++ u) = c.approve x.val := by
      exact (h _ (Word.fill_prefix x (t := t) ⟨u, hu⟩)).symm
    cases hv : c.approve x.val with
    | true => exact .inl fun u hu => (forced u hu).trans hv
    | false => exact .inr fun u hu => (forced u hu).trans hv
  · have recover {v : Bool}
        (h : ∀ u : List Vote, u.length = m - t → c.approve (x.val.take t ++ u) = v)
        (y : Panel m) (eq : x.val.take t = y.val.take t) : c.approve y.val = v := by
      obtain ⟨u, rfl⟩ := Word.fill_of_prefix x eq
      exact h u.val u.property
    rintro (h | h) y eq <;> exact (recover h x rfl).trans (recover h y eq).symm

/-- The first serial decision, including a possible decision at zero. -/
def stop (x : Panel m) : Nat :=
  first m fun i => c.gap (x.val.take i) (m - i) = 0

theorem stop_le_iff : c.stop x ≤ t ↔ c.Known x t := by
  rw [stop, first_le_iff, ← known_iff]
  · intro i j le
    rw [← known_iff, ← known_iff]
    exact c.known_mono le
  · simp [gap, distance]
    omega

/-- The two-gap test implements the serial stop of a symmetric decision. -/
def decision (m : Nat) : Decision Vote Bool m where
  verdict x := c.approve x.val
  invariant perm := by simp only [approve, perm.count_eq]
  stop := c.stop
  stop_le_iff := c.stop_le_iff

/-- Freezing any prefix yields exactly the abstract decision on the unread suffix. -/
theorem given_decision (x : Panel m) (t : Nat) :
    let xs := x.val.take t
    (c.given (xs.count win) (xs.count loss)).decision (m - t) = (c.decision m).after x t := by
  apply Decision.ext
  intro y
  rw [Bool.eq_iff_iff]
  simp only [decision, Decision.after, Word.fill, approve, decide_eq_true_eq,
    given, List.count_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  omega

theorem stop_le (x : Panel m) : c.stop x ≤ m := (c.decision m).stop_le x

theorem gap_le_unread (xs : List Vote) (n : Nat) : c.gap xs n ≤ n := by
  simp only [gap, distance]
  omega

/-- Serial decision times depend only on the prefix through a decision. -/
theorem known_congr (eq : x.val.take t = y.val.take t) :
    c.Known x t ↔ c.Known y t := by
  rw [known_iff, known_iff, eq]

/-- No still-compatible run can finish sooner than the gap predicts. -/
theorem earliest_le (pending : t < c.stop x) (eq : x.val.take t = y.val.take t) :
    t + c.gap (x.val.take t) (m - t) ≤ c.stop y := by
  have ty : t < c.stop y := by
    rw [← Nat.not_le, stop_le_iff, ← c.known_congr eq, ← stop_le_iff]
    omega
  let s := c.stop y
  let u := (y.val.take s).drop t
  have len : u.length = s - t := by
    simp only [u, s, List.length_drop, List.length_take, y.property, Nat.min_eq_left (c.stop_le y)]
  have split : x.val.take t ++ u = y.val.take s := by
    have st : t ≤ s := Nat.le_of_lt ty
    simpa only [List.take_take, Nat.min_eq_left st, eq] using
      List.take_append_drop t (y.val.take s)
  have limit : t ≤ s ∧ s ≤ m := ⟨Nat.le_of_lt ty, c.stop_le y⟩
  have gap : c.gap (x.val.take t) (m - t) ≤ s - t := by
    rw [gap_le_iff]
    refine ⟨u, by omega, by omega, ?_⟩
    rw [split, len, show m - t - (s - t) = m - s by omega, ← known_iff, ← stop_le_iff]
    exact Nat.le_refl _
  omega

/-- A stronger witness for arbitrary-ID buyers. Fill the unread suffix with
one extreme sign. Even the *least* favorable permutation of that word is
decided by the earliest still possible stopping position. -/
theorem universal_exit (pending : t < c.stop x) :
    ∃ y : Panel m, x.val.take t = y.val.take t ∧
      ∀ z : Panel m, z.val.Perm y.val →
        c.stop z ≤ t + c.gap (x.val.take t) (m - t) := by
  let xs := x.val.take t
  let u := t + c.gap xs (m - t)
  have le := Nat.le_trans (Nat.le_of_lt pending) (c.stop_le x)
  have len : xs.length = t := by simp [xs, x.property, le]
  have fit : u ≤ m := by
    have := c.gap_le_unread xs (m - t)
    omega
  let q := c.atCount (m - xs.count tie)
  let v := if q - xs.count win ≤ m - xs.count tie + 1 - q - xs.count loss then win else loss
  let y := Word.fill x t ⟨List.replicate (m - t) v, List.length_replicate⟩
  refine ⟨y, Word.fill_prefix x _, fun z perm => ?_⟩
  let zs := z.val.take u
  have length : zs.length = u := by simp [zs, z.property, fit]
  have counts (w : Vote) (neq : v ≠ w) : zs.count w ≤ xs.count w := by
    have cnt := (List.take_sublist u z.val).count_le w
    rw [perm.count_eq w] at cnt
    simpa [y, Word.fill, xs, List.count_replicate, neq] using cnt
  have ties := counts tie (by unfold v; split <;> decide)
  have slope := c.bounds (show m - xs.count tie ≤ m - zs.count tie by omega)
  have sum := Vote.counts xs
  have sum' := Vote.counts zs
  have dist : u = t + min (q - xs.count win) (m - xs.count tie + 1 - q - xs.count loss) := by
    simp only [u, gap_eq, len, Nat.add_sub_of_le le, q]
  change c.stop z ≤ u
  rw [stop_le_iff, known_iff, gap_eq]
  change min (c.atCount (zs.length + (m - u) - zs.count tie) - zs.count win)
    (zs.length + (m - u) - zs.count tie + 1 -
      c.atCount (zs.length + (m - u) - zs.count tie) - zs.count loss) = 0
  rw [length, Nat.add_sub_of_le fit]
  unfold v at counts
  split at counts
  · have := counts loss (by decide)
    lia
  · have := counts win (by decide)
    lia

/-- The same earliest position results even if an adversary permutes the
entire completion after it has been selected. -/
theorem minimax_exit (pending : t < c.stop x) (j : Nat) :
    t + c.gap (x.val.take t) (m - t) ≤ j ↔
      ∃ y : Panel m, x.val.take t = y.val.take t ∧
        ∀ z : Panel m, z.val.Perm y.val → c.stop z ≤ j := by
  constructor
  · intro bound
    obtain ⟨y, eq, exit⟩ := c.universal_exit pending
    exact ⟨y, eq, fun z perm => Nat.le_trans (exit z perm) bound⟩
  · rintro ⟨y, eq, exit⟩
    exact Nat.le_trans (c.earliest_le pending eq) (exit y (List.Perm.refl _))

/-- The abstract earliest stop is computed by a single cutoff lookup. -/
theorem earliest_eq (pending : t < c.stop x) :
    (c.decision m).earliest x t = t + c.gap (x.val.take t) (m - t) := by
  obtain ⟨y, eq, hit⟩ := (c.decision m).earliest_attained x t
  refine Nat.le_antisymm ?_ (hit ▸ c.earliest_le pending eq)
  obtain ⟨z, same, exit⟩ := c.universal_exit pending
  exact (c.decision m).earliest_le_iff.mpr ⟨z, same, exit z (.refl _)⟩

/-- Fewest purchases that can ever suffice. Zero includes constant rules. -/
def minimum (m : Nat) : Nat := c.distance 0 0 m

theorem minimum_eq : c.minimum m = min (c.atCount m) (m + 1 - c.atCount m) := by
  simp [minimum, distance]

/-- The minimum certificate size of the remaining test is the current gap. -/
theorem given_minimum (xs : List Vote) (n : Nat) :
    (c.given (xs.count win) (xs.count loss)).minimum n = c.gap xs n := by
  rw [minimum_eq, gap, distance, given]
  dsimp only
  rw [Nat.add_comm n]
  omega

theorem minimum_zero_iff (x : Panel m) : c.minimum m = 0 ↔ c.stop x = 0 := by
  rw [← Nat.le_zero (i := c.stop x), stop_le_iff, known_iff]
  simp [gap, minimum]

theorem isMinimum (m : Nat) : (c.decision m).Minimum (c.minimum m) := by
  let x : Panel m := ⟨List.replicate m tie, by simp⟩
  have eq : (c.decision m).earliest x 0 = c.minimum m := by
    by_cases zero : c.stop x = 0
    · rw [(c.minimum_zero_iff x).mpr zero]
      exact Nat.eq_zero_of_le_zero (Nat.le_trans ((c.decision m).earliest_le rfl)
        (Nat.le_of_eq zero))
    rw [c.earliest_eq (Nat.pos_of_ne_zero zero)]
    simp [gap, minimum]
  exact eq ▸ (c.decision m).minimum x

theorem minimum_le (x : Panel m) : c.minimum m ≤ c.stop x := (c.isMinimum m).1 x

theorem minimum_le_size (m : Nat) : c.minimum m ≤ m := by
  rw [minimum_eq]
  omega

end Cutoff
end SameVerdict
