module

public import SameVerdict.Sign.Test

/-!
# Incremental calibration of the finite sign test

Track subsets with more than `a` wins, exactly `a` wins and any number
of wins in the largest urn on the null boundary. Here `a` is the last
failing count. At the next row only `a + 1` needs a test. The largest
urn is always worst at zero margin. At positive margins a second tail
can be necessary. The recurrence itself works for unequal urns.
-/

@[expose] public section

namespace SameVerdict.Urn

variable {w l h a x y : ℕ}

/-- Extend an h-subset by any unused ID above the boundary or a win on it. -/
theorem above_same (fit : h ≤ w + l) (le : a ≤ w) :
    ((w + l - h) * tail w l h (a + 1) + (w - a) * mass w l h a) / (h + 1) =
      tail w l (h + 1) (a + 1) := by
  apply Nat.div_eq_of_eq_mul_right (by omega)
  have ex := extend w l h (a + 1)
  have win := extend_win w l h a
  have n := congrArg (· * tail w l h (a + 1)) (Nat.sub_add_cancel (by omega : h ≤ w + l))
  have b := congrArg (· * mass w l h a) (Nat.sub_add_cancel le)
  ring_nf at ex win n b ⊢
  omega

/-- If both new IDs are drawn, count old subsets by deleting a marked item. -/
theorem both (fit : h ≤ w + l) :
    (h * tail w l h (a + 1) + (h - a) * mass w l h a) / (w + l + 1 - h) =
      if h = 0 then 0 else tail w l (h - 1) a := by
  cases h with
  | zero => simp
  | succ h =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right, Nat.add_sub_cancel]
    apply Nat.div_eq_of_eq_mul_right (by omega)
    have ex := delete w l h a
    have n := congrArg (· * tail w l h a) (Nat.sub_add_cancel (by omega : h ≤ w + l))
    ring_nf at ex n ⊢
    omega

theorem above_grow (fit : h ≤ w + l) :
    tail w l (h + 1) (a + 1) + (2 * tail w l h (a + 1) + mass w l h a) +
      (h * tail w l h (a + 1) + (h - a) * mass w l h a) / (w + l + 1 - h) =
      tail (w + 1) (l + 1) (h + 1) (a + 1) := by
  rw [both fit, add_loss, add_win, tail_split w l h a]
  cases h with
  | zero =>
    simp only [tail_empty (Nat.zero_lt_succ a), ↓reduceIte]
    have := tail_split w l 0 a
    simp only [tail_empty (Nat.zero_lt_succ a)] at this
    omega
  | succ h =>
    rw [add_win (h := h)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    omega

theorem total_same (n h : ℕ) :
    n.choose h * (n - h) / (h + 1) = n.choose (h + 1) :=
  Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq _ _).symm

theorem total_grow {n : ℕ} (fit : h ≤ n) :
    n.choose h * (n + 2) * (n + 1) / ((h + 1) * (n + 1 - h)) = (n + 2).choose (h + 1) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (by omega))
  calc
    _ = (n + 2) * (n.choose h * (n + 1)) := by ring
    _ = _ := by
      rw [Nat.choose_mul_succ_eq, ← Nat.mul_assoc, Nat.add_one_mul_choose_eq]
      ring

theorem boundary_same (w l x y : ℕ) :
    w.choose x * l.choose y * (w - x) / (x + 1) =
      w.choose (x + 1) * l.choose y := by
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [Nat.mul_right_comm (w.choose x), ← Nat.choose_succ_right_eq]
  ring

theorem boundary_grow (le : y ≤ l) :
    w.choose x * l.choose y * (w + 1) * (l + 1) / ((x + 1) * (l + 1 - y)) =
      (w + 1).choose (x + 1) * (l + 1).choose y := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (by omega))
  calc
    _ = ((w + 1) * w.choose x) * (l.choose y * (l + 1)) := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq, Nat.choose_mul_succ_eq]; ring

end SameVerdict.Urn

namespace SameVerdict.Level

open Urn

/-- Last failing count and three counts of subsets in the largest boundary urn. -/
structure Row where
  /-- Largest win count that still fails the test. -/
  a : ℕ
  /-- Subsets with strictly more than `a` wins. -/
  above : ℕ
  /-- Subsets with exactly `a` wins. -/
  boundary : ℕ
  /-- All subsets of the current sample size. -/
  total : ℕ

variable (α : Level) {u h a w l k : ℕ}

/-- The reference row at `h ≥ k`. -/
def row (u h k : ℕ) : Row :=
  let r := (h + u - k) / 2
  let a := α.critical u h k - 1
  ⟨a, tail (r + k) r h (a + 1), mass (r + k) r h a, (r + k + r).choose h⟩

/-- Pass to one more draw, possibly adding one item of each sign. -/
def Row.candidate (v : Row) (w l h : ℕ) (grow : Bool) : ℕ × ℕ :=
  let n := w + l
  let d := ((n - h) * v.above + (w - v.a) * v.boundary) / (h + 1)
  if grow then
    let both := (h * v.above + (h - v.a) * v.boundary) / (n + 1 - h)
    (d + (2 * v.above + v.boundary) + both,
      v.total * (n + 2) * (n + 1) / ((h + 1) * (n + 1 - h)))
  else (d, v.total * (n - h) / (h + 1))

/-- Increment the first of the two observed sign counts. -/
def Row.move (v : Row) (w l x y : ℕ) (grow : Bool) : ℕ :=
  if grow then v.boundary * (w + 1) * (l + 1) / ((x + 1) * (l + 1 - y))
  else v.boundary * (w - x) / (x + 1)

/-- Test the one candidate. Count a different peak urn only if necessary. -/
def advance (u h k : ℕ) (v : Row) : Row :=
  let l := (h + u - k) / 2
  let w := l + k
  let grow := (h + u - k) % 2 == 1
  let (above, total) := v.candidate w l h grow
  let a := v.a
  let b := h - a
  let p := peak k u (h + 1) (a + 1)
  if b + k ≤ a ∧ α.den * above ≤ α.num * total ∧
      (p = l + grow.toNat ∨ α.Pass (p + k) p (h + 1) (a + 1)) then
    ⟨a, above, v.move l w b a grow, total⟩
  else
    let boundary := v.move w l a b grow
    ⟨a + 1, above - boundary, boundary, total⟩

/-- Row `k + i` after `i` steps. Through row `k` no count can pass. -/
def calibrate (u k : ℕ) : ℕ → Row
  | 0 => ⟨k, 0, (u / 2 + k).choose k, (u / 2 + k + u / 2).choose k⟩
  | i + 1 => α.advance u (k + i) k (calibrate u k i)

theorem boundary_bounds (pos : 0 < u) (start : k ≤ h) :
    let a := α.critical u h k - 1
    let r := (h + u - k) / 2
    a ≤ h ∧ a ≤ r + k ∧ h - a ≤ r := by
  have lower := α.exceeds_margin (α.critical_valid u h k)
  have upper := α.critical_bound u h k
  have fit : α.critical u h k ≤ (h + u - k) / 2 + k + 1 := by
    rw [critical_le_iff]
    intro w l null fit size
    exact α.no_wins (by omega)
  dsimp only
  omega

theorem candidate_eq (fit : h ≤ w + l) (le : a ≤ w) (grow : Bool) :
    let v : Row := ⟨a, tail w l h (a + 1), mass w l h a, (w + l).choose h⟩
    v.candidate w l h grow =
      (tail (w + grow.toNat) (l + grow.toNat) (h + 1) (a + 1),
        (w + grow.toNat + (l + grow.toNat)).choose (h + 1)) := by
  dsimp only [Row.candidate]
  rw [above_same fit le]
  cases grow
  · exact Prod.ext rfl (total_same _ _)
  · simp only [Bool.toNat_true, ↓reduceIte, show w + 1 + (l + 1) = w + l + 2 by omega]
    exact Prod.ext (above_grow fit) (total_grow fit)

theorem move_eq {x y : ℕ} (v : Row) (base : v.boundary = w.choose x * l.choose y)
    (le : y ≤ l) (grow : Bool) :
    v.move w l x y grow = (w + grow.toNat).choose (x + 1) * (l + grow.toNat).choose y := by
  simp only [Row.move, base]
  cases grow
  · exact boundary_same _ _ _ _
  · exact boundary_grow le

/-- The largest boundary urn gives a cheap necessary check. If it is
the peak it also suffices. -/
private theorem next_iff {r : ℕ} (pos : 0 < u) (start : k ≤ h)
    (top : r = (h + 1 + u - k) / 2) :
    α.critical u (h + 1) k ≤ a + 1 ↔
      h - a + k ≤ a ∧ α.Pass (r + k) r (h + 1) (a + 1) ∧
        (peak k u (h + 1) (a + 1) = r ∨
          α.Pass (peak k u (h + 1) (a + 1) + k) (peak k u (h + 1) (a + 1)) (h + 1) (a + 1)) := by
  rw [critical_le_iff]
  constructor
  · intro valid
    obtain ⟨high, pass⟩ := α.margin_iff.mp valid
    exact ⟨by omega, valid _ _ (by omega) (by omega) (by omega), Or.inr pass⟩
  · rintro ⟨high, pass, eq | known⟩
    · exact α.margin_iff.mpr ⟨by omega, by rw [eq]; exact pass⟩
    · exact α.margin_iff.mpr ⟨by omega, known⟩

/-- The count recurrence computes the reference row at every step. -/
theorem advance_row (pos : 0 < u) (start : k ≤ h) :
    α.advance u h k (α.row u h k) = α.row u (h + 1) k := by
  let a := α.critical u h k - 1
  let b := h - a
  let r := (h + u - k) / 2
  let R := (h + 1 + u - k) / 2
  let grow := (h + u - k) % 2 == 1
  have change : r + grow.toNat = R := by
    unfold r grow R
    rcases Nat.mod_two_eq_zero_or_one (h + u - k) with even | odd
    · rw [even]; change _ + 0 = _; omega
    · rw [odd]; change _ + 1 = _; omega
  have change' : r + k + grow.toNat = R + k := by omega
  have old : α.critical u h k = a + 1 := by
    have := α.exceeds_margin (α.critical_valid u h k)
    omega
  obtain ⟨fit, ha, hb⟩ := α.boundary_bounds pos start
  have base : (α.row u h k).boundary = (r + k).choose a * r.choose b :=
    ite_eq_left fit
  have slope : a + 1 ≤ α.critical u (h + 1) k ∧ α.critical u (h + 1) k ≤ a + 2 := by
    have step := (α.rule u k).slope h
    simp only [rule] at step
    omega
  have pair := candidate_eq (h := h) (w := r + k) (l := r) (a := a) (by omega) ha grow
  change (α.row u h k).candidate (r + k) r h grow = _ at pair
  rw [change', change] at pair
  have test := α.next_iff (a := a) pos start (r := R) rfl
  simp only [advance]
  rw [pair]
  dsimp only
  rw [show (α.row u h k).a = a from rfl, change]
  split
  · rename_i good
    have eq := Nat.le_antisymm (test.mpr good) slope.1
    have next := move_eq _ (base.trans (Nat.mul_comm _ _)) ha grow
    rw [change, change'] at next
    simp only [row, eq, Nat.add_sub_cancel, mass, ite_eq_left (show a ≤ h + 1 by omega)]
    rw [show h + 1 - a = b + 1 by omega, Nat.mul_comm ((R + k).choose a)]
    exact congrArg (fun z => Row.mk a _ z _) next
  · rename_i bad
    have eq : α.critical u (h + 1) k = a + 2 := by
      have := mt test.mp bad
      omega
    have next := move_eq _ base hb grow
    rw [change', change] at next
    have eqB : (α.row u h k).move (r + k) r a b grow =
        mass (R + k) R (h + 1) (a + 1) := by
      rw [next, mass, ite_eq_left (show a + 1 ≤ h + 1 by omega), Nat.add_sub_add_right]
    change Row.mk (a + 1) (_ - (α.row u h k).move (r + k) r a b grow) _ _ = _
    rw [eqB, tail_split, Nat.add_sub_cancel_left]
    simp only [row, eq, show a + 2 - 1 = a + 1 by omega]
    rfl

theorem calibrate_eq (pos : 0 < u) (k i : ℕ) :
    α.calibrate u k i = α.row u (k + i) k := by
  induction i with
  | zero =>
    have start : α.critical u k k = k + 1 := by
      have := α.exceeds_margin (α.critical_valid u k k)
      have := α.critical_bound u k k
      omega
    simp [calibrate, row, start, mass, tail_empty (Nat.lt_succ_self k)]
  | succ i ih => rw [calibrate, ih, advance_row α pos (by omega), Nat.add_assoc]

/-- Each output of the integer recurrence is the least valid cutoff. -/
theorem calibrated_cutoff (pos : 0 < u) (k i : ℕ) :
    (α.calibrate u k i).a + 1 = α.critical u (k + i) k := by
  have := α.exceeds_margin (α.critical_valid u (k + i) k)
  simp only [calibrate_eq α pos, row]
  omega

end SameVerdict.Level
