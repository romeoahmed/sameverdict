module

public import SameVerdict.Deadline
public import SameVerdict.Decision

/-!
# The price of the next block

A schedule specifies cumulative prices and the number of units a round can
hold. The allowance e is added to the serial bill once, even across many rounds.
-/

@[expose] public section

namespace SameVerdict

/-- A cumulative price list and a calendar of order capacities. -/
structure Schedule where
  /-- Cost of the first t units in the frozen order. -/
  price : Nat → Nat
  zero : price 0 = 0
  mono : ∀ {i j}, i ≤ j → price i ≤ price j
  /-- Number of units available in round n, starting with round zero. -/
  width : Nat → Nat
  pos : ∀ n, 0 < width n

namespace Schedule

variable (S : Schedule) {m t j b n e : Nat}

/-- Cumulative prices from a list of charges in purchase order. -/
def ofPrices (prices : List Nat) (k : Nat) (hk : 0 < k) : Schedule where
  price t := (prices.take t).sum
  zero := rfl
  mono := by
    intro i j le
    have split := congrArg List.sum (List.take_append_drop i (prices.take j))
    rw [List.sum_append, List.take_take, Nat.min_eq_left le] at split
    omega
  width _ := k
  pos _ := hk

/-- One price unit per purchase and enough capacity for the entire panel. -/
def unit (m : Nat) : Schedule where
  price i := i
  zero := rfl
  mono le := le
  width _ := m + 1
  pos _ := Nat.succ_pos _

/-- The rightmost affordable endpoint, clipped to capacity. Here b is the
earliest still possible serial decision, measured from the start. -/
def endpoint (m e n t b : Nat) : Nat :=
  min (t + S.width n) (last m (fun i => S.price i ≤ S.price b + e))

theorem le_endpoint_iff :
    j ≤ S.endpoint m e n t b ↔
      j ≤ m ∧ j ≤ t + S.width n ∧ S.price j ≤ S.price b + e := by
  have zero : S.price 0 ≤ S.price b + e := by simp [S.zero]
  rw [endpoint, Nat.le_min, le_last_iff zero (fun le h => Nat.le_trans (S.mono le) h)]
  exact and_left_comm

theorem endpoint_mono {t' b' e' : Nat} (ht : t ≤ t') (hb : b ≤ b') (he : e ≤ e') :
    S.endpoint m e n t b ≤ S.endpoint m e' n t' b' := by
  obtain ⟨bound, cap, cost⟩ := S.le_endpoint_iff.mp (Nat.le_refl (S.endpoint m e n t b))
  exact S.le_endpoint_iff.mpr ⟨bound, by omega, Nat.le_trans cost (Nat.add_le_add (S.mono hb) he)⟩

theorem endpoint_of_unit_price (linear : ∀ i ≤ m, S.price i = i) (n t b : Nat) :
    S.endpoint m e n t b = min m (min (t + S.width n) (b + e)) := by
  apply eq_of_same_bounds
  intro i
  rw [le_endpoint_iff]
  by_cases hi : i ≤ m
  · rw [linear i hi]
    by_cases hb : b ≤ m
    · rw [linear b hb]
      omega
    · have cost := S.mono (show m ≤ b by omega)
      rw [linear m (Nat.le_refl _)] at cost
      omega
  · omega

theorem unit_endpoint : (unit m).endpoint m e n t b = min m (b + e) := by
  rw [(unit m).endpoint_of_unit_price (fun _ _ => rfl)]
  simp only [unit]
  omega

/-- The marginal price never falls during the panel. -/
def Sorted (m : Nat) : Prop :=
  ∀ i j, i ≤ j → j < m → S.price (i + 1) + S.price j ≤ S.price (j + 1) + S.price i

/-- Shifting an affordable block to cheaper positions preserves affordability. -/
theorem earlier {a b w : Nat} (sorted : S.Sorted m)
    (le : a ≤ b) (fit : w ≤ m) (paid : S.price w ≤ S.price b + e) :
    S.price (w - (b - a)) ≤ S.price a + e := by
  by_cases short : w ≤ b
  · exact Nat.le_trans (S.mono (show w - (b - a) ≤ a by omega)) (Nat.le_add_right _ _)
  have shift (k : Nat) (bound : b + k ≤ m) :
      S.price (a + k) + S.price b ≤ S.price (b + k) + S.price a := by
    induction k with
    | zero => simp [Nat.add_comm]
    | succ k ih =>
      have := sorted (a + k) (b + k) (by omega) (by omega)
      specialize ih (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      omega
  have h := shift (w - b) (by omega)
  rw [show b + (w - b) = w by omega, show a + (w - b) = w - (b - a) by omega] at h
  omega

/-- If both the current and the earliest endpoint move at most `d`
positions to the right, so does the next affordable endpoint. -/
theorem endpoint_shift {k t' b' d : Nat} (sorted : S.Sorted k)
    (horizon : k ≤ m + d) (pos : t' ≤ t + d) (base : b' ≤ b + d) :
    S.endpoint k e n t' b' ≤ S.endpoint m e n t b + d := by
  obtain ⟨bound, width, cost⟩ := S.le_endpoint_iff.mp (Nat.le_refl (S.endpoint k e n t' b'))
  have shift := S.earlier sorted (Nat.min_le_right b b') bound cost
  apply Nat.sub_le_iff_le_add.mp
  apply S.le_endpoint_iff.mpr
  exact ⟨by omega, by omega, Nat.le_trans (S.mono (by omega))
    (Nat.le_trans shift (Nat.add_le_add_right (S.mono (Nat.min_le_left b b')) _))⟩

end Schedule

namespace Decision

variable {α V : Type} {m n t j e : Nat} (D : Decision α V m) (S : Schedule) {x : Word α m}

/-- The public prefix is the view. Each word has its own serial bill. -/
def audit (e : Nat) : Audit (Word α m) (List α) V where
  horizon := m
  view t x := x.val.take t
  refine := prefix_eq
  verdict := D.verdict
  full := fun {x} => D.stop_le_iff.mp (D.stop_le x) _
  price := S.price
  zero := S.zero
  mono := S.mono
  cap x := S.price (D.stop x) + e
  cover := by
    intro t x y eq diff
    have lt : t < D.stop x := Nat.lt_of_not_ge fun le => diff (D.stop_le_iff.mp le y eq)
    exact Nat.le_trans (S.mono lt) (Nat.le_add_right _ _)
  width := S.width
  pos := S.pos

theorem decided_iff : (D.audit S e).Decided x t ↔ D.stop x ≤ t :=
  D.stop_le_iff.symm

/-- The greedy stopping test also characterizes all legal prefix buyers. -/
theorem greedy_iff {r : Nat} :
    D.stop x ≤ (D.audit S e).greedy r x ↔ ∃ q, (D.audit S e).Legal q ∧ D.stop x ≤ q r x := by
  simp only [← D.decided_iff S (e := e), Audit.deadline_iff]

/-- Minimum number of feedback rounds on this word. The same greedy
policy attains the minimum simultaneously on all words. -/
noncomputable def rounds (x : Word α m) (e : Nat) : Nat :=
  first m fun r => D.stop x ≤ (D.audit S e).greedy r x

theorem rounds_le_iff {r : Nat} :
    D.rounds S x e ≤ r ↔ D.stop x ≤ (D.audit S e).greedy r x :=
  first_le_iff (fun le done => Nat.le_trans done ((D.audit S e).greedy_mono le x))
    ((D.decided_iff S).mp ((D.audit S e).greedy_finishes x))

/-- Universal safety over all compatible words reduces to a single price lookup. -/
theorem safe_iff :
    (D.audit S e).Safe x n t j ↔ j ≤ S.endpoint m e n t (D.earliest x t) := by
  rw [Schedule.le_endpoint_iff]
  obtain ⟨y, eq, attained⟩ := D.earliest_attained x t
  constructor
  · rintro ⟨bound, cap, bill⟩
    rw [← attained]
    exact ⟨bound, cap, bill y eq⟩
  · rintro ⟨bound, cap, bill⟩
    exact ⟨bound, cap, fun _ hz =>
      Nat.le_trans bill (Nat.add_le_add_right (S.mono (D.earliest_le hz)) e)⟩

theorem step_eq (pending : t < D.stop x) :
    (D.audit S e).step x n t = S.endpoint m e n t (D.earliest x t) := by
  apply eq_of_same_bounds
  intro i
  rw [Audit.le_step_iff _ (mt (D.decided_iff S).mp (Nat.not_le.mpr pending)), D.safe_iff]

/-- If round capacities can be reordered, use the larger one first.
Compare endpoints while ignoring a stop between the two orders. Crossing
the serial stop earlier already wins. -/
theorem swap_widths {i j : Nat} (e : Nat) (pending : t < D.stop x)
    (sorted : S.Sorted m) (width : S.width i ≤ S.width j) :
    let f := fun n u => S.endpoint m e n u (D.earliest x u)
    f j (f i t) ≤ f i (f j t) := by
  intro f
  let u := f i t
  let v := f j t
  let w := f j u
  have start : t ≤ u := S.le_endpoint_iff.mpr ⟨Nat.le_trans (Nat.le_of_lt pending) (D.stop_le x),
    Nat.le_add_right _ _, Nat.le_trans (S.mono (Nat.le_of_lt (D.open_earliest pending)))
      (Nat.le_add_right _ _)⟩
  obtain ⟨fit, cap, cost⟩ := S.le_endpoint_iff.mp (Nat.le_refl u)
  have uv : u ≤ v := S.le_endpoint_iff.mpr ⟨fit, by omega, cost⟩
  obtain ⟨bound, batch, paid⟩ := S.le_endpoint_iff.mp (Nat.le_refl w)
  obtain ⟨near, far⟩ := D.staircase x start
  have back : w - (u - t) ≤ v := by
    apply S.le_endpoint_iff.mpr
    exact ⟨by omega, by omega, Nat.le_trans (S.mono (by omega))
      (S.earlier sorted near bound paid)⟩
  change w ≤ f i v
  exact S.le_endpoint_iff.mpr ⟨bound, by omega, Nat.le_trans paid
    (Nat.add_le_add_right (S.mono (D.staircase x uv).1) e)⟩

end Decision
end SameVerdict
