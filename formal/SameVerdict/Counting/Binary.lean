module

public import SameVerdict.Counting.Draw

/-!
# Comparing uniform binary orders

Mark one of the two signs. Inserting an unmarked vote uniformly preserves
uniformity. If extra marks at the end do not increase a score, removing a
surplus mark and adding an unmarked vote raises its mean. All comparisons
are between integer counts with the denominators cleared.
-/

@[expose] public section

namespace SameVerdict
namespace Words

open Vote Finset

variable {v : Vote} {p q m k : ℕ} {f : List Vote → ℕ}

/-- Words with `p` marked and `q` unmarked votes. -/
def binary (v : Vote) (p q : ℕ) : Finset (List Vote) :=
  {xs ∈ words (p + q) | xs.count v = p ∧ xs.count tie = 0}

@[simp] theorem mem_binary {xs : List Vote} :
    xs ∈ binary v p q ↔ xs.length = p + q ∧ xs.count v = p ∧ xs.count tie = 0 := by
  simp [binary]

/-- Total score on binary words of length `m` with exactly `p` marked signs. -/
def binaryTotal (v : Vote) (m p : ℕ) (f : List Vote → ℕ) :=
  ∑ xs ∈ words m with xs.count v = p ∧ xs.count tie = 0, f xs

theorem binaryTotal_eq (v : Vote) (le : p ≤ m) (f : List Vote → ℕ) :
    binaryTotal v m p f = ∑ xs ∈ binary v p (m - p), f xs := by
  rw [binary, Nat.add_sub_of_le le, binaryTotal]

private def other (v : Vote) := if v = win then loss else win

private theorem snoc {xs : List Vote} (h : xs ∈ binary v p q) (hv : v ≠ tie) :
    xs ++ [v] ∈ binary v (p + 1) q ∧ xs ++ [other v] ∈ binary v p (q + 1) := by
  rw [mem_binary] at h
  cases v <;> simp_all [other, Nat.add_right_comm] <;> omega

private def mass (v : Vote) (p q : ℕ) (f : List Vote → ℕ) := ∑ xs ∈ binary v p q, f xs

/-- Split according to the last sign. -/
private theorem split (hv : v ≠ tie) (pos : 0 < p + q) (f : List Vote → ℕ) :
    mass v p q f =
      (if p = 0 then 0 else mass v (p - 1) q (fun xs => f (xs ++ [v]))) +
      (if q = 0 then 0 else mass v p (q - 1) (fun xs => f (xs ++ [other v]))) := by
  let n := p + q - 1
  unfold mass binary
  rw [sum_filter, show p + q = n + 1 by omega, split_sum _ n 1]
  have one : words 1 = {[win], [tie], [loss]} := by decide
  rw [one]
  cases p <;> cases q <;> try omega
  all_goals
    simp only [n, Nat.succ_ne_zero, ↓reduceIte, add_zero, zero_add, sum_filter, Nat.succ_add,
      Nat.add_succ, Nat.succ_sub_one, ← sum_add_distrib]
    apply sum_congr rfl
    intro xs hx
    have len := mem_words.mp hx
    have limit := List.count_le_length (l := xs) (a := v)
    cases v <;> simp_all [other, Nat.add_comm] <;> omega

/-- Count insertions by slot on the left and by deleted unmarked
position on the right. The last slot contributes one whole copy. -/
private theorem insert_le (hv : v ≠ tie) (p q : ℕ) (f : List Vote → ℕ)
    (mono : ∀ x ∈ binary v p q, ∀ y ∈ binary v p (q + 1), x.Sublist y → f x ≤ f y) :
    (p + q + 1) * mass v p q f ≤ (q + 1) * mass v p (q + 1) f := by
  let a := fun xs => f (xs ++ [v])
  let b := fun xs => f (xs ++ [other v])
  have last : mass v p q f ≤ mass v p q b :=
    sum_le_sum fun x hx => mono x hx _ (snoc hx hv).2 (List.sublist_append_left ..)
  have left : (p + q) * (if p = 0 then 0 else mass v (p - 1) q a) ≤
      (q + 1) * (if p = 0 then 0 else mass v (p - 1) (q + 1) a) := by
    cases p with
    | zero => simp
    | succ p =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_right_comm p 1 q]
      exact insert_le hv p q a fun x hx y hy sub =>
        mono _ (snoc hx hv).1 _ (snoc hy hv).1 (sub.append_right _)
  have right : (p + q) * (if q = 0 then 0 else mass v p (q - 1) b) ≤
      q * mass v p q b := by
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Nat.add_assoc]
      exact insert_le hv p q b fun x hx y hy sub =>
        mono _ (snoc hx hv).2 _ (snoc hy hv).2 (sub.append_right _)
  rw [Nat.succ_mul]
  apply le_trans (Nat.add_le_add (Nat.le_refl _) last)
  rw [split hv (by omega : 0 < p + (q + 1)), ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
    Nat.mul_add, Nat.succ_mul q (mass _ p q _), ← Nat.add_assoc]
  by_cases pos : 0 < p + q
  · rw [split hv pos f, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add left right) (Nat.le_refl _)
  · simp [show p = 0 by omega, show q = 0 by omega, b]
termination_by p + q

/-- Removing the last vote either leaves `p` marks or reduces `q`.
The second term uses the induction hypothesis. -/
private theorem replace_le (hv : v ≠ tie) (p q : ℕ) (f : List Vote → ℕ)
    (down : ∀ x u, f (x ++ [u]) ≤ f x)
    (up : ∀ j ≤ q, ∀ x ∈ binary v p j, ∀ y ∈ binary v p (j + 1), x.Sublist y → f x ≤ f y) :
    (p + 1) * mass v (p + 1) q f ≤ (q + 1) * mass v p (q + 1) f := by
  apply le_trans _ (insert_le hv p q f (up q le_rfl))
  have last : mass v p q (fun xs => f (xs ++ [v])) ≤ mass v p q f :=
    sum_le_sum fun x _ => down x _
  rw [split hv (by omega : 0 < p + 1 + q), ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
    Nat.mul_add, Nat.add_right_comm p q 1, Nat.add_mul (p + 1) q]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ last)
  cases q with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    have tail : mass v (p + 1) j (fun xs => f (xs ++ [other v])) ≤ mass v (p + 1) j f :=
      sum_le_sum fun x _ => down x _
    apply le_trans (Nat.mul_le_mul_left _ tail)
    exact replace_le hv p j f down (fun i hi => up i (by omega))

/-- Above a quota `k`, a uniformly ordered panel with fewer marks has
a larger mean score. The score decreases under extension on the right
and increases under insertion of unmarked votes while the quota holds. -/
theorem binary_mean_le (hv : v ≠ tie) (lo : k ≤ p) (hi : p ≤ m) (f : List Vote → ℕ)
    (down : ∀ x u, f (x ++ [u]) ≤ f x)
    (up : ∀ i j, k ≤ i → i + j < m → ∀ x ∈ binary v i j, ∀ y ∈ binary v i (j + 1),
      x.Sublist y → f x ≤ f y) :
    (∑ xs ∈ binary v p (m - p), f xs) * m.choose k ≤
      (∑ xs ∈ binary v k (m - k), f xs) * m.choose p := by
  induction lo with
  | refl => exact le_rfl
  | @step p le ih =>
    have dec := replace_le hv p (m - (p + 1)) f down fun j hj => up p j le (by omega)
    rw [show m - (p + 1) + 1 = m - p by omega, mul_comm (p + 1), mul_comm (m - p)] at dec
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
    rw [Nat.mul_assoc _ _ (p + 1), Nat.mul_comm (m.choose k), ← Nat.mul_assoc,
      Nat.mul_assoc _ (m.choose (p + 1)), Nat.choose_succ_right_eq, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ dec).trans (by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (ih (by omega)))

end Words

open Word Words Vote Finset

namespace Panel

variable {m : ℕ} {v : Vote}

/-- Realize a prescribed mark count on a binary panel. -/
theorem exists_binary (side : v ≠ tie) {p : ℕ} (fit : p ≤ m) :
    ∃ x : Panel m, x.val.count v = p ∧ x.val.count tie = 0 := by
  have pos := Nat.choose_pos fit
  rw [← marked_words side, card_pos] at pos
  obtain ⟨xs, mem⟩ := pos
  obtain ⟨len, counts⟩ := mem_filter.mp mem
  exact ⟨⟨xs, mem_words.mp len⟩, counts⟩

/-- A uniform binary word with a prescribed tally can be counted by
marking either sign in the original panel. -/
theorem binary_sum (x : Panel m) (side : v ≠ tie) (binary : x.val.count tie = 0)
    (f : List Vote → ℕ) :
    ∑ y ∈ x.orbit, f y.val = binaryTotal v m (x.val.count v) f := by
  rw [orbit_sum, total, ← sum_filter, binaryTotal]
  apply sum_congr _ (fun _ _ => rfl)
  ext ys
  have := Vote.counts ys
  have := Vote.counts x.val
  have := x.property
  simp only [mem_filter, mem_words]
  cases v with
  | tie => contradiction
  | _ => omega

theorem binary_card (x : Panel m) (side : v ≠ tie) (binary : x.val.count tie = 0) :
    #x.orbit = m.choose (x.val.count v) := by
  simpa only [binaryTotal, sum_const, Nat.nsmul_eq_mul, mul_one, marked_words side] using
    x.binary_sum side binary (fun _ => 1)

end Panel
end SameVerdict
