module

public import SameVerdict.Rounds.Binary
public import SameVerdict.Sign.Unconditional

/-!
# Approval by a deadline

The approval event depends on counts. Finishing on time can also depend
on order. `timely_count` gives their joint numerator on actual permutations.
`coverage_le` transfers a lower bound from approving histograms alone to
every population, without a monotonicity assumption on the joint event.
With no ties and sorted prices, the chance of timely approval increases
with the population win count even though a single order can slow down.
-/

public section

namespace SameVerdict

open Finset Vote Words

namespace Cutoff

variable (c : Cutoff) {N m p q : ℕ}

/-- Score an order by one if the verdict is approval and the dispatcher
has stopped by round `r`. Later endpoints repeat after a decision. -/
@[expose] def timely (S : Schedule) (m e r : ℕ) : List Vote → ℕ :=
  evaluate (c.trace S (m := m) e) fun xs g =>
    if c.approve xs ∧ g (r + 1) = g r then 1 else 0

theorem timely_count (S : Schedule) (x : Panel N) (fit : m ≤ N) (e r : ℕ) :
    #{π | let y := (x.permute π).sample fit
      c.approve y.val ∧ c.stop y ≤ c.trace S e r y} =
    (N - m).factorial * draws (c.timely S m e r) m
      (x.val.count win) (x.val.count tie) (x.val.count loss) := by
  rw [← Panel.draws_eq x fit, card_filter]
  apply sum_congr rfl
  intro π _
  let y := (x.permute π).sample fit
  change (if c.approve y.val ∧ c.stop y ≤ c.trace S e r y then 1 else 0) =
    c.timely S m e r y.val
  simp only [timely, evaluate, dite_eq_left y.property, trace_stops_iff]

/-- If an event covers at least `p / q` of the orders within every
approving histogram, its probability is at least `p / q` times power.
Here `f` may be any nonnegative integer score, including `timely`. -/
theorem coverage_le (f : List Vote → ℕ)
    (coverage : ∀ h ≤ m, ∀ a ≤ h, c.atCount h ≤ a →
      p * ways m a (m - h) ≤ q * total f m a (m - h)) (w z l : ℕ) :
    p * (m.factorial * c.approvals m w z l) ≤ q * draws f m w z l := by
  rw [approvals, draws_by_counts, mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro h hh
  have fit := mem_range_succ_iff.mp hh
  have indices : Ico (c.atCount h) (h + 1) = {a ∈ range (h + 1) | c.atCount h ≤ a} := by
    ext
    simp [and_comm]
  rw [Urn.tail, indices, sum_mul, sum_filter, mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro a ha
  have le := mem_range_succ_iff.mp ha
  by_cases pass : c.atCount h ≤ a
  · rw [ite_eq_left pass, Urn.mass, ite_eq_left le, ← orders_per_subset le fit,
      ← mul_assoc p, ← mul_assoc q]
    exact Nat.mul_le_mul_right _ (coverage h fit a le pass)
  · simp [pass]

end Cutoff

namespace Words

variable {m w l N : ℕ}

/-- Sum of a statistic over all `m!` ID orders of a binary subset
containing `a` wins. Every answer word has the same multiplicity. -/
private def onSubset (f : List Vote → ℕ) (m a : ℕ) : ℕ :=
  total f m a 0 * (a.factorial * (m - a).factorial)

private theorem by_subset (f : List Vote → ℕ) (m : ℕ) (size : w + l = N) :
    draws f m w 0 l =
      ∑ s ∈ (range N).powersetCard m, onSubset f m #(s ∩ range w) := by
  have dis : Disjoint (range w) (Ico w N) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  have union : range w ∪ Ico w N = range N := by
    ext
    simp only [mem_union, mem_range, mem_Ico]
    omega
  rw [draws_by_counts, sum_eq_single_of_mem m (mem_range_succ_iff.mpr le_rfl)]
  · rw [← sum_fiberwise_of_maps_to (t := range (m + 1)) (g := fun s => #(s ∩ range w))
      (fun _ h => mem_range_succ_iff.mpr
        ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp h).2))]
    apply sum_congr rfl
    intro a ha
    have count := fiber_card dis (mem_range_succ_iff.mp ha) (fun _ => True)
    simp only [union, and_true, filter_true, card_powersetCard, card_range, Nat.card_Ico,
      show N - w = l by omega] at count
    rw [sum_congr rfl (g := fun _ => onSubset f m a)
      (fun s h => congrArg (onSubset f m) (mem_filter.mp h).2), sum_const,
      Nat.nsmul_eq_mul, count, onSubset, Nat.sub_self, Nat.descFactorial_zero,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    ac_rfl
  · intro h hh ne
    have := mem_range_succ_iff.mp hh
    apply sum_eq_zero
    intro a _
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show 0 < m - h by omega), mul_zero,
      zero_mul, mul_zero]

/-- Monotonicity after averaging over orders lifts to sampling from
a larger binary population. Couple subsets by marking the first `w` IDs. -/
theorem binary_draws_mono {w' l' : ℕ} {f : List Vote → ℕ}
    (mono : ∀ a b, a ≤ b → b ≤ m →
      total f m a 0 * m.choose b ≤ total f m b 0 * m.choose a)
    (size : w + l = w' + l') (more : w ≤ w') :
    draws f m w 0 l ≤ draws f m w' 0 l' := by
  have weight (a : ℕ) (le : a ≤ m) :
      onSubset f m a * m.choose a = total f m a 0 * m.factorial := by
    unfold onSubset
    rw [mul_assoc, mul_comm _ (m.choose a), ← mul_assoc (m.choose a),
      Nat.choose_mul_factorial_mul_factorial le]
  rw [by_subset _ _ size, by_subset _ _ rfl]
  apply sum_le_sum
  intro s hs
  let a := #(s ∩ range w)
  let b := #(s ∩ range w')
  have le : a ≤ b := card_le_card (inter_subset_inter_left (range_mono more))
  have fit : b ≤ m := (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hs).2
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.choose_pos (le.trans fit))
    (Nat.choose_pos fit))
  rw [← mul_assoc, weight a (le.trans fit), mul_comm (m.choose a), ← mul_assoc _ (m.choose b),
    weight b fit, mul_right_comm, mul_right_comm (total f m b 0)]
  exact Nat.mul_le_mul_right _ (mono a b le fit)

end Words

namespace Cutoff

variable (c : Cutoff) (S : Schedule) {m N g : ℕ}

/-- On an approving tally the successful orders are exactly the
complement of the missed deadlines. Other tallies contribute zero. -/
theorem binary_timely {a : ℕ} (fit : a ≤ m) (e r : ℕ) :
    total (c.timely S m e r) m a 0 =
      if c.atCount m ≤ a then m.choose a - c.lateCount S win m a e r else 0 := by
  rw [total, ← sum_filter]
  have pass (xs : List Vote) (mem : xs ∈ words m) (binary : xs.count win = a ∧ xs.count tie = 0) :
      c.approve xs = true ↔ c.atCount m ≤ a := by
    have len := Vote.counts xs
    rw [binary.2, Nat.add_zero, mem_words.mp mem] at len
    rw [approve, len, binary.1, decide_eq_true_eq]
  split
  · rename_i yes
    rw [lateCount, binary, Nat.add_sub_of_le fit]
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib, ← marked_words (by decide : win ≠ tie), card_eq_sum_ones]
    apply sum_congr rfl
    intro xs hx
    obtain ⟨mem, binary⟩ := mem_filter.mp hx
    simp only [timely, late, evaluate, dite_eq_left (mem_words.mp mem),
      (pass xs mem binary).mpr yes, true_and]
    split <;> decide
  · rename_i no
    apply sum_eq_zero
    intro xs hx
    obtain ⟨mem, binary⟩ := mem_filter.mp hx
    simp only [timely, evaluate, dite_eq_left (mem_words.mp mem), pass xs mem binary,
      no, false_and, ↓reduceIte]

/-- With ties excluded and sorted prices, the least favorable population
for approval by a deadline is the same one as for ordinary power. -/
theorem binary_timely_iff (sorted : S.Sorted m) (gain : g ≤ N) (e r target : ℕ) :
    (∀ w l, w + l = N → l + g ≤ w → target ≤ draws (c.timely S m e r) m w 0 l) ↔
    target ≤ draws (c.timely S m e r) m ((N + g + 1) / 2) 0 (N - (N + g + 1) / 2) := by
  constructor
  · exact fun all => all _ _ (by omega) (by omega)
  intro low w l size enough
  refine low.trans (binary_draws_mono ?_ (by omega) (by omega))
  intro a b le fit
  rw [c.binary_timely S (le.trans fit), c.binary_timely S fit]
  by_cases yes : c.atCount m ≤ a
  · rw [ite_eq_left yes, ite_eq_left (yes.trans le), Nat.sub_mul, Nat.sub_mul,
      mul_comm (m.choose a)]
    exact Nat.sub_le_sub_left (c.binary_tail S (by decide : win ≠ tie) sorted yes le fit e r) _
  · rw [ite_eq_right yes, zero_mul]
    exact Nat.zero_le _

/-- On a binary population the pure win threshold reproduces both the
decision and the round at which it becomes available. -/
theorem threshold_timely (m w l e r : ℕ) :
    draws (c.timely S m e r) m w 0 l =
      draws ((threshold (c.atCount m)).timely S m e r) m w 0 l := by
  unfold draws
  apply sum_congr rfl
  intro xs hx
  have len := mem_words.mp hx
  by_cases binary : xs.count tie = 0
  · have full := Vote.counts xs
    rw [binary, Nat.add_zero, len] at full
    have same : c.approve xs = (threshold (c.atCount m)).approve xs := by
      simp only [approve, full, threshold, decide_eq_decide]
      omega
    have trace := c.binary_trace (x := ⟨xs, len⟩) S binary e
    simp only [timely, evaluate, dite_eq_left len, same, trace]
  · simp only [assignments, Nat.descFactorial_eq_zero_iff_lt.mpr
      (Nat.pos_of_ne_zero binary), mul_zero, zero_mul]

/-- Exact design criterion for a deadline. The null may contain ties.
Among binary alternatives it suffices to check one population and one
win threshold. Size counts subsets and timely power counts ordered draws. -/
theorem timely_design_iff {k : ℕ} (fit : k ≤ N) (gain : g ≤ N)
    (sorted : S.Sorted m) (e r limit target : ℕ) :
    (∃ d : Cutoff, (∀ w z l, w + l + z = N → w ≤ l + k → d.approvals m w z l ≤ limit) ∧
      ∀ w l, w + l = N → l + g ≤ w → target ≤ draws (d.timely S m e r) m w 0 l) ↔
    ∃ a, Urn.tail ((N + k) / 2) (N - (N + k) / 2) m a ≤ limit ∧
      target ≤ draws ((threshold a).timely S m e r) m
        ((N + g + 1) / 2) 0 (N - (N + g + 1) / 2) := by
  constructor
  · rintro ⟨d, size, power⟩
    refine ⟨d.atCount m, (no_tie_iff fit ..).mp ⟨d, le_rfl, size⟩, ?_⟩
    rw [← d.threshold_timely]
    exact (d.binary_timely_iff S sorted gain e r target).mp power
  · rintro ⟨a, size, power⟩
    exact ⟨threshold a, (threshold_size_iff fit ..).mpr size,
      ((threshold a).binary_timely_iff S sorted gain e r target).mpr power⟩

end Cutoff
end SameVerdict
