module

public import SameVerdict.Counting.Population
public import SameVerdict.Dispatch
public import SameVerdict.Counting.Words

/-!
# Why the exact evaluator can merge response blocks

On either schedule the next endpoint depends on counts. Once a block has
been ordered, permuting answers inside it preserves the whole order trace.
The block identity below therefore applies to round counts, labels, bills
and any histogram-dependent weighting of these statistics. The last section
connects the population count to a uniform shuffle of actual IDs.
-/

@[expose] public section

namespace SameVerdict

open Finset

variable {m : ℕ} {q : ℕ → Panel m → ℕ}

/-- The next order depends only on the histogram at this checkpoint. -/
def ByCounts (q : ℕ → Panel m → ℕ) : Prop :=
  ∀ n x y, q n x = q n y → (x.val.take (q n x)).Perm (y.val.take (q n x)) →
    q (n + 1) x = q (n + 1) y

namespace Cutoff

variable (c : Cutoff) (S : Schedule)

theorem gap_perm {a b : List Vote} (p : a.Perm b) (n : ℕ) : c.gap a n = c.gap b n := by
  simp only [gap, p.count_eq]

theorem adaptive_byCounts (e : ℕ) : ByCounts (c.trace S (m := m) e) := by
  intro n x y eq p
  rw [trace, trace, ← eq]
  simp only [dispatch, p.length_eq, c.gap_perm p]

theorem fixed_byCounts (m e : ℕ) : ByCounts (c.audit S m e).blind.restricted.greedy := by
  let A := c.audit S m e
  let q := A.blind.restricted.greedy
  intro n x y eq p
  change q n x = q n y at eq
  have same : A.Decided x (q n x) ↔ A.Decided y (q n x) := by
    change c.Known x (q n x) ↔ c.Known y (q n x)
    rw [known_iff, known_iff, c.gap_perm p]
  by_cases done : A.Decided x (q n x)
  · have hd : A.Decided y (q n y) := eq ▸ same.mp done
    exact (A.blind.restricted.greedy_stops (A.blind.decided_iff.mpr done)).trans
      (eq.trans (A.blind.restricted.greedy_stops (A.blind.decided_iff.mpr hd)).symm)
  · exact A.fixed_checkpoint x y n done (mt same.mpr done)

end Cutoff

/-- Checkpoints with equal counts and round index have identical continuations
on the same unread suffix, even when their earlier orders differed. -/
theorem ByCounts.merge {A : Audit (Panel m) (List Vote) Bool} (counts : ByCounts q)
    (policy : A.Policy q) {n : ℕ} {x y : Panel m}
    (same : q n x = q n y) (past : (x.val.take (q n x)).Perm (y.val.take (q n x)))
    (future : x.val.drop (q n x) = y.val.drop (q n x)) :
    ∀ i ≥ n, q i x = q i y := by
  have whole : x.val.Perm y.val := by
    simpa only [List.take_append_drop] using past.append (List.Perm.of_eq future)
  intro i le
  induction le with
  | refl => exact same
  | @step i le ih =>
    have tail := congrArg (List.drop (q i x - q n x)) future
    rw [List.drop_drop, List.drop_drop, Nat.add_sub_of_le (policy.mono le x)] at tail
    exact counts i x y ih (whole.take (List.Perm.of_eq tail))

namespace Words

/-- Permuting inside one order does not change any earlier or later order. -/
theorem trace_perm {c : Cutoff} {S : Schedule} {e : ℕ} (policy : (c.audit S m e).Policy q)
    (counts : ByCounts q) (n : ℕ) (x y : Panel m)
    (past : x.val.take (q n x) = y.val.take (q n x))
    (whole : x.val.Perm y.val)
    (future : x.val.drop (q (n + 1) x) = y.val.drop (q (n + 1) x)) :
    ∀ i, q i x = q i y := by
  intro i
  rcases le_or_gt i n with le | lt
  · exact policy.agree i x y (prefix_eq (policy.mono le x) past)
  · have same := policy.causal n x y (policy.agree n x y past) past
    exact counts.merge policy same (whole.take (List.Perm.of_eq future)) future i lt

/-- Evaluate a statistic of a complete panel and its cumulative order sizes.
The zero branch extends the function to lists of arbitrary length. -/
def evaluate (q : ℕ → Panel m → ℕ) (f : List Vote → (ℕ → ℕ) → ℕ) (xs : List Vote) : ℕ :=
  if h : xs.length = m then f xs (fun i => q i ⟨xs, h⟩) else 0

private theorem same_batch {c : Cutoff} {S : Schedule} {e : ℕ}
    (policy : (c.audit S m e).Policy q) (counts : ByCounts q)
    (f : List Vote → (ℕ → ℕ) → ℕ)
    (sym : ∀ a b : List Vote, a.Perm b → ∀ g, f a g = f b g)
    (n : ℕ) (x : Panel m) (u v : List Vote)
    (len : u.length = q (n + 1) x - q n x) (perm : u.Perm v)
    (ys : List Vote) (rest : ys.length = m - q (n + 1) x) :
    evaluate q f (x.val.take (q n x) ++ (u ++ ys)) =
      evaluate q f (x.val.take (q n x) ++ (v ++ ys)) := by
  let past := x.val.take (q n x)
  have bound (k : ℕ) : q k x ≤ m := policy.bound k x
  have advance := policy.advance n x
  have lp : past.length = q n x := by
    simp only [past, List.length_take, x.property, Nat.min_eq_left (bound n)]
  have ulen : (past ++ u).length = q (n + 1) x := by simp only [List.length_append]; omega
  have vlen : (past ++ v).length = q (n + 1) x := by simpa only [List.length_append,
    perm.length_eq] using ulen
  have fit (b : List Vote) (hb : (past ++ b).length = q (n + 1) x) :
      (past ++ (b ++ ys)).length = m := by
    rw [← List.append_assoc, List.length_append, hb, rest, Nat.add_sub_of_le (bound _)]
  let a : Panel m := ⟨past ++ (u ++ ys), fit u ulen⟩
  let b : Panel m := ⟨past ++ (v ++ ys), fit v vlen⟩
  have pre (w : List Vote) : (past ++ w).take (q n x) = past := by
    simpa only [lp] using List.take_left (l₁ := past) (l₂ := w)
  have post (w : List Vote) (hw : (past ++ w).length = q (n + 1) x) :
      (past ++ (w ++ ys)).drop (q (n + 1) x) = ys := by
    rw [← List.append_assoc, ← hw, List.drop_left]
  have same : x.val.take (q n x) = a.val.take (q n x) := (pre _).symm
  have t := policy.agree n x a same
  have j := policy.causal n x a t same
  have whole : a.val.Perm b.val := (perm.append_right ys).append_left past
  have trace : ∀ i, q i a = q i b := by
    apply trace_perm policy counts n _ _ _ whole
    · rw [← j]
      exact (post u ulen).trans (post v vlen).symm
    · rw [← t]
      exact (pre _).trans (pre _).symm
  rw [evaluate, dite_eq_left (fit u ulen), evaluate, dite_eq_left (fit v vlen)]
  change f a.val (fun i => q i a) = f b.val (fun i => q i b)
  rw [funext trace]
  exact sym _ _ whole _

/-- One exact recurrence for either schedule. The continuation score can
include a terminal histogram indicator, a price or a deadline indicator. -/
theorem dispatch_sum {c : Cutoff} {S : Schedule} {e : ℕ}
    (policy : (c.audit S m e).Policy q) (counts : ByCounts q)
    (f : List Vote → (ℕ → ℕ) → ℕ)
    (sym : ∀ a b : List Vote, a.Perm b → ∀ g, f a g = f b g)
    (n : ℕ) (x : Panel m) :
    let j := q (n + 1) x - q n x
    let k := m - q (n + 1) x
    let F := fun ys => evaluate q f (x.val.take (q n x) ++ ys)
    ∑ xs ∈ words (j + k), F xs =
      ∑ w ∈ range (j + 1), ∑ z ∈ range (j - w + 1),
        ways j w z * ∑ xs ∈ words k, F (block j w z ++ xs) := by
  apply batch
  intro a ha b perm ys hy
  exact same_batch policy counts f sym n x a b (mem_words.mp ha) perm ys
    (mem_words.mp hy)

end Words

/-! ## From a shuffled population to the exact deadline count -/

open Vote Word

variable {N : ℕ}

namespace Panel

theorem orbit_sum (x : Panel N) (f : List Vote → ℕ) :
    ∑ y ∈ x.orbit, f y.val = Words.total f N (x.val.count win) (x.val.count tie) := by
  rw [Words.total, ← sum_filter]
  refine sum_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_ (fun _ _ => rfl)
  · intro y hy
    have p := mem_orbit.mp hy
    exact mem_filter.mpr ⟨mem_words.mpr y.property, p.count_eq _, p.count_eq _⟩
  · intro ys hy
    obtain ⟨len, wins, ties⟩ := mem_filter.mp hy
    have size := mem_words.mp len
    refine ⟨⟨ys, size⟩, mem_orbit.mpr (List.perm_iff_count.mpr ?_), rfl⟩
    intro v
    change ys.count v = _
    have := x.property
    have := counts ys
    have := counts x.val
    cases v <;> omega

theorem orbit_card (x : Panel N) :
    #x.orbit = Words.ways N (x.val.count win) (x.val.count tie) := by
  simpa only [sum_const, smul_eq_mul, mul_one, Words.total, ← card_filter, Words.count] using
    x.orbit_sum (fun _ => 1)

/-- Use any statistic of the first m votes. For the indicator of a missed
deadline the right-hand numerator is precisely `Words.population`. -/
theorem draw_law (x : Panel N) (m : ℕ) (f : List Vote → ℕ) :
    Words.ways N (x.val.count win) (x.val.count tie) *
        ∑ π, f ((x.permute π).val.take m) =
      N.factorial * Words.total (fun xs => f (xs.take m)) N
        (x.val.count win) (x.val.count tie) := by
  rw [← orbit_card, ← orbit_sum]
  exact x.uniform (fun y => f (y.val.take m))

end Panel

/-- A further nonempty order is exactly a deadline miss. The indicator
depends only on endpoints, so it is a valid weight for `Words.dispatch_sum`. -/
def Words.late (r : ℕ) (_ : List Vote) (g : ℕ → ℕ) : ℕ :=
  if g (r + 1) = g r then 0 else 1

theorem Cutoff.required_iff (c : Cutoff) (S : Schedule) {r e : ℕ} (x : Panel m) :
    (c.audit S m 0).required x r ≤ e ↔ c.stop x ≤ c.trace S e r x := by
  rw [trace_eq_greedy]
  exact (c.decision m).required_iff S x

open scoped Classical in
/-- The fraction of ID draws priced above e is exactly the fraction of
population words counted as late. The two denominators are cleared. -/
theorem Cutoff.draw_deadline (c : Cutoff) (S : Schedule) (x : Panel N) (fit : m ≤ N)
    (e r : ℕ) :
    let score := Words.evaluate (c.trace S (m := m) e) (Words.late r)
    Words.ways N (x.val.count win) (x.val.count tie) *
      #{π | (e : ℕ∞) < (c.audit S m 0).required ((x.permute π).sample fit) r} =
    N.factorial * Words.total (fun xs => score (xs.take m)) N
      (x.val.count win) (x.val.count tie) := by
  intro score
  rw [← Panel.draw_law, card_filter]
  congr 1
  apply sum_congr rfl
  intro π _
  let y := (x.permute π).sample fit
  change (if (e : ℕ∞) < (c.audit S m 0).required y r then 1 else 0) = score y.val
  rw [show score y.val = Words.late r y.val (fun i => c.trace S e i y) from
    dite_eq_left y.property]
  simp only [Words.late, trace_stops_iff, ← required_iff, lt_iff_not_ge, ite_not]

end SameVerdict
