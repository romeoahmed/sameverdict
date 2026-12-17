module

public import SameVerdict.Counting.Benchmark
public import SameVerdict.Order
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin

/-!
# From a uniform permutation of IDs to the population dynamic program

Draw m units by shuffling all N IDs and taking the first m. The remaining
positions affect the count of placements, never the scheduler. An orbit
sum proves that the benchmark's word denominator gives the same law.
-/

@[expose] public section

namespace SameVerdict

open Finset Vote SameVerdict.Order Word

variable {N m : ℕ}

namespace Panel

/-- Public placements having exactly the histogram of x. -/
def orbit (x : Panel N) := {y ∈ panels N | y.val.Perm x.val}

@[simp] theorem mem_orbit {x y : Panel N} : y ∈ x.orbit ↔ y.val.Perm x.val := by
  simp [orbit]

theorem orbit_closed (x : Panel N) : PermutationClosed x.orbit := by
  intro y hy z perm
  exact mem_orbit.mpr (perm.trans (mem_orbit.mp hy))

theorem orbit_nonempty (x : Panel N) : x.orbit.Nonempty :=
  ⟨x, mem_orbit.mpr (List.Perm.refl _)⟩

private theorem positions (x : Panel N) (v : Vote) :
    Fintype.card {i // read x i = v} = x.val.count v := by
  let f (a : Vote) := if a = v then 1 else 0
  have count (xs : List Vote) : xs.count v = (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => by_cases eq : a = v <;> simp [f, ih, eq, Nat.add_comm]
  rw [Fintype.card_subtype, card_filter, count, ← list_read x, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Matching the positions of each of the three symbols gives a single
permutation of IDs realizing any placement with the same counts. -/
private theorem reindex {x y : Panel N} (perm : y.val.Perm x.val) :
    ∃ π : Equiv.Perm (Fin N), read y = read x ∘ π := by
  let matchVote (v : Vote) : {i // read y i = v} ≃ {i // read x i = v} :=
    Fintype.equivOfCardEq (by rw [positions, positions, perm.count_eq])
  exact ⟨Equiv.ofFiberEquiv matchVote, funext fun i => (Equiv.ofFiberEquiv_map matchVote i).symm⟩

/-- Read a fixed population in the indicated public ID order. -/
def permute (x : Panel N) (π : Equiv.Perm (Fin N)) : Panel N :=
  ⟨List.ofFn (read x ∘ π), List.length_ofFn⟩

theorem rearrange (x : Panel N) (π : Equiv.Perm (Fin N)) (f : Panel N → ℕ) :
    ∑ y ∈ x.orbit, f (y.permute π) = ∑ y ∈ x.orbit, f y :=
  uniform ⟨fun _ => π.symm, fun _ _ _ _ => rfl⟩ (x.orbit_closed) f

theorem same_law {x y : Panel N} (perm : y.val.Perm x.val) (f : Panel N → ℕ) :
    ∑ π, f (y.permute π) = ∑ π, f (x.permute π) := by
  obtain ⟨σ, eq⟩ := reindex perm
  simp only [permute, eq]
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun π => f (x.permute π)

/-- The average over public ID orders equals the average over distinct words. -/
theorem uniform (x : Panel N) (f : Panel N → ℕ) :
    #x.orbit * ∑ π, f (x.permute π) = N.factorial * ∑ y ∈ x.orbit, f y := by
  calc
    _ = ∑ y ∈ x.orbit, ∑ π, f (y.permute π) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun y hy => (same_law (mem_orbit.mp hy) f).symm
    _ = _ := by
      rw [sum_comm]
      simp only [rearrange, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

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

/-- The ordered panel, frozen before any ID is purchased. -/
def sample (x : Panel N) (fit : m ≤ N) : Panel m :=
  ⟨x.val.take m, by simp [x.property, fit]⟩

private def replaceSample (O : Order Vote m) (fit : m ≤ N) (x : Panel N) : Panel N :=
  ⟨(O.place (x.sample fit)).val ++ x.val.drop m, by
    rw [List.length_append, (O.place _).property, List.length_drop, x.property,
      Nat.add_sub_of_le fit]⟩

private theorem sample_eq (O : Order Vote m) (fit : m ≤ N) (x : Panel N) :
    (replaceSample O fit x).sample fit = O.place (x.sample fit) ∧
      (replaceSample O fit x).val.drop m = x.val.drop m := by
  let y := O.place (x.sample fit)
  constructor
  · apply Subtype.ext
    exact (show (y.val ++ x.val.drop m).take m = y.val by
      simpa only [y.property] using List.take_left (l₁ := y.val) (l₂ := x.val.drop m))
  · change (y.val ++ x.val.drop m).drop m = x.val.drop m
    simpa only [y.property] using List.drop_left (l₁ := y.val) (l₂ := x.val.drop m)

/-- A buyer's adaptive reordering of just the drawn panel also preserves
the population histogram. No independence from the draw of IDs is needed. -/
theorem uniform_sample (x : Panel N) (fit : m ≤ N) (O : Order Vote m) (f : Panel m → ℕ) :
    ∑ y ∈ x.orbit, f (O.place (y.sample fit)) = ∑ y ∈ x.orbit, f (y.sample fit) := by
  have inj : Function.Injective (replaceSample O fit) := by
    intro a b eq
    have prefixEq := O.injective ((sample_eq O fit a).1.symm.trans
      (eq.symm ▸ (sample_eq O fit b).1))
    have rest : a.val.drop m = b.val.drop m := by
      rw [← (sample_eq O fit a).2, ← (sample_eq O fit b).2, eq]
    have first : a.val.take m = b.val.take m := congrArg Subtype.val prefixEq
    exact Subtype.ext (by
      rw [← List.take_append_drop m a.val, ← List.take_append_drop m b.val, rest, first])
  have perm (y : Panel N) : (replaceSample O fit y).val.Perm y.val :=
    ((O.perm (y.sample fit)).append_right (y.val.drop m)).trans
      (List.Perm.of_eq (List.take_append_drop _ _))
  simpa only [(sample_eq O fit _).1] using
    x.orbit_closed.transport _ inj perm (fun y => f (sample y fit))

/-- Average over assignments *after* fixing the ID permutation. A competitor
may depend on that permutation, but its worst placement is at least as costly
as the baseline on any placement. Loss may be a miss indicator or a bill. -/
theorem worst_assignment (x : Panel N) (fit : m ≤ N)
    (O : Equiv.Perm (Fin N) → Order Vote m)
    (loss : Panel m → ℕ) (cost : Equiv.Perm (Fin N) → Panel m → ℕ)
    (dominates : ∀ π y, loss y ≤ cost π ((O π).place y)) :
    ∃ z ∈ x.orbit, ∑ π, loss ((x.permute π).sample fit) ≤
      ∑ π, cost π ((z.permute π).sample fit) := by
  by_contra! worse
  have strict := sum_lt_sum_of_nonempty x.orbit_nonempty worse
  rw [sum_comm, sum_const, smul_eq_mul, x.uniform (fun y => loss (y.sample fit))] at strict
  have bound (π : Equiv.Perm (Fin N)) :
      ∑ y ∈ x.orbit, loss (y.sample fit) ≤ ∑ y ∈ x.orbit, cost π ((y.permute π).sample fit) := by
    rw [x.rearrange π (fun y => cost π (y.sample fit)), ← x.uniform_sample fit (O π) (cost π)]
    exact sum_le_sum fun _ _ => dominates _ _
  refine strict.not_ge ?_
  simpa only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] using
    sum_le_sum (s := univ) fun π _ => bound π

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

/-- In particular no fresh-ID buyer improves the worst-assignment deadline
risk. Price order and universal correctness are required inside each draw. -/
theorem Cutoff.sample_minimax (c : Cutoff) (S : Schedule) (x : Panel N) (fit : m ≤ N)
    {e r : ℕ} {p : Fin m → ℕ} (sorted : Monotone p)
    (price : ∀ t ≤ m, S.price t = bill p t)
    (O : Equiv.Perm (Fin N) → Order Vote m) (q : Equiv.Perm (Fin N) → ℕ → Panel m → ℕ)
    (policy : ∀ π, (c.audit S m e).Policy (q π))
    (paid : ∀ π n y, bill (p ∘ (O π).ids y) (q π n y) ≤ S.price (c.stop ((O π).place y)) + e)
    (success : Equiv.Perm (Fin N) → Panel m → Bool)
    (exact : ∀ π y, success π ((O π).place y) = true → (O π).Forced (c.decision m) y (q π r y)) :
    ∃ z ∈ x.orbit, #{π | success π ((z.permute π).sample fit) = false} ≥
      #{π | let y := (x.permute π).sample fit; c.trace S e r y < c.stop y} := by
  simp only [card_filter]
  apply x.worst_assignment fit O
    (fun y => if c.trace S e r y < c.stop y then 1 else 0)
    (fun π z => if success π z = false then 1 else 0)
  intro π y
  by_cases h : success π ((O π).place y) = true
  · have done := (O π).stop_necessary (c.decision m) y (exact π y h)
    have met : c.stop y ≤ c.trace S e r y := by
      rw [c.trace_eq_greedy]
      exact (O π).deadline (c.decision m) sorted price (policy π) (paid π) y r done
    simp [not_lt.mpr met]
  · rw [ite_eq_left (Bool.eq_false_iff.mpr h)]
    split <;> decide

end SameVerdict
