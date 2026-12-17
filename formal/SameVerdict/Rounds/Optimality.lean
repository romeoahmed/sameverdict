module

public import SameVerdict.Order
public import SameVerdict.Rounds.Mean

/-!
# Prices, arbitrary ID choices and shuffled inputs

Transfer the prefix bounds to buyers who may choose any fresh ID. A separate
argument treats buyers required only to minimize their mean bill.
-/

@[expose] public section

namespace SameVerdict

open Finset Vote

variable {m e : ℕ}

namespace Order

section Cutoffs

variable (O : Order Vote m) (c : Cutoff) {s : Finset (Panel m)}
  {q : ℕ → Panel m → ℕ}

/-- Uniformly permuting a histogram makes the query stream uniform too.
R records the competitor's completion round on each public placement. -/
theorem round_sum (closed : PermutationClosed s)
    (policy : (c.audit (Schedule.unit m) m e).Policy q)
    (paid : ∀ n x, q n x ≤ c.stop (O.place x) + e)
    (R : Panel m → ℕ) (exact : ∀ x, O.Forced (c.decision m) x (q (R (O.place x)) x)) :
    ∑ x ∈ s, (c.rounds x e : ℝ) ≤ ∑ x ∈ s, (R x : ℝ) := by
  rw [← O.uniform closed (fun x => (R x : ℝ))]
  apply sum_le_sum
  intro x _
  rw [Nat.cast_le, c.rounds_le_iff, Cutoff.bought, c.trace_eq_greedy]
  refine O.deadline (c.decision m) (p := fun _ => 1) (fun _ _ _ => le_rfl)
    (fun _ le => (bill_one le).symm) policy ?_ x _ (O.stop_necessary (c.decision m) x (exact x))
  intro n y
  change bill (fun _ : Fin m => 1) (q n y) ≤ c.stop (O.place y) + e
  rw [bill_one (show q n y ≤ m from policy.bound _ _)]
  exact paid n y

/-- A single nonempty histogram supplies the logarithmic lower bound even
if the buyer can optimize the query order. -/
theorem minimax_lower {δ : ℝ} (hd : 0 < δ) (rate : δ ≤ c.rate m) (budget : e < m)
    (policy : (c.audit (Schedule.unit m) m e).Policy q)
    (paid : ∀ n x, q n x ≤ c.stop (O.place x) + e)
    (R : Panel m → ℕ) (exact : ∀ x, O.Forced (c.decision m) x (q (R (O.place x)) x)) :
    (c.criticalSet m).card *
        (c.logRounds m e - (Real.log (Cutoff.factor δ 0) + 3 / (e + 1 : ℕ)) / δ)
      ≤ ∑ x ∈ c.criticalSet m, (R x : ℝ) := by
  have closed := c.critical_closed m
  exact (c.lower_mean hd rate budget closed (fun x => (c.mem_criticalSet x).mp)).trans
    (O.round_sum c closed policy paid R exact)

end Cutoffs

variable {α V : Type} (O : Order α m) (D : Decision α V m)
  {p : Fin m → ℕ} {S : Schedule} {q : ℕ → Word α m → ℕ}

/-- Without a bill cap, compare the mean of any increasing cost statistic.
Taking indicator functions gives the corresponding quantile comparison. -/
theorem cost_sum (s : Finset (Word α m)) (sorted : Monotone p) (t : Word α m → ℕ)
    (exact : ∀ x, O.Forced D x (t x)) (f : ℕ → ℝ) (mono : Monotone f) :
    ∑ x ∈ s, f (bill p (D.stop x)) ≤ ∑ x ∈ s, f (bill (p ∘ O.ids x) (t x)) :=
  sum_le_sum fun x _ => mono (O.cost_lower D sorted x (exact x))

/-- Under a full-support law on streams, equality in mean price forces
the serial price on every stream. This gives a zero-allowance legal policy
in query order, even when no pathwise condition was imposed on the buyer. -/
theorem legal_of_mean (sorted : Monotone p) (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S 0).Policy q) (s : Finset (Word α m)) (full : ∀ x, x ∈ s)
    (t : Word α m → ℕ) (last : ∀ n x, q n x ≤ t x) (exact : ∀ x, O.Forced D x (t x))
    (w : Word α m → ℝ) (positive : ∀ x, 0 < w x)
    (minimizes : ∑ x ∈ s, w x * bill (p ∘ O.ids x) (t x) ≤
      ∑ x ∈ s, w x * bill p (D.stop x)) :
    (D.audit S 0).Legal q := by
  have bound (x : Word α m) (_ : x ∈ s) :
      w x * bill p (D.stop x) ≤ w x * bill (p ∘ O.ids x) (t x) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (O.cost_lower D sorted x (exact x))) (positive x).le
  have eq := (sum_eq_sum_iff_of_le bound).mp (le_antisymm (sum_le_sum bound) minimizes)
  refine ⟨policy, fun n x => ?_⟩
  have same : bill p (D.stop x) = bill (p ∘ O.ids x) (t x) :=
    Nat.cast_injective (mul_left_cancel₀ (positive x).ne' (eq x (full x)))
  change S.price (q n x) ≤ S.price (D.stop x) + 0
  rw [add_zero, price _ (policy.bound n x), price _ (D.stop_le x), same]
  exact (bill_mono p (last n x)).trans (cheapest sorted _ _)

end Order
end SameVerdict
