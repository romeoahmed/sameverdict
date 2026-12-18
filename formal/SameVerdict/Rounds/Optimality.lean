module

public import Mathlib.Basic.Real.Basic
public import SameVerdict.Counting.Population

/-!
# Minimax round costs for buyers who choose IDs

On each histogram a change of query order permutes the assignments.
This transfers the pathwise deadline comparison to any cost that increases
with delay. A cost may depend on the verdict, for example a penalty for
a late approval. The last two results concern the bill itself.
-/

@[expose] public section

namespace SameVerdict

open Finset

variable {α V : Type} {m e : ℕ} {s : Finset (Word α m)}

/-- The largest mean over a finite family of histograms. Each representative
selects a uniform shuffle. Repeating a histogram does not affect the maximum. -/
noncomputable def worstMean (s : Finset (Word α m)) (family : s.Nonempty)
    (f : Word α m → ℝ) : ℝ :=
  s.sup' family fun x => (∑ y ∈ x.orbit, f y) / #x.orbit

theorem worstMean_le_iff {family : s.Nonempty} {f : Word α m → ℝ} {a : ℝ} :
    worstMean s family f ≤ a ↔ ∀ x ∈ s, ∑ y ∈ x.orbit, f y ≤ #x.orbit * a := by
  rw [worstMean, sup'_le_iff]
  apply forall_congr'
  intro x
  have pos : (0 : ℝ) < #x.orbit := by exact_mod_cast card_pos.mpr x.orbit_nonempty
  rw [div_le_iff₀ pos, mul_comm]

namespace Order

variable (O : Order α m) (D : Decision α V m)
  {p : Fin m → ℕ} {S : Schedule} {q : ℕ → Word α m → ℕ}

/-- Compare total cost on a permutation-closed support. `R` records the
competitor's completion round on each public assignment. -/
theorem round_sum (closed : PermutationClosed s)
    (sorted : Monotone p) (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (R : Word α m → ℕ) (exact : ∀ x, O.Forced D x (q (R (O.place x)) x))
    (f : V → ℕ → ℝ) (mono : ∀ v, Monotone (f v)) :
    ∑ x ∈ s, f (D.verdict x) (D.rounds S x e) ≤ ∑ x ∈ s, f (D.verdict x) (R x) := by
  rw [← O.uniform closed (fun x => f (D.verdict x) (R x))]
  apply sum_le_sum
  intro x _
  rw [D.invariant (O.perm x)]
  exact mono _ ((D.rounds_le_iff S).mpr (O.deadline D sorted price policy paid x _ (exact x)))

/-- One policy minimizes the worst mean for every family of histograms
and every nondecreasing round cost, even against buyers choosing IDs. -/
theorem minimax (family : s.Nonempty)
    (sorted : Monotone p) (price : ∀ t ≤ m, S.price t = bill p t)
    (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, bill (p ∘ O.ids x) (q n x) ≤ S.price (D.stop (O.place x)) + e)
    (R : Word α m → ℕ) (exact : ∀ x, O.Forced D x (q (R (O.place x)) x))
    (f : V → ℕ → ℝ) (mono : ∀ v, Monotone (f v)) :
    worstMean s family (fun x => f (D.verdict x) (D.rounds S x e)) ≤
      worstMean s family (fun x => f (D.verdict x) (R x)) := by
  refine worstMean_le_iff.mpr fun x hx => ?_
  exact (O.round_sum D x.orbit_closed sorted price policy paid R exact f mono).trans
    (worstMean_le_iff.mp le_rfl x hx)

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
