module

public import SameVerdict.Schedule

/-!
# Putting a certificate back in public order

A buyer knows the first t answers in query order. Some queried IDs may lie
outside the first k public positions. We can copy those answers into this
prefix, while leaving the observed positions themselves untouched.

At zero allowance a pivotal letter forces every new ID into that same
prefix. The converse rearranges a public certificate to start with the
answers already purchased.
-/

@[expose] public section

namespace SameVerdict.Word

variable {α : Type} {m t k : Nat}

def read (x : Word α m) (i : Fin m) : α := x.val[i.val]'(by rw [x.property]; exact i.isLt)

def write (x : Word α m) (i : Fin m) (a : α) : Word α m :=
  ⟨x.val.set i.val a, by simp [x.property]⟩

def ofFn (f : Fin m → α) : Word α m := ⟨List.ofFn f, List.length_ofFn⟩

theorem read_ofFn (f : Fin m → α) (i : Fin m) : read (ofFn f) i = f i := by
  simp [ofFn, read]

theorem list_read (x : Word α m) : List.ofFn (read x) = x.val := by
  obtain ⟨xs, rfl⟩ := x
  exact List.ofFn_getElem

theorem agree {x y : Word α m} :
    x.val.take t = y.val.take t ↔ ∀ i : Fin m, i.val < t → read x i = read y i := by
  constructor
  · intro eq i lt
    have h := congrArg (fun xs => xs[i.val]?) eq
    simpa only [List.getElem?_take, ite_eq_left lt, List.getElem?_eq_getElem
      (show i.val < x.val.length by rw [x.property]; exact i.isLt),
      List.getElem?_eq_getElem (show i.val < y.val.length by rw [y.property]; exact i.isLt),
      Option.some.injEq, read] using h
  · intro h
    refine List.ext_getElem (by simp [x.property, y.property]) ?_
    intro i hi _
    rw [List.getElem_take, List.getElem_take]
    rw [List.length_take, x.property] at hi
    exact h ⟨i, by omega⟩ (show i < t by omega)

private def exchange (a b i : Fin m) :=
  if i = a then b else if i = b then a else i

private theorem exchange_perm (x : Word α m) (a b : Fin m) (ha : a.val < k) (hb : b.val < k) :
    ((ofFn (read x ∘ exchange a b)).val.take k).Perm (x.val.take k) := by
  have i : a.val < (x.val.take k).length := by rw [List.length_take, x.property]; omega
  have j : b.val < (x.val.take k).length := by rw [List.length_take, x.property]; omega
  have eq : (ofFn (read x ∘ exchange a b)).val =
      (x.val.set a.val (read x b)).set b.val (read x a) := by
    refine List.ext_getElem (by simp [ofFn, x.property]) ?_
    intro u hu _
    have lt : u < m := by simpa [ofFn] using hu
    simp only [ofFn, List.getElem_ofFn, Function.comp_apply, List.getElem_set, read, exchange,
      ← Fin.val_inj]
    grind
  rw [eq, List.take_set, List.take_set]
  simpa only [List.getElem_take, read] using List.set_set_perm i j

/-- Fit a partial assignment inside the first k slots. Each swap fixes
one more requested slot without disturbing any slot already fixed. -/
private theorem align (ids : Fin m → Fin m) (fresh : Function.Injective ids)
    (le : t ≤ k) (fit : k ≤ m) :
    ∃ p : Fin m → Fin m, Function.Injective p ∧ (∀ i, i.val < k → (p i).val < k) ∧
      (∀ x : Word α m, ((ofFn (read x ∘ p)).val.take k).Perm (x.val.take k)) ∧
      ∀ i : Fin m, i.val < t → (ids i).val < k → p (ids i) = i := by
  induction t with
  | zero =>
    refine ⟨id, fun _ _ h => h, fun _ h => h, ?_, fun _ h => by omega⟩
    intro x
    simp [ofFn, Function.comp_def, list_read]
  | succ n ih =>
    obtain ⟨p, inj, within, perm, fixed⟩ := ih (by omega)
    let i : Fin m := ⟨n, by omega⟩
    have earlier {j : Fin m} (lt : j.val < n + 1) (ne : j ≠ i) : j.val < n :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun eq => ne (Fin.ext eq))
    by_cases inside : (ids i).val < k
    · let a := p (ids i)
      let f := exchange a i
      have left : Function.LeftInverse f f := by
        intro u
        simp only [f, exchange]
        split <;> split <;> simp_all
      have small : a.val < k := within _ inside
      refine ⟨f ∘ p, left.injective.comp inj, ?_, ?_, ?_⟩
      · intro j hj
        have := within j hj
        change (exchange a i (p j)).val < k
        unfold exchange
        split
        · exact le
        · split <;> assumption
      · intro x
        have h := perm (ofFn (read x ∘ f))
        simp only [Function.comp_def, read_ofFn] at h
        exact h.trans (exchange_perm x a i small le)
      · intro j hj hk
        by_cases eq : j = i
        · subst j
          simp [a, f, exchange]
        have prev := fixed j (earlier hj eq) hk
        have ne : j ≠ a := fun h => eq (fresh (inj (prev.trans h)))
        simp [prev, f, exchange, eq, ne]
    · refine ⟨p, inj, within, perm, ?_⟩
      intro j hj hk
      have ne : j ≠ i := fun eq => inside (eq ▸ hk)
      exact fixed j (earlier hj ne) hk

/-- A certificate in the first k responses can be realized in the first k
public positions, subject to all t already purchased answers. -/
private theorem place_prefix (x original : Word α m) (ids : Fin m → Fin m)
    (fresh : Function.Injective ids) (placed : ∀ i, read original (ids i) = read x i)
    (le : t ≤ k) (fit : k ≤ m) :
    ∃ z : Word α m, (z.val.take k).Perm (x.val.take k) ∧
      ∀ i : Fin m, i.val < t → read z (ids i) = read x i := by
  obtain ⟨p, _, _, perm, fixed⟩ := align (α := α) ids fresh le fit
  let z := ofFn fun i => if i.val < k then read x (p i) else read original i
  refine ⟨z, ?_, ?_⟩
  · have eq : z.val.take k = (ofFn (read x ∘ p)).val.take k := by
      apply agree.mpr
      intro i hi
      simp [z, read_ofFn, hi]
    rw [eq]
    exact perm x
  · intro i hi
    simp only [z, read_ofFn]
    split
    · rw [fixed i hi (by assumption)]
    · exact placed i

/-- Read any compatible public assignment in query order, preserving the
observed answers. At i the next ID is fixed before response i is read. -/
private theorem follow (ids : Word α m → Fin m → Fin m)
    (causal : ∀ (i : Fin m) x y, x.val.take i = y.val.take i → ids x i = ids y i)
    (x z : Word α m) (given : ∀ i : Fin m, i.val < t → read z (ids x i) = read x i) :
    ∃ y : Word α m, x.val.take t = y.val.take t ∧ ∀ i, read z (ids y i) = read y i := by
  have extend (n : Nat) (le : n ≤ m) :
      ∃ y : Word α m, x.val.take t = y.val.take t ∧
        ∀ i : Fin m, i.val < n → read z (ids y i) = read y i := by
    induction n with
    | zero => exact ⟨x, rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    | succ n ih =>
      by_cases known : n < t
      · exact ⟨x, rfl, fun i hi => given i (Nat.lt_of_lt_of_le hi known)⟩
      obtain ⟨y, keep, valid⟩ := ih (by omega)
      let i : Fin m := ⟨n, le⟩
      let w := y.write i (read z (ids y i))
      have same : y.val.take n = w.val.take n :=
        (List.take_set_of_le (Nat.le_refl n)).symm
      refine ⟨w, keep.trans (prefix_eq (Nat.le_of_not_lt known) same), ?_⟩
      intro j hj
      rw [← causal j y w (prefix_eq (Nat.le_of_lt_succ hj) same)]
      by_cases lt : j.val < n
      · exact (valid j lt).trans (agree.mp same j lt)
      have eq : j = i := Fin.ext (show j.val = n by omega)
      subst j
      simp [w, write, read, i]
  obtain ⟨y, keep, valid⟩ := extend m (Nat.le_refl _)
  exact ⟨y, keep, fun i => valid i i.isLt⟩

/-- Pull the public completion back through the buyer's own choices.
Only IDs already purchased constrain it. A single completion need not
work for all query orders. -/
theorem transfer (ids : Word α m → Fin m → Fin m) (place : Word α m → Word α m)
    (fresh : ∀ x, Function.Injective (ids x)) (onto : ∀ x, Function.Surjective (ids x))
    (causal : ∀ (i : Fin m) x y, x.val.take i = y.val.take i → ids x i = ids y i)
    (placed : ∀ x i, read (place x) (ids x i) = read x i)
    (x : Word α m) (le : t ≤ k) (fit : k ≤ m) :
    ∃ y : Word α m, x.val.take t = y.val.take t ∧
      ((place y).val.take k).Perm (x.val.take k) := by
  obtain ⟨z, perm, consistent⟩ := place_prefix x (place x) (ids x) (fresh x) (placed x) le fit
  obtain ⟨y, eq, valid⟩ := follow ids causal x z consistent
  have same : read (place y) = read z := by
    funext j
    obtain ⟨i, rfl⟩ := onto y j
    exact (placed y i).trans (valid i).symm
  refine ⟨y, eq, ?_⟩
  rwa [← list_read (place y), same, list_read]

/-- Replacing equal letters commutes with permutation. -/
private theorem replace_perm {x y : Word α m} {i j : Fin m} (p : x.val.Perm y.val)
    (eq : read x i = read y j) (v : α) :
    (x.val.set i.val v).Perm (y.val.set j.val v) := by
  have rotate (z : Word α m) (k : Fin m) :
      (read z k :: z.val.set k.val v).Perm (v :: z.val) := by
    have fit : k.val < z.val.length := by rw [z.property]; exact k.isLt
    rw [List.set_eq_take_append_cons_drop, ite_eq_left fit]
    refine (List.perm_middle.cons _).trans ((List.Perm.swap _ _ _).trans
      ((List.perm_middle.symm.trans (List.Perm.of_eq ?_)).cons _))
    exact (congrArg (z.val.take k.val ++ ·) (List.getElem_cons_drop fit)).trans
      (List.take_append_drop _ _)
  have left := rotate x i
  rw [eq] at left
  exact List.Perm.cons_inv (left.trans ((p.cons v).trans (rotate y j).symm))

end SameVerdict.Word

namespace SameVerdict.Decision

/-- The public cap suffices to compete with a prefix buyer in query order.
It is enough to transport each decisive prefix separately, preserving
the responses already bought. -/
theorem deadline_of_transfer {α V : Type} {m e : Nat} (D : Decision α V m) (S : Schedule)
    (place : Word α m → Word α m)
    (transfer : ∀ (x : Word α m) {t k : Nat}, t ≤ k → k ≤ m →
      ∃ y : Word α m, x.val.take t = y.val.take t ∧
        ((place y).val.take k).Perm (x.val.take k))
    {q : Nat → Word α m → Nat} (policy : (D.audit S e).Policy q)
    (paid : ∀ n x, S.price (q n x) ≤ S.price (D.stop (place x)) + e)
    (x : Word α m) (r : Nat) (done : D.stop x ≤ q r x) :
    D.stop x ≤ (D.audit S e).greedy r x := by
  let A := D.audit S e
  apply Classical.byContradiction
  intro miss
  have blocked := A.barrier_of_miss (mt (D.decided_iff S).mp miss)
  refine A.blocked (q := fun n => q n x) (policy.start x) ?_ blocked
    ((D.decided_iff S).mpr done)
  intro n pending
  refine ⟨policy.bound _ _, policy.batch _ _, ?_⟩
  intro z agree
  have openZ : q n x < D.stop z :=
    Nat.lt_of_not_ge (mt (D.decided_iff S).mpr (mt (A.decided_congr agree).mpr pending))
  obtain ⟨y, eq, perm⟩ := transfer z (Nat.le_of_lt openZ) (D.stop_le z)
  have pre : x.val.take (q n x) = y.val.take (q n x) := Eq.trans agree eq
  have same := policy.causal n x y (policy.agree n x y pre) pre
  rw [same]
  exact Nat.le_trans (paid _ _) (Nat.add_le_add_right
    (S.mono (D.stop_of_perm (Nat.le_refl (D.stop z)) perm.symm)) e)

open Word

variable {α V : Type} {m : Nat} (D : Decision α V m)

/-- A single replacement in position i can change the verdict. -/
def Pivotal (x : Word α m) (i : Fin m) : Prop :=
  ∃ a, D.verdict x ≠ D.verdict (x.write i a)

theorem pivotal_before_stop {x : Word α m} {i : Fin m} (pivot : D.Pivotal x i) :
    i.val < D.stop x := by
  obtain ⟨a, diff⟩ := pivot
  exact Nat.lt_of_not_ge fun le =>
    diff (D.stop_le_iff.mp (Nat.le_refl _) _ (List.take_set_of_le le).symm)

theorem pivotal_perm {x y : Word α m} {i j : Fin m} (pivot : D.Pivotal x i)
    (perm : y.val.Perm x.val) (same : read y j = read x i) : D.Pivotal y j := by
  obtain ⟨a, diff⟩ := pivot
  exact ⟨a, fun eq => diff ((D.invariant perm).symm.trans
    (eq.trans (D.invariant (Word.replace_perm perm same a))))⟩

/-- Any as-yet unread position before the earliest possible stop can be
pivotal on a completion attaining precisely that stop. -/
theorem pivotal_at_earliest (x : Word α m) {t : Nat} (i : Fin m)
    (start : t ≤ i.val) (lt : i.val < D.earliest x t) :
    ∃ u, x.val.take t = u.val.take t ∧ D.stop u = D.earliest x t ∧ D.Pivotal u i := by
  obtain ⟨y, same, hit⟩ := D.earliest_attained x t
  let j : Fin m := ⟨D.stop y - 1, by have := D.stop_le y; omega⟩
  have last : j.val + 1 = D.stop y := by dsimp [j]; omega
  -- Restore the last letter of a shortest certificate on a dissenting completion.
  have openY : ¬ D.stop y ≤ j.val := by omega
  rw [D.stop_le_iff] at openY
  obtain ⟨z, agree, diff⟩ := Classical.not_forall.mp openY |>.imp fun _ h => Classical.not_imp.mp h
  let w := z.write j (read y j)
  have pre : y.val.take (D.stop y) = w.val.take (D.stop y) := by
    rw [← last, List.take_succ_eq_append_getElem (by rw [y.property]; exact j.isLt),
      List.take_succ_eq_append_getElem (by rw [w.property]; exact j.isLt)]
    simp only [w, Word.write, List.getElem_set_self, List.take_set_of_le (Nat.le_refl _),
      agree, Word.read]
  have pivot : D.Pivotal w j := by
    have undo : w.write j (read z j) = z := Subtype.ext (by
      simp only [w, Word.write, List.set_set, Word.read, List.set_getElem_self])
    exact ⟨read z j, by rw [undo, ← D.stop_le_iff.mp (Nat.le_refl _) w pre]; exact diff⟩
  -- Move that pivotal letter to i, preserving the observed prefix.
  let u := ofFn (read w ∘ exchange i j)
  have obs : x.val.take t = u.val.take t := by
    refine same.trans ((prefix_eq (by omega) pre).trans (Word.agree.mpr ?_))
    intro k hk
    have ki : k ≠ i := by intro h; subst k; omega
    have kj : k ≠ j := by intro h; subst k; omega
    simp [u, read_ofFn, exchange, ki, kj]
  have full : u.val.Perm w.val := by
    simpa only [List.take_of_length_le (Nat.le_of_eq u.property),
      List.take_of_length_le (Nat.le_of_eq w.property)] using
      (show (u.val.take m).Perm (w.val.take m) from exchange_perm w i j i.isLt j.isLt)
  have done : D.stop u ≤ D.stop y :=
    D.stop_of_perm (D.stop_of_perm (Nat.le_refl _) (List.Perm.of_eq pre))
      (exchange_perm w i j (by omega) (by omega)).symm
  exact ⟨u, obs, Nat.le_antisymm (hit ▸ done) (D.earliest_le obs),
    D.pivotal_perm pivot full (by simp [u, read_ofFn, exchange])⟩

/-- If placement never delays a decision, each ID fixed by the observed
prefix must be inside the earliest possible stop, for as many positions
as one can buy without overspending. -/
theorem id_bound (place : Word α m → Word α m)
    (perm : ∀ y, (place y).val.Perm y.val)
    (early : ∀ y, D.stop (place y) ≤ D.stop y)
    (x : Word α m) {t : Nat} (i p : Fin m) (start : t ≤ i.val) (lt : i.val < D.earliest x t)
    (fixed : ∀ y : Word α m, x.val.take t = y.val.take t → read (place y) p = read y i) :
    p.val < D.earliest x t := by
  obtain ⟨y, same, hit, pivot⟩ := D.pivotal_at_earliest x i start lt
  have publicPivot := D.pivotal_perm pivot (perm y) (fixed y same)
  exact Nat.lt_of_lt_of_le (D.pivotal_before_stop publicPivot) (hit ▸ early y)

section

variable {x z : Word α m} (ids back : Fin m → Fin m)
  (left : Function.LeftInverse back ids) (right : Function.LeftInverse ids back)
  (placed : ∀ i, read z (ids i) = read x i)

include left right in
/-- Move the observed answers to the front of any containing certificate. -/
private theorem earliest_of_subset {t : Nat} (le : t ≤ D.stop z)
    (inside : ∀ i : Fin m, i.val < t → (ids i).val < D.stop z ∧ read z (ids i) = read x i) :
    D.earliest x t ≤ D.stop z := by
  obtain ⟨p, _, _, perm, fixed⟩ := Word.align (α := α) back right.injective
    (Nat.le_refl _) (D.stop_le z)
  let y := ofFn (read z ∘ p)
  refine D.earliest_le_iff.mpr ⟨y, Word.agree.mpr ?_, D.stop_of_perm (Nat.le_refl _) (perm z).symm⟩
  intro i hi
  obtain ⟨small, val⟩ := inside i hi
  have eq := fixed (ids i) small (by rw [left i]; omega)
  rw [left i] at eq
  simp only [y, read_ofFn, Function.comp_apply, eq, val]

include left right placed

/-- Conversely the local ID rule keeps every purchase inside the public
serial prefix. This direction needs no price order. -/
theorem within_stop
    (rule : ∀ i : Fin m, i.val < D.stop x → (ids i).val < D.earliest x i.val) :
    ∀ i : Fin m, i.val < D.stop x → (ids i).val < D.stop z := by
  have go (t : Nat) (le : t ≤ D.stop x) :
      t ≤ D.stop z ∧ ∀ i : Fin m, i.val < t → (ids i).val < D.stop z := by
    induction t with
    | zero => exact ⟨Nat.zero_le _, fun _ h => by omega⟩
    | succ t ih =>
      obtain ⟨bound, before⟩ := ih (by omega)
      have fit := D.earliest_of_subset ids back left right bound
        (fun i hi => ⟨before i hi, placed i⟩)
      refine ⟨Nat.lt_of_lt_of_le (D.open_earliest le) fit, fun i hi => ?_⟩
      have near := (D.staircase x (show i.val ≤ t by omega)).1
      exact Nat.lt_of_lt_of_le (rule i (by omega)) (Nat.le_trans near fit)
  exact (go _ (Nat.le_refl _)).2

end

/-- At zero allowance, each query stream stops at the public serial count
and obeys the local ID rule (the conclusion of `Order.zero_ids`). If a whole
block is committed at once, unlimited-capacity greedy covers the buyer's
purchases on the very same assignment until greedy finishes. -/
theorem covers_ids (ids : Word α m → Fin m → Fin m) (place : Word α m → Word α m)
    (t : Word α m → Nat)
    (zero : ∀ y, D.stop y = t y ∧ t y = D.stop (place y) ∧
      ∀ i : Fin m, i.val < t y → (ids y i).val < D.earliest y i.val)
    {q : Nat → Word α m → Nat} (policy : (D.audit (Schedule.unit m) 0).Policy q)
    (last : ∀ n y, q n y ≤ t y)
    (committed : ∀ n (x y : Word α m), x.val.take (q n x) = y.val.take (q n x) →
      ∀ i : Fin m, i.val < q (n + 1) x → ids x i = ids y i)
    (x : Word α m) (back : Fin m → Fin m)
    (left : Function.LeftInverse back (ids x)) (right : Function.LeftInverse (ids x) back)
    (placed : ∀ i, read (place x) (ids x i) = read x i) (r : Nat) :
    let g := (D.audit (Schedule.unit m) 0).greedy
    g r (place x) < D.stop (place x) →
      q r x < t x ∧ q r x ≤ g r (place x) ∧
        ∀ i : Fin m, i.val < q r x → (ids x i).val < g r (place x) := by
  -- Play the whole block on a completion attaining the earliest possible stop.
  have block (n : Nat) :
      q (n + 1) x ≤ D.earliest x (q n x) ∧
        ∀ i : Fin m, i.val < q (n + 1) x → (ids x i).val < D.earliest x (q n x) := by
    obtain ⟨y, obs, hit⟩ := D.earliest_attained x (q n x)
    have next := policy.causal n x y (policy.agree n x y obs) obs
    obtain ⟨stop, _, rule⟩ := zero y
    have bound : q (n + 1) x ≤ t y := next.symm ▸ last (n + 1) y
    rw [← hit, stop]
    refine ⟨bound, fun i hi => ?_⟩
    rw [committed n x y obs i hi]
    exact Nat.lt_of_lt_of_le (rule i (Nat.lt_of_lt_of_le hi bound))
      (Nat.le_trans (D.earliest_le rfl) (Nat.le_of_eq stop))
  -- A certificate covering greedy's prefix also covers all earlier purchases.
  intro g
  induction r with
  | zero => simp [g, policy.start, Audit.greedy, (zero x).2.1]
  | succ n ih =>
    intro miss
    have prev : g n (place x) < D.stop (place x) :=
      Nat.lt_of_le_of_lt ((D.audit _ _).greedy_advance _ _) miss
    obtain ⟨_, size, inside⟩ := ih prev
    obtain ⟨y, eq, hit⟩ := D.earliest_attained (place x) (g n (place x))
    have openY : g n (place x) < D.stop y := by rw [hit]; exact D.open_earliest prev
    have near : D.earliest x (q n x) ≤ D.stop y := by
      apply D.earliest_of_subset (ids x) back left right (by omega)
      intro i hi
      have old := inside i hi
      exact ⟨by omega, (Word.agree.mp eq _ old).symm.trans (placed i)⟩
    have step : g (n + 1) (place x) = D.stop y := by
      change (D.audit (Schedule.unit m) 0).step (place x) n (g n (place x)) = _
      rw [D.step_eq _ prev, Schedule.unit_endpoint, ← hit, Nat.add_zero, Nat.min_eq_right (D.stop_le y)]
    obtain ⟨bound, all⟩ := block n
    rw [step] at miss ⊢
    have le := Nat.le_trans bound near
    exact ⟨by rw [(zero x).2.1]; exact Nat.lt_of_le_of_lt le miss,
      le, fun i hi => Nat.lt_of_lt_of_le (all i hi) near⟩

end SameVerdict.Decision
