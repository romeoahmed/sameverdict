module

public import SameVerdict.Rounds.Certificates

import Lean.Exception
import Mathlib.Tactic.IntervalCases
import SameVerdict.Rounds.Bands

/-!
# Producing proofs for finite suffix rows

The elaborator chooses a mesh and memoizes complete rows. Every interval
must satisfy the hypotheses of `Query.base` or `Query.step`.
The kernel checks each row against its numeral before it can be reused.
-/

namespace SameVerdict.Words

open Lean Meta

private meta def literal (e : Expr) : MetaM Nat := do
  let .ok (.lit (.natVal n)) := Kernel.whnf (← getEnv) {} (← instantiateMVars e)
    | throwError "expected a closed natural number, got {e}"
  return n

private meta partial def buildRow (q : Expr) (e mesh : Nat) (tail upper : Bool) (u r : Nat)
    (centralOnly := false) :
    MonadCacheT (Nat × Nat) (Expr × Expr) MetaM (Expr × Expr) :=
  checkCache (u, r) fun _ => do
    let mid := (u + 1) / 2
    let mut c := mid
    let mut groups := #[]
    -- Round residual lengths on a dyadic grid. Outside the center
    -- charge the deterministic bound instead of subdividing further.
    if r * (e + 1) < u && !(tail && r == 0) then
      while 0 < c && 4 * (u - 2 * c) ^ 2 ≤ 81 * u do
        let v := u - (c + e)
        let s := 1 <<< (v / mesh).log2
        let last := min (u - 1) ((v + s - 1) / s * s)
        let a := u - (last + e + 1)
        groups := groups.push (a, c, if upper then last else v)
        c := a
        -- At the root of a lower bound only the central digit is requested.
        if centralOnly then break
    let args := #[q, mkRawNatLit u, mkRawNatLit r]
    let mut value := mkAppN (mkConst ``Query.start) (args.push (mkRawNatLit c))
    let mut proof := mkAppN (mkConst ``Query.base) (args ++ #[mkRawNatLit c, reflBoolTrue])
    for (a, b, w) in groups.reverse do
      let (m, child) ← buildRow q e mesh tail upper w (r - 1)
      let stepArgs := args ++ #[mkRawNatLit a, mkRawNatLit b, mkRawNatLit w, value, m]
      proof := mkApp3 (mkAppN (mkConst ``Query.step) stepArgs) reflBoolTrue proof child
      value := mkAppN (mkConst ``Query.extend) stepArgs
    let n := mkRawNatLit (← literal value)
    let type := mkAppN (mkConst ``Query.Row) (args ++ #[mkRawNatLit mid, n])
    let name ← mkAuxLemma [] type proof (cache := false)
    return (n, mkConst name)

local elab "suffixRow% " mesh:num : term <= expectedType => do
  let_expr Query.Row q u r _ _ := ← instantiateMVars expectedType
    | throwError "expected a suffix row"
  let_expr Query.mk _ e tail upper := q | throwError "expected a concrete query"
  let u ← literal u
  let r ← literal r
  let e ← literal e
  let bits := u + u.log2 + 2
  let spec := mkApp4 (mkConst ``Query.mk) (mkRawNatLit bits) (mkRawNatLit e) tail upper
  let up := upper.isConstOf ``true
  let (_, proof) ← withOptions (Elab.async.set · false) <|
    (buildRow spec e mesh.getNat (tail.isConstOf ``true) up u r (!up)).run
  return proof

-- The mesh controls rounding precision only. Each comparison is checked on the resulting sum.
local macro "verify_suffix " a:num tail:num mean:num : tactic => `(tactic| (
  refine ⟨$a, by decide, ?_, ?_⟩
  · exact Query.upperBound (tail := true) (suffixRow% $tail) (by decide +kernel)
      (by decide +kernel)
  · exact Query.upperBound (tail := false) (suffixRow% $mean) (by decide +kernel)
      (by decide +kernel)
))

set_option maxHeartbeats 2000000 in
-- This single proof checks all 54 scores, sharing rows within each calculation.
/-- All 27 pairs of fair-bit bounds, with no external numerical hypotheses. -/
public theorem majorityTable : MajorityTable where
  first := by
    intro b lo hi
    interval_cases b <;> verify_suffix 1 24 20
  near := by verify_suffix 1 48 32
  far := by verify_suffix 1 96 40
  positive := by
    intro b lo hi
    interval_cases b <;> verify_suffix 2 8 16
  small := by
    intro e b pos lo size
    have double := Nat.mul_le_mul_left (2 ^ b) (show 2 ≤ e + 1 by omega)
    have hi : b < 6 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have top : e < 64 / 2 ^ b := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rwa [Nat.mul_comm])
    interval_cases b <;> interval_cases e <;> verify_suffix 2 16 16

/-- More than 1.09% of central words of length 1023 miss round 16. -/
public theorem central_miss :
    109 * Nat.choose 1023 512 < 10000 * binaryTotal Vote.win 1023 512
      (fun xs => if 16 < suffixRounds Vote.win 0 xs then 1 else 0) :=
  Query.lowerBound (suffixRow% 136) (by decide +kernel) (by decide +kernel)

end SameVerdict.Words
