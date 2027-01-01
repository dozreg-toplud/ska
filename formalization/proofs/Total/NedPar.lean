import proofs.Total.SoftStepCases

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Two facts on the need of a deferred `%mean`: `NedPar` and `NedReq`

The cold path of a deferred `%mean` (`softEmitMean`) passes the callee's subject `rub` as an
argument of a jump: the block `fail0` ends in `[%hop [~ rub] join]`.  `+soft-cons` returns as `rub` a register
of the callee's need itself when the root of the need is `[%this r]` or `[%both r * *]` and no part handed on by
the cuts sits at the root.  The path clause `GInv.down` then asks that this register is a parameter of no block
at or below the target of the jump: the join block (its one parameter is fresh) and the blocks reached from
`out` of the call.

`NedPar` is that fact as ONE statement about a state of the invariant of the open calls.  It is the theorem
`nedPar` of `proofs/Sound/Run/RunNedPar.lean`, and `NedReq` is `nedReq` there.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The register at the root of a need: of `[%this r]` and of `[%both r * *]`. -/
def needRoot : Need → Option Nat
  | Need.this r => some r
  | Need.both r _ _ => some r
  | _ => Option.none

/-- The blocks of a state as a graph: the jumps of the terminators, no soft edge. -/
def rawG (g : Comp.Gen TM) : BG := fun k => HoonMap.get g.blocks k

/-- **(NED-PAR), the weak form** (proved by `nedPar`, `proofs/Sound/Run/RunNedPar.lean`): at a state of the invariant of the open calls,
the register at the root of the callee's need of an open deferred `%mean` (kind 2) is a parameter of no block
that is reached, along the jumps of the terminators, from `out` of the call. -/
def NedPar : Prop :=
  ∀ {mine : Rets} (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (c : SoftCall),
    AllOK mine need s → HoonMap.get s.soft o = some c → c.kin = 2 →
    ∀ r, needRoot c.ned = some r → ∀ z bz, GFrom (rawG s.g) c.out z → HoonMap.get s.g.blocks z = some bz →
      r ∉ bz.par

/-- **(NED-REQ)** (proved by `nedReq`, `proofs/Sound/Run/RunNedPar.lean`): at a state of the invariant of the open
calls, the register at the root of the callee's need of an open deferred `%mean` (kind 2) is no register of the
need of a recorded request of ANOTHER open call.  The clause `MidN.args` asks it: `fail0` passes that register to
the join block, and the registers of the needs of the requests that are not met yet may be passed by no jump (the
flag path of their call makes them parameters). -/
def NedReq : Prop :=
  ∀ {mine : Rets} (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (c : SoftCall),
    AllOK mine need s → HoonMap.get s.soft o = some c → c.kin = 2 →
    ∀ r, needRoot c.ned = some r → ∀ o' c', HoonMap.get s.soft o' = some c' → o' ≠ o →
      ∀ q ∈ c'.req, r ∉ flattenNeed q.2.1

end Formalization.SkaModel.Total
