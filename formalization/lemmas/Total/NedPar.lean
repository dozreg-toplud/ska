import lemmas.Total.SoftStepCases

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NED-PAR) in the weak form and (NED-REQ): the two named premises of the step of kind `%mean` (track TOT, run twenty-five, task 1)

The cold path of a deferred `%mean` (`softEmitMean`, Hoon 5411 to 5431) passes the callee's subject `rub` as an
argument of a jump: the block `fail0` ends in `[%hop [~ rub] join]`.  `+soft-cons` returns as `rub` a register
of the callee's need itself when the root of the need is `[%this r]` or `[%both r * *]` and no part handed on by
the cuts sits at the root.  The path clause `GInv.down` then asks that this register is a parameter of no block
at or below the target of the jump: the join block (its one parameter is fresh) and the blocks reached from
`out` of the call.

`NedPar` is that fact as ONE statement about a state of the invariant of the open calls.  It is NOT proved here:
it is a static of the walk and track RN1's (ruled by the coordinator, 2026-12-22); RN1 proves it or a stronger
form (a field of `CallShape`, as `plain2x`).  Executed (run twenty-four, 19 sets, logs `T/t24/native/N-S*.log`):
0 false, also in the forms "every register of the need" and "every block of the state".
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

/-- **(NED-PAR), the weak form** (a NAMED PREMISE, track RN1's): at a state of the invariant of the open calls,
the register at the root of the callee's need of an open deferred `%mean` (kind 2) is a parameter of no block
that is reached, along the jumps of the terminators, from `out` of the call. -/
def NedPar : Prop :=
  ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (c : SoftCall),
    AllOK need s → HoonMap.get s.soft o = some c → c.kin = 2 →
    ∀ r, needRoot c.ned = some r → ∀ z bz, GFrom (rawG s.g) c.out z → HoonMap.get s.g.blocks z = some bz →
      r ∉ bz.par

/-- **(NED-REQ)** (a NAMED PREMISE, track RN1's; found in run twenty-five): at a state of the invariant of the open
calls, the register at the root of the callee's need of an open deferred `%mean` (kind 2) is no register of the
need of a recorded request of ANOTHER open call.  The clause `MidN.args` asks it: `fail0` passes that register to
the join block, and the registers of the needs of the requests that are not met yet may be passed by no jump (the
flag path of their call makes them parameters).  Executed (run twenty-five, 19 sets, logs `T/t25/native/N-T*.log`):
0 false of 31727 states, also for every register of the need of every open call (1008 states have two open calls
or more; the control with the call's own requests bites, 2660 false); THIN at the root: no set has an open call of
kind 2 with a request whose need is one register at the root. -/
def NedReq : Prop :=
  ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (c : SoftCall),
    AllOK need s → HoonMap.get s.soft o = some c → c.kin = 2 →
    ∀ r, needRoot c.ned = some r → ∀ o' c', HoonMap.get s.soft o' = some c' → o' ≠ o →
      ∀ q ∈ c'.req, r ∉ flattenNeed q.2.1

end Formalization.SkaModel.Total
