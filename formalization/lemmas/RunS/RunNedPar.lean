import lemmas.Total.NedPar

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NED-PAR) and (NED-REQ) are theorems (track RN1, run forty-one, 2026-12-23)

The two named premises of the totality track's step of kind `%mean` (`lemmas/Total/NedPar.lean`) are clauses of
the invariant of the open calls since this run: `Extra.par` and `Extra.nedOth` (`RunSoftHyb.lean`), in the
strong forms (EVERY register of the callee's need, EVERY block of the state; every register of the need of a
recorded request of another call).  Where they come from:

* at the state behind `+run`: (FAM-HOME), the clauses `Home.par` and `Home.ned` (`preR_of`, `RunSoftRest.lean`);
* through `+coerce-lazy`: no step gives a block a parameter, a new pending register is above the old `re-gen`
  (`preR_ask`, `preR_ops`, `preR_grow`, `RunSoftPre.lean`, with no new hypothesis);
* through `+soft-emit` of another call: a parameter of a new or rewritten block is a fresh register or a
  register of the need of a recorded request of the emitted call (the parameter frame `Chg.pars` of the walk,
  `SoftWalk.lean`), and `nedOth` keeps those out of the needs of the calls left open (`HStep.extra`).

This file is a leaf: it imports the totality track's statement and proves it.  The clauses themselves can be
read off `AllOK` directly (`hA.ex.par`, `hA.ex.nedOth`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The register at the root of a need is a register of the need. -/
theorem needRoot_mem {n : Need} {r : Nat} (h : needRoot n = some r) : r ∈ flattenNeed n := by
  cases n with
  | none => cases h
  | this r' => cases h; simp [flattenNeed]
  | pair p q => cases h
  | both r' hd tl => cases h; simp [flattenNeed]
  | lax g r' hd tl => cases h

/-- **(NED-PAR) is a theorem**, in the weak form of the totality track; the strong form is `Extra.par`. -/
theorem nedPar : NedPar :=
  fun _ s o c hA hc _ r hr z bz _ hbz => hA.ex.par o c hc r (needRoot_mem hr) z bz hbz

/-- **(NED-REQ) is a theorem**; the strong form is `Extra.nedOth`. -/
theorem nedReq : NedReq :=
  fun _ s o c hA hc _ r hr o' c' hc' hne q hq hrq =>
    hA.ex.nedOth o c o' c' hc hc' (fun h => hne h.symm) q hq r hrq (needRoot_mem hr)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.nedPar
#print axioms Formalization.SkaModel.Total.nedReq
