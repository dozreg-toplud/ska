import checks.Ska.TabModelCheck
import checks.Ska.TabModelMeanData

/-! # The model of the final table at the set `mean` WITHOUT `m6` (track X11, TEST ONLY)

`TabModelSoftCheck.lean` (track X10) runs the table model of `Ska/TabModel.lean` (`TabCheck.caseOk`,
`runOk`, `needsOk`) at the set `soft`.  Here the same functions at the set `mean5` of `regport.py`:
track K44's cases of `%mean` with a computed trap, `m1` .. `m5` (`regcorpus.py` `MEAN_CASES`), WITHOUT
`m6`, whose keys are the closure of `mug` (about 500): track X10's build with `m6` ran 78 minutes
without an answer.  `tools/hoon/tabdump.py --reg mean5 OUT`, dump `tools/hoon/regmeantabdump.txt`, data
`TabModelMeanData.lean` (MANIFEST row `tabmeandata`; `tabdump.py --lean .. --reg --ns TabMeanData`).

Result: NOTHING FAILS.  At all 30 keys of the 5 cases (5 with a ring, 17 whose inlined nomm holds a
hint, none pessimized, no SCC of more than one member) the model gives the compiler's need, sure need,
`ord`, pessimized need and inlined nomm; `runOk` holds at every case. -/

namespace Formalization.SkaModel.SccLoop.TabMeanCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData

def csM : List CaseRec := TabMeanData.cases
def keysM : List Key := (csM.filterMap decCase).flatten
#guard (csM.length, csM.all decOk, keysM.length, (keysM.filter (·.ring)).length,
  (keysM.filter fun k => !k.inl.noHint).length, (keysM.filter (·.pes.isSome)).length,
  (keysM.filter (·.scc.length > 1)).length) = (5, true, 30, 5, 17, 0, 0)
-- THE CHECK: at every key of every case the model gives the compiler's need, sure need, `ord`,
-- pessimized need and inlined nomm
#guard csM.all fun c => (caseOk c).length == c.keys.length && (caseOk c).all (· == 0)
-- the same need and sure need by the recursion `tabRun` itself, at every case
#guard csM.all runOk
-- here the test `sof` is NOT read: with `sof` always `|` no key gets another need or sure need
#guard ((csM.map (needsOk srcNoSof)).flatten.filter (!·)).length = 0

end Formalization.SkaModel.SccLoop.TabMeanCheck
