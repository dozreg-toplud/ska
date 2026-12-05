import checks.Ska.TabModelCheck
import checks.Ska.TabModelSoftData

/-! # The model of the final table at the set `soft` of the REGISTERED corpus (track X10, TEST ONLY)

`TabModelRegCheck.lean` (track X7) runs the table model of `Ska/TabModel.lean` (`TabCheck.caseOk`,
`runOk`, `needsOk`) at the 20 gates of `regsmall`.  Here the same functions at the set `soft` (track
X9: K43's cases of the soft `+run` and four built ones): `tools/hoon/tabdump.py --reg soft OUT`, dump
`tools/hoon/regsofttabdump.txt`, data `TabModelSoftData.lean` (MANIFEST row `tabsoftdata`;
`tabdump.py --lean .. --reg --ns TabSoftData`).

Result: NOTHING FAILS.  At all 93 keys of the 18 cases (18 with a ring in `call.cole`, 44 whose inlined
nomm holds a hint) the model gives the compiler's need, sure need, `ord`, pessimized need and inlined
nomm.  (The set `mean` is not here: the model at the keys of `m6`, the closure of `mug`, ran 78 minutes
without an answer; track X10's report.) -/

namespace Formalization.SkaModel.SccLoop.TabSoftCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData

def csS : List CaseRec := TabSoftData.cases
def keysS : List Key := (csS.filterMap decCase).flatten
#guard (csS.length, csS.all decOk, keysS.length, (keysS.filter (·.ring)).length,
  (keysS.filter fun k => !k.inl.noHint).length, (keysS.filter (·.pes.isSome)).length,
  (keysS.filter (·.scc.length > 1)).length) = (18, true, 93, 18, 44, 0, 0)
-- THE CHECK: at every key of every case the model gives the compiler's need, sure need, `ord`,
-- pessimized need and inlined nomm
#guard csS.all fun c => (caseOk c).length == c.keys.length && (caseOk c).all (· == 0)
-- the same need and sure need by the recursion `tabRun` itself, at every case
#guard csS.all runOk
-- the test `sof` is read: with `sof` always `|` 3 keys get another need or sure need
#guard ((csS.map (needsOk srcNoSof)).flatten.filter (!·)).length = 3

end Formalization.SkaModel.SccLoop.TabSoftCheck
