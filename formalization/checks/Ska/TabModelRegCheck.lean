import checks.Ska.TabModelCheck
import lemmas.Ska.TabModelRegData

/-! # The model of the final table at the REGISTERED corpus (track X7, TEST ONLY)

`TabModelCheck.lean` evaluates the table of `Ska/TabModel.lean` from the code table alone and
compares it with what the compiler ends with, at every key of 73 cases of a corpus with
`call.cole` nearly empty (3 ringed keys).  Here the same functions (`TabCheck.caseOk`, `runOk`,
`needsOk`, the configuration `cfgChk` over `LS` / `FM`, which fold in the pill's order since I21's
cure) at the REGISTERED corpus (`tools/hoon/tabdump.py --reg regsmall OUT`, dump
`tools/hoon/regtabdump.txt`, data `TabModelRegData.lean` by the MANIFEST row `tabregdata`): the
boot of hoon.hoon analysed once, then each of the 20 gates of `regport.py`'s `regsmall` poked
through its arm from that state by `+ska-poke`, and EVERY key the case made compiled in the two
histories of `tabdump.py` (`--hist`: the histories agree at all 105 keys).  The table model takes
no ring (it does not read the jets noun); `jets-hot` is empty in these runs, so a ring changes no
need.

Result: NOTHING FAILS.  At all 105 keys (40 with a ring in `call.cole`, 54 whose inlined nomm
holds a hint, 30 where `+inlined` put a callee in) the model gives the compiler's need, sure
need, `ord`, pessimized need and inlined nomm. -/

namespace Formalization.SkaModel.SccLoop.TabRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData

def cs : List CaseRec := TabRegData.cases
def keysR : List Key := (cs.filterMap decCase).flatten

#guard cs.length = 20
#guard cs.all decOk
#guard keysR.length = 105
-- no SCC of two bells or more, 40 alone in their SCC and calling themselves, none pessimized,
-- 40 with a ring, 54 whose inlined nomm holds a hint, 30 where a callee was inlined, 75 with a
-- sure need other than `[%none ~]`
#guard (keysR.filter (·.scc.length > 1)).length = 0
#guard (keysR.filter fun k => k.scc.length == 1 && k.kids.length == 1).length = 40
#guard (keysR.filter (·.pes.isSome)).length = 0
#guard (keysR.filter (·.ring)).length = 40
#guard (keysR.filter fun k => !k.inl.noHint).length = 54
#guard (keysR.filter fun k => k.inl.toNoun != k.nm.toNoun).length = 30
#guard (keysR.filter fun k => k.sure != NeedOrd.none).length = 75
-- THE CHECK: at every key of every case the model gives the compiler's need, sure need, `ord`,
-- pessimized need and inlined nomm
#guard cs.all fun c => (caseOk c).length == c.keys.length && (caseOk c).all (· == 0)
-- the same need and sure need by the recursion `tabRun` itself, at every case
#guard cs.all runOk
-- the test `sof` is read: with `sof` always `|` 7 keys get another need or sure need
#guard ((cs.map (needsOk srcNoSof)).flatten.filter (!·)).length = 7

end Formalization.SkaModel.SccLoop.TabRegCheck
