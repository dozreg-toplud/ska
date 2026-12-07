import lemmas.Ska.TabModelData

/-! # The leaf KIDS of `LinkedLeft.loop`, executed (track L1, 2026-12-07)

`Glue/LeftModel.lean` proves `kidsL_kidsOf`: the `kids` the pill's `+compile-scc-in` computes
(`~(int in (~(gut by calls) m ~)) scc`, `csi_kids`) are, at every member `m` of the SCC, the model's
`kidsT` (the members `m` calls, `kidSet`), in the same `+tap:in` order (`tapList_set_ext`: two set
nouns with the same members are one noun).  `Ska/TabModelCheck.lean` READS the `kids` of every key
from the dump (`tools/hoon/tabdump.py`, which computes them by that Hoon line on the real compiler's
state) and does not compute them from `calls`.  Here, at all 241 keys of the 73 cases: the dump's
`kids` of a key are exactly the members of its SCC that it calls (the indices in `calls` that are in
`scc`), with no repeat; 49 keys alone in their SCC call themselves. -/

namespace Formalization.SkaModel.SccLoop.TabData.LeftKids

open Formalization.SkaModel.SccLoop.TabData

/-- The dump's `kids` of a key are the members of its SCC among its `calls`, once each. -/
def kidsOk (k : KeyRec) : Bool :=
  k.kids.all (fun j => k.scc.contains j && k.calls.contains j) &&
    k.scc.all (fun j => !k.calls.contains j || k.kids.contains j) &&
    k.kids.length == k.kids.eraseDups.length

#guard (cases.map fun c => c.keys.length).sum = 241
#guard cases.all fun c => c.keys.all kidsOk
#guard (cases.map fun c => (c.keys.filter fun k => k.scc.length == 1 && k.kids.length == 1).length).sum = 49
#guard (cases.map fun c => (c.keys.filter fun k => k.kids.length > 1).length).sum > 0

end Formalization.SkaModel.SccLoop.TabData.LeftKids
