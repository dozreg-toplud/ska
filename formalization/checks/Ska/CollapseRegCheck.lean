import checks.Ska.CollapseCheck
import checks.Ska.TabModelRegCheck

/-! # How much of the REGISTERED corpus the fragment of `CollapseAgree` covers (track X7)

`CollapseCheck.lean`'s counts (`simFrag false` of the inlined nomm, `CallsOK` at the final views
`envF`) over the 105 keys of `TabModelRegData.lean` instead of the 241 of `TabModelData.lean`.  A
count, not a comparison: nothing can fail.  What changed: the nomm alone is in the fragment at 51
of 105 keys (221 of 241 before), 54 keys are outside it with a kept hint (18 before: hoon.hoon's
gates are hinted, `~/` and `~_`); with the hypotheses 46 (87 of 241), 20 of the 40 loop members
(49 of 113). -/

namespace Formalization.SkaModel.SccLoop.CollapseRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck

def tabsR : List (List Key) := TabRegCheck.cs.filterMap decCase
def cntR (f : List Key → Key → Bool) : Nat := (tabsR.map fun ks => (ks.filter (f ks)).length).sum

#guard cntR (fun _ _ => true) = 105
#guard cntR (fun _ k => loopK k) = 40
#guard cntR (fun _ k => simFrag false k.inl) = 51
#guard cntR (fun _ k => loopK k && simFrag false k.inl) = 23
#guard cntR (fun _ k => k.scc.length > 1 && simFrag false k.inl) = 0
#guard cntR inFragK = 46
#guard cntR (fun ks k => loopK k && inFragK ks k) = 20
#guard cntR (fun ks k => (k.scc.length == 1 && k.kids.length == 1) && inFragK ks k) = 20
#guard (tabsR.filter fun ks => ks.any fun k => loopK k && inFragK ks k).length = 16
#guard cntR (fun ks k => callsOKB (xC ks) (envF ks k) none k.inl) = 94
#guard cntR (fun ks k => callsAllB (fun _ _ _ b => (envF ks k).cod b == some ((envF ks k).pure b)) none k.inl) = 105
#guard cntR (fun ks k => callsAllB (noSoftB (xC ks) (envF ks k)) none k.inl) = 94
#guard cntR (fun ks k => loopK k && simFrag false k.inl && callsAllB (noSoftB (xC ks) (envF ks k)) none k.inl) = 20
#guard cntR (fun _ k => !simFrag false k.inl && !k.inl.noHint) = 54
-- one loop member in the fragment has a ring
#guard cntR (fun ks k => loopK k && inFragK ks k && k.ring) = 1

end Formalization.SkaModel.SccLoop.CollapseRegCheck
