import checks.Ska.TabModelCheck
import lemmas.Ska.CollapseRun

/-! # How much of the corpus the fragment of `CollapseAgree` covers (track M4)

`collapseAgree_frag` (`Ska/CollapseRun.lean`) asks of a member: its inlined nomm is in `simFrag
false` (no kept hint, no memo-keyed call; since track M7 a `%mean` is in it, since track M8 a `%6`
under every goal), and `CallsOK` at the environment of its `%done` compile (at every direct call the
two soft tests agree, `SofAgreeAt`; tracks M4, M5 asked both false, `NoSoftAt`, before track M6
proved the soft call; until track M8 it also asked that the callee has a code entry, `CodPure`).  Here both are counted over the 241
keys of the one-poke corpus (`Ska/TabModelData.lean`, the compiler's own dump), the hypotheses at
THE FINAL VIEWS: `envF`, the need and the sure need of every callee as the compiler left them, the
test `sof` the masked test of the table (`tstC`), the test of `+run-shape` its own `softTest`.
`callsOKB` decides `CallsOK` (`callsOK_of_B`). -/

namespace Formalization.SkaModel.SccLoop.TabCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabData

/-- The environment of the `%done` compile of the key `k` at the final views, from the dump. -/
def envF (ks : List Key) (k : Key) : CallEnv :=
  let sure : Bell → NeedOrd := fun c => ((key? ks c).map (·.sure)).getD NeedOrd.none
  ⟨fun c => (key? ks c).map (·.need), sure, (baseC ks).pure, fun _ => none, (baseC ks).cod,
   tstC ks (reachOf ks k.bell) sure⟩

/-- The tables of the corpus. -/
def tabs : List (List Key) := cases.filterMap decCase

/-- A member of a loop SCC: in an SCC of two or more, or a lone self caller. -/
def loopK (k : Key) : Bool := k.scc.length > 1 || (k.scc.length == 1 && k.kids.length == 1)

def cnt (f : List Key → Key → Bool) : Nat := (tabs.map fun ks => (ks.filter (f ks)).length).sum

/-- The member is in the fragment, hypotheses included. -/
def inFragK (ks : List Key) (k : Key) : Bool :=
  simFrag false k.inl && callsOKB (xC ks) (envF ks k) none k.inl

-- the keys, and the members of loop SCCs
#guard cnt (fun _ _ => true) = 241
#guard cnt (fun _ k => loopK k) = 113
-- the nomm alone: `simFrag false` of the inlined nomm (track L7, with the kept hints: 234, 109, 62
-- before; track M8, with `%6` under `%next`: 225, 100, 60 before; track M7, with `%mean`: 223, 98
-- before; track M6, with the dropped hints: 221, 96, 59 before)
#guard cnt (fun _ k => simFrag false k.inl) = 241
#guard cnt (fun _ k => loopK k && simFrag false k.inl) = 113
#guard cnt (fun _ k => k.scc.length > 1 && simFrag false k.inl) = 64
-- with the hypotheses at the final views (track M6: the two soft tests agree at every direct call
-- of every key, so the hypotheses cost nothing; with both tests false, tracks M4, M5: 87, 49, 35,
-- 14, 26; before `%mean`, track M7: 223, 98, 60, 38, 60; before `%6` under `%next`, track M8: 225,
-- 100, 60, 40, 62; before the kept hints, track L7: 234, 109, 62, 47, 69)
#guard cnt inFragK = 241
#guard cnt (fun ks k => loopK k && inFragK ks k) = 113
#guard cnt (fun ks k => k.scc.length > 1 && inFragK ks k) = 64
#guard cnt (fun ks k => (k.scc.length == 1 && k.kids.length == 1) && inFragK ks k) = 49
#guard (tabs.filter fun ks => ks.any fun k => loopK k && inFragK ks k).length = 72
-- the hypotheses alone
#guard cnt (fun ks k => callsOKB (xC ks) (envF ks k) none k.inl) = 241
-- `CodPure` alone (track M5: proved at the table, `codPure_key` with `calleeOf_inl`; since track M8
-- not asked, `MeanOK.pure` gives it): every direct call of every inlined nomm has a code entry
#guard cnt (fun ks k => callsAllB (fun _ _ _ b => (envF ks k).cod b == some ((envF ks k).pure b)) none k.inl) = 241
#guard cnt (fun ks k => callsAllB (sofAgreeB (xC ks) (envF ks k)) none k.inl) = 241
#guard cnt (fun ks k => loopK k && simFrag false k.inl && callsAllB (sofAgreeB (xC ks) (envF ks k)) none k.inl) = 113
-- `MeanOK` (track M7, the hypothesis of `%mean`; at the table it holds by definition, `meanOK_tab`):
-- its `pure`, EXECUTED at the bell of every `%mean` of every key (7 keys have one)
#guard cnt (fun _ k => (trapBells k.inl).length > 0) = 7
#guard cnt (fun ks k => (trapBells k.inl).all fun c => (envF ks k).cod c == some ((envF ks k).pure c)) = 241

/-- No direct call of the key is soft for `+run` (`sof` false at each): with `SofAgreeAt`, the
`NoSoftAt` of tracks M4, M5. -/
def noSoftK (ks : List Key) (k : Key) : Bool :=
  callsAllB (fun sup p q b => match (envF ks k).need b with
    | none => true
    | some bNed => !((envF ks k).sof (made p sup) p q b bNed)) none k.inl

-- a soft call somewhere at 152 keys
#guard cnt noSoftK = 89
-- outside `simFrag false`: no key (since track L7, which put the kept hints in; 7 before, all with a
-- kept dynamic hint, 16 before track M8, 18 before track M7, 20 before track M6)
#guard cnt (fun _ k => !simFrag false k.inl) = 0
#guard cnt (fun _ k => !simFrag false k.inl && !k.inl.noHint) = 0

end Formalization.SkaModel.SccLoop.TabCheck
