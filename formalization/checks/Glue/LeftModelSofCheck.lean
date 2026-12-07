import checks.Ska.TabModelCheck
import lemmas.Ska.CompEnvCongr

/-! # WITNESS: the gate's test `sof` and the table's masked test differ at a made-form (track L3, 2026-12-07)

`Glue/LeftModel.lean`'s `fix_gate_sof` (track L2): the field `fix` of `LinkedLeft` as it stood
until track L3 (`Comp.EnvOn false env (envOf .. (tabOf.sof L h b)) nm`: `sof` compared at EVERY
argument of a call with no key), at the environment `loop.fdata` hands `F` (the gate's, whose `sof`
the gate's choice `FinRest.sofIs` pins to `sofTest` on the WHOLE table), gives
`sofTest (snP L) codeOf (tabOf.sure L ~) (made p ms) p q c nd = tabOf.sof L h b (made p ms) p q c nd`
at every no-key direct call `c` of the member's nomm and EVERY `ms p q nd`.

Executed here on the 73 tables of `Ska/TabModelCheck.lean` (`tools/hoon/tabdump.py`: the table
`+ska-poke` ends with, each from the state the core is built with): at a member `b` of an SCC that
goes through the loop (`!doneB`), at a no-key direct call `c` of its inlined nomm, at a key `w` that
`b` does not reach, with `ms := ~`, `p := [%2 [0 1] [1 0] [~ w ~]]`, `q := [1 0]` and
`nd := [this this]` or `[both this this]`, the gate's test (`gateT`: `sofTest` with `+sound-far` at
depth 3, `+hinted` and the sure needs on the whole table) and the table's (`tstC`: `sofMask` on what
`b` reaches, as `sofT`) DIFFER.  Of the 113 loop members (over 72 cases) with a no-key direct call,
106 (over 67 cases) have such a witness, 376 in all.  The first, case `dec` (three keys: the poke's
formula `0` calls `1`, which calls the arm `2` of `dec`, alone in its SCC and calling itself): at
`b = c = 2`, `w = 0`, the gate's test is `&` and the masked one `|`, because `+hinted` of `p` reads
the purity of `w`: on the whole table `w` is impure (`hinted` is `&`), masked it has no entry (a crash,
read as `|`); `+sound-far` of `p` is `|` on both.  So `fix` as it stood, `FinRest.sofIs` and
`loop.fdata` could not all hold at this table, and the restatement of track L3 (`sof` compared at
`sofArgs` only, `Comp.SofOn`) is needed, not only convenient. -/

namespace Formalization.SkaModel.SccLoop.TabCheck.LeftSof

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData

/-- The sure need of a key (`sure.cache`, which the model gives: `TabModelCheck`). -/
def sureC (ks : List Key) (c : Bell) : NeedOrd := ((key? ks c).map (·.sure)).getD NeedOrd.none

/-- **The gate's test**: `sofTest` on the whole table (what `FinRest.sofIs` pins the gate's `sof` to). -/
def gateT (ks : List Key) : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool :=
  sofTest (sndT ks) (fun c => (key? ks c).map (·.pure)) (sureC ks)

/-- A direct call of `w` with no key, on the subject. -/
def callW (w : Bell) : Nomm := Nomm.n2 (Nomm.n0 1) (Nomm.n1 (A 0)) (some (w, Option.none))

def nds : List NeedOrd := [NeedOrd.pair NeedOrd.this NeedOrd.this, NeedOrd.both NeedOrd.this NeedOrd.this]

/-- The witnesses of a table: (member, callee, unreached key `w`, need) where the two tests differ
at `(made p ~) p q c nd`, `p := callW w`, `q := [1 0]`. -/
def wits (ks : List Key) : List (Nat × Nat × Nat × Nat) :=
  (List.range ks.length).flatMap fun i => match ks[i]? with
  | none => []
  | some k => if doneB ks k.bell then [] else
    match inlM ks k.bell with
    | none => []
    | some nm =>
      let rs := reachOf ks k.bell
      (callInfos nm).flatMap fun ck => if ck.2.isSome then [] else
        let ci := (idx ks ck.1).getD 9999
        (List.range ks.length).flatMap fun j => if rs.contains j then [] else
          match ks[j]? with
          | none => []
          | some w => (List.range nds.length).filterMap fun n =>
             let nd := nds.getD n NeedOrd.none
             let p := callW w.bell
             if gateT ks (made p Option.none) p (Nomm.n1 (A 0)) ck.1 nd !=
                 tstC ks rs (sureC ks) (made p Option.none) p (Nomm.n1 (A 0)) ck.1 nd
             then some (i, ci, j, n) else none

/-- Loop members with a no-key direct call, and those of them with a witness. -/
def memStats (ks : List Key) : Nat × Nat :=
  let ms := (List.range ks.length).filter fun i => match ks[i]? with
    | none => false
    | some k => !doneB ks k.bell && ((inlM ks k.bell).map fun nm => (callInfos nm).any (·.2.isNone)).getD false
  (ms.length, (ms.filter fun i => (wits ks).any (·.1 == i)).length)

def stats : List (Nat × Nat) := cases.filterMap fun c => (decCase c).map memStats

#guard (stats.map (·.1)).sum = 113
#guard (stats.map (·.2)).sum = 106
#guard (cases.filter fun c => ((decCase c).map fun ks => decide ((memStats ks).1 > 0)).getD false).length = 72
#guard (cases.filter fun c => ((decCase c).map fun ks => !(wits ks).isEmpty).getD false).length = 67
#guard ((cases.filterMap decCase).map fun ks => (wits ks).length).sum = 376

/-- The case `dec`. -/
def decKs : List Key := ((cases.head?).bind decCase).getD []

#guard (cases.head?.map (·.nam)) = some "dec"
-- three keys: `0` calls `1`, `1` calls `2`, `2` alone in its SCC and calling itself (a loop member)
#guard decKs.map (fun (k : Key) => (k.calls, k.scc, k.kids)) = [([1], [0], []), ([2], [1], []), ([2], [2], [2])]
#guard decKs.all fun (k : Key) => !k.pure
#guard match decKs[2]?, decKs[0]? with
  | some k, some w =>
    let b := k.bell; let p := callW w.bell
    !doneB decKs b && reachOf decKs b == [2] &&
    ((inlM decKs b).map fun nm => (callInfos nm).contains (b, Option.none)).getD false &&
    nds.all fun nd =>
      gateT decKs (made p Option.none) p (Nomm.n1 (A 0)) b nd == true &&
      tstC decKs (reachOf decKs b) (sureC decKs) (made p Option.none) p (Nomm.n1 (A 0)) b nd == false &&
      sndT decKs p nd == false
  | _, _ => false

end Formalization.SkaModel.SccLoop.TabCheck.LeftSof
