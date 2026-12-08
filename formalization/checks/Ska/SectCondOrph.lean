import checks.Ska.SectCountRun

/-!
# The writers' clause with the ORPHAN alternative, after every step (track CU2, 2026-12-09; track CU4; under a minute)

`RunCondAt` (`Ska/DownParVRunAt.lean`) is FALSE at an adversarial `snd` as it was stated (CU1,
`checks/Ska/SectCondDead.lean`); it is restated with one more alternative (the coordinator's decision): the
definition of the `cond` entry is an ORPHAN (`Orph`, `Ska/DFEndStep.lean`, DF1's notion): a register the run made,
defined in no block, a register of no tree of the stack and of no req need of the soft map.  The family `CondFam`
(`Ska/CondFam.lean`) carries it as the third reason of `CondWhy`.

EXECUTED here, the family-level clause: after EVERY step and at the start and the end of every sub-run, against EVERY
enclosing run (`famGo2`: `famGo` of `checks/Ska/SectCountRun.lean` with the alternative), at the adversarial `snd`
(`sndD`: `[7 p q]` is sound when `q` is), with the reach part, at a region head no tag holds, the atom register of
`+collapse-lazy-atom` pending (mask 25), over every 6th dead-branch variant of `MeanForkCheck.enumF` that runs (794):
* without the alternative the clause fails at 63 of them (non-vacuity);
* with it, in its strongest tested form (bits 1, 2, 4: the register is from the enclosing run's start `re` on, below
  `re`, defined in no block, in no tree of the WHOLE stack, in no req need), it fails at none.
The whole set (4760 runs) and two more forms (the run's own stack only; also undefined modulo `unproxy` and no key of
`cond`, DF1's `OrphA`) were run once in scratch (`track-cu2/Fam_full.lean`, 4.5 minutes): 0 failures in each form.
At the suite's `sndS` the clause without the alternative holds everywhere (U13's mask F), so the restated one does.
-/

namespace Formalization
namespace SkaModel
namespace Raw
namespace SectCondOrph

open Nock Comp
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB)

def deadA : Nomm := Nomm.n7 (Nomm.n3 (Nomm.n0 1)) (Nomm.n0 2)
def deadB : Nomm := Nomm.n7 (Nomm.n4 (Nomm.n0 1)) (Nomm.n0 2)
def sndD : Nomm → NeedOrd → Bool
  | Nomm.n0 _, _ => true
  | Nomm.n6 _ q r, n => sndD q n && sndD r n
  | Nomm.n7 _ q, n => sndD q n
  | _, _ => false
partial def vars2 (d : Nomm) : Nomm → List Nomm
  | Nomm.cons p q => (vars2 d p).map (Nomm.cons · q) ++ (vars2 d q).map (Nomm.cons p ·)
  | Nomm.n6 p q r => [Nomm.n6 p (Nomm.n7 d q) r, Nomm.n6 p q (Nomm.n7 d r), Nomm.n7 d (Nomm.n6 p q r),
        Nomm.n6 p (Nomm.n7 (Nomm.n3 (Nomm.n0 1)) q) r, Nomm.n6 p q (Nomm.n7 (Nomm.n3 (Nomm.n0 1)) r)] ++
      (vars2 d p).map (Nomm.n6 · q r) ++ (vars2 d q).map (Nomm.n6 p · r) ++ (vars2 d r).map (Nomm.n6 p q ·)
  | Nomm.n7 p q => (vars2 d p).map (Nomm.n7 · q) ++ (vars2 d q).map (Nomm.n7 p ·)
  | Nomm.mean p b q body k => (vars2 d p).map (Nomm.mean · b q body k) ++ (vars2 d q).map (Nomm.mean p b · body k)
  | _ => []
def allW : List Nomm := MeanForkCheck.enumF.flatMap fun w => vars2 deadA w ++ vars2 deadB w
def ranW (snd : Nomm → NeedOrd → Bool) : List Nomm := allW.filter fun nm => (runLCS2 (S := LS) (Map := TM) MeanForkCheck.envF snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).isSome

/-- `famGo` with the orphan alternative.  `om`: 1 allow it; 2 ask `g0.re ≤ df`; 4 "in no tree" at the WHOLE stack
(else the run's own); 8 undefined modulo `unproxy`; 16 `df` is no key; 32 FAIL where the alternative is the only
reason (non-vacuity). -/
def famGo2 (m om : Nat) (St : Stk) (s : GenSf TM) : List Nat → List Cx → Bool
  | _, [] => true
  | pd, Cx.pend rc :: cx => famGo2 m om St s (rc :: pd) cx
  | pd, Cx.atom r :: cx => famGo2 m om St s (if m &&& 16 != 0 then r :: pd else pd) cx
  | pd, Cx.run g0 goal region nG nR :: cx =>
    (match (if m &&& 8 != 0 then [1000000007] else region) with
     | [] => true
     | rid :: _ =>
       let es := (TreapMap.tap s.g.cond).filterMap fun (k, (df, tag)) =>
         if HoonMap.get g0.cond k == some (df, tag) || tag.any (· == rid) then Option.none else some df
       if es.isEmpty then true else
       let a := mkBlk (TreapMap.tap s.g.blocks)
       let rs := (RawStRunCheck.entL goal).map (DownParCondCheck.reachFrom a)
       let V := stkV (relSt nG nR St)
       let VW := stkV St
       let SV := DownParV.virtSoft (TreapMap.tap s.soft)
       let ds := SectCountCheck.defsOf s
       let ok (o : Nat) : Bool := g0.bo ≤ o && o < s.g.bo && (m &&& 1 == 0 || rs.all fun r => !(r.getD o false))
       es.all fun df =>
         let main := (m &&& 4 == 0 && pd.contains df) ||
           (DownParCondCheck.defLabs a df).any ok || V.any fun (z, rs) => rs.contains df && ok z
         let orph := om &&& 1 != 0 && df < s.g.re && (om &&& 2 == 0 || g0.re ≤ df) && !(ds.contains df) &&
           (om &&& 8 == 0 || ds.all fun y => unproxy s.g.cond y != df) &&
           (om &&& 16 == 0 || unproxy s.g.cond df == df) &&
           !((if om &&& 4 != 0 then VW else V).any fun (_, rs) => rs.contains df) &&
           !(SV.any fun (_, rs) => rs.contains df)
         if om &&& 32 != 0 then main else main || orph) &&
    famGo2 m om St s pd cx

def famB2 (m om : Nat) (cx : List Cx) (St : Stk) (s : GenSf TM) : Bool := s.g.drop || famGo2 m om St s [] cx

def W2 (m om : Nat) : WrS := fun cx R Gs f goal region s =>
  let cx' := Cx.run s.g goal region Gs.length R.length :: cx
  if !(famB2 m om cx ((goal, R) :: Gs) s) then Option.none else
  match f cx' goal region s with
  | Option.none => Option.none
  | some (nex, s') => if !(famB2 m om cx' ((nex.goal, R) :: Gs) s') then Option.none else some (nex, s')

def run2 (uni : Bool) (m om : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Bool :=
  (W2 m om [] [] [] (fun cx => runS (fun _ cx St s => famB2 m om cx St s) uni (hookC 0) (W2 m om) env snd cx [] []
    Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)).isSome

/-- Failures of the mode at a list of terms that run. -/
def fails (m om : Nat) (snd : Nomm → NeedOrd → Bool) (l : List Nomm) : Nat :=
  (l.filter fun nm => !run2 false m om MeanForkCheck.envF snd nm).length


/-- Every `k`-th element. -/
def strideL {α : Type} (k : Nat) (l : List α) : List α :=
  l.zipIdx.filterMap fun (x, i) => if i % k == 0 then some x else Option.none

/-- Every `k`-th variant that runs at `snd`. -/
def ranS (k : Nat) (snd : Nomm → NeedOrd → Bool) : List Nomm := (strideL k allW).filter fun nm =>
  (runLCS2 (S := LS) (Map := TM) MeanForkCheck.envF snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).isSome

-- 794 variants run; the clause without the orphan alternative fails at 63, with it at none
#guard (ranS 6 sndD).length == 794
#guard fails 25 0 sndD (ranS 6 sndD) == 63
#guard fails 25 7 sndD (ranS 6 sndD) == 0

/-! ## With NO pending reason (track CU4)

`CondWhy` has no pending reason since track CU4 (the calculus drops the ghost marks of the two branch elements at
`hopJoin` and `sect`).  EXECUTED: the clause as `CondWhy` states it now (defined at a label of the run that has a
block and that no entry of the goal tree reaches, or a register of the stack's trees there, or an orphan in no tree of
the WHOLE stack), the marks not read, at a region head no tag holds, after every step BUT between
`+collapse-lazy-atom` (where it answers a register) and the end of `+forl`: these count as ONE step (the composite the
calculus has to ask, `track-cu4/NEXT.md`); with a check there it holds on this set and fails at `witC` (the proxies of
`+collapse-lazy-atom` read an old root register of the goal's tree at an old target before `+forl`'s block, or `%4`'s,
defines it).  The whole set
(the adversarial variants, 800 random terms of depth 4 at `sndD` and at `sndS`, every 4th record of the registered
corpus, `enumF` at `sndS`, the unary tables) was run once in scratch (`track-cu4/T3.lean`, `t3.log`): 0 failures; with
no orphan reason 215 of the 794 fail. -/

def famGoF (St : Stk) (s : GenSf TM) : List Cx → Bool
  | [] => true
  | Cx.pend _ :: cx => famGoF St s cx
  | Cx.atom _ :: cx => famGoF St s cx
  | Cx.run g0 goal _ nG nR :: cx =>
    (let es := (TreapMap.tap s.g.cond).filterMap fun (k, (df, tag)) =>
       if HoonMap.get g0.cond k == some (df, tag) || tag.any (· == 1000000007) then Option.none else some df
     if es.isEmpty then true else
     let a := mkBlk (TreapMap.tap s.g.blocks)
     let rs := (RawStRunCheck.entL goal).map (DownParCondCheck.reachFrom a)
     let V := stkV (relSt nG nR St)
     let VW := stkV St
     let SV := DownParV.virtSoft (TreapMap.tap s.soft)
     let ds := SectCountCheck.defsOf s
     let ok (o : Nat) : Bool := g0.bo ≤ o && o < s.g.bo && (getB a o).isSome && rs.all fun r => !(r.getD o false)
     es.all fun df =>
       (DownParCondCheck.defLabs a df).any ok || (V.any fun (z, rs) => rs.contains df && ok z) ||
       (g0.re ≤ df && df < s.g.re && !(ds.contains df) && !(VW.any fun (_, rs) => rs.contains df) &&
         !(SV.any fun (_, rs) => rs.contains df))) &&
    famGoF St s cx

def famBF (cx : List Cx) (St : Stk) (s : GenSf TM) : Bool := s.g.drop || famGoF St s cx

/-- The step check; `one`: `+collapse-lazy-atom` (where it answers a register) and `+forl` are one step. -/
def scF (one : Bool) : StepC := fun nm cx St s =>
  (one && (nm == "forl" || (nm == "collapse" && match cx with | Cx.atom _ :: _ => true | _ => false))) ||
    famBF cx St s

def WF : WrS := fun cx R Gs f goal region s =>
  let cx' := Cx.run s.g goal region Gs.length R.length :: cx
  if !(famBF cx ((goal, R) :: Gs) s) then Option.none else
  match f cx' goal region s with
  | Option.none => Option.none
  | some (nex, s') => if !(famBF cx' ((nex.goal, R) :: Gs) s') then Option.none else some (nex, s')

def failsF (one : Bool) (snd : Nomm → NeedOrd → Bool) (l : List Nomm) : Nat :=
  (l.filter fun nm => !(WF [] [] [] (fun cx => runS (scF one) false (hookC 0) WF MeanForkCheck.envF snd cx [] []
    Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)).isSome).length

#guard failsF true sndD (ranS 6 sndD) == 0

/-- A witness of the failure between `+collapse-lazy-atom` and `+forl` (resp. `%4`'s block): `[7 [3 [0 1]] [6 [0 1] [0 2]
[0 3]]]`.  The goal of `[3 [0 1]]` is the need of the `%6` (root `%this r`, a fork with a cell need at each branch),
at an old target; `+collapse-lazy-atom` crashes at both fork labels through a proxy of `r`, and `r` is an old
register in a tree at an old label until `+forl`'s block takes it as its parameter. -/
def witC (four : Bool) : Nomm :=
  Nomm.n7 (if four then Nomm.n4 (Nomm.n0 1) else Nomm.n3 (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 1) (Nomm.n0 2) (Nomm.n0 3))

#guard failsF false sndD [witC false, witC true] == 2
#guard failsF true sndD [witC false, witC true] == 0

end SectCondOrph
end Raw
end SkaModel
end Formalization
