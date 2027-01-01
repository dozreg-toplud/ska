import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompDirectM
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRingCall
import proofs.Model.Ska.CompRunLC
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.CompUnproxyTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.SccLoopSoft
import proofs.Model.Ska.Sock
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`+run` at `mono` `|` with soft calls, `+crash-need` asking**: `medeLS` in `%1` on `%next` and
`collapseLazyAtomLS` in `%3`, `%4`, `%5`, and the HINT cases of `+run` (lines 4967 to 5059).  The hint cases (between the markers) follow the text of
`runLCHR` at `mono` `|`: every step of `CM` lifted, `+kerf` of `%12` as
`kerfS` (it reads `soft.gen` through `+kern`), nothing else of them reads `soft.gen` (`+simple-next`, `+past-if`,
`+lazy-bound`, `+past`, `+copy`, `+re`, `+emit`).  The case `%mean` (lines 5003 to 5043) is the soft run's
own text: the need of the trap's arm from `env.need` (`+callee-need`; `[%none ~]` with
a constant of `+mean-konst`), `%hmp` with its registers (`%hcp` with a constant) and the pop `%hte`, and where the trap
formula does not make that need by conses (`+sound`) the push is a soft call of kind `%mean`: `softNew` with `aux :=
[epil body]`, then `softBond`.  (`runLCHR` at `mono` `|` has no `soft.gen` and stays `none` at a `%mean`
with no constant.) -/
def runLCS2 [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nomm → CGoalL S → List Nat → CMS Map (NextL S)
  | Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let nex ← liftS (doneNext env.mine)
            pure nex.goal
        | g => pure g : CMS Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← runLCS2 env snd q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runLCS2 env snd p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyLS nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitLS ⟨laz, th⟩
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← runLCS2 env snd q (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runLCS2 env snd p (CGoalL.next nexh.laz nex2.th) region
          copyLS nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | Nomm.n0 ax, goal, _ =>
      if ax = 0 then liftS (bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none))
      else do
        let nex ← liftS (simpleNextM env.mine goal)
        if ax = 1 then pure nex else do
        let laz ← softFrom ax nex.laz
        match fromL ax laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | CGoalL.done =>
          match env.mine with
          | Rets.one => liftS (runLC env (Nomm.n1 k) CGoalL.done region)
          | Rets.pair a b => do
              let nex ← liftS (doneNext (S := S) (Rets.pair a b))
              let o ← medeLS nex.th k nex.laz
              pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env (Nomm.n1 k) g region)
  | Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runLCS2 env snd p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                runLCS2 env snd p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          runLCS2 env snd p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done =>
          match env.mine with
          | Rets.one => do
              let (o0, o1) ← liftS doneBlocks
              let r ← liftS re
              let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
              runLCS2 env snd p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
          | Rets.pair _ _ => fun _ => Option.none
  | Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done =>
          match env.mine with
          | Rets.one => do
              let pro ← liftS re
              let arg ← liftS re
              let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
              runLCS2 env snd p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
          | Rets.pair _ _ => fun _ => Option.none
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          runLCS2 env snd p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS Map (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          runLCS2 env snd p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done =>
            match env.mine with
            | Rets.one => do
                let (o0, o1) ← liftS doneBlocks
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
            | Rets.pair _ _ => fun _ => Option.none
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS Map Nat)
      let nexq ← runLCS2 env snd q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← runLCS2 env snd p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyLS nexp nexq.laz
  | Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLCS (runLCS2 env snd p) (runLCS2 env snd q)
          (runLCS2 env snd r) q r laz th region (layOfR env.rets)
      | _ => do
          let nex1 ← runLCS2 env snd r goal region
          let nex0 ← runLCS2 env snd q goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy : Lazy S := ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩
          let nexCond ← runLCS2 env snd p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          copyLS nexCond lazy
  | Nomm.n7 p q, goal, region => do
      let nex ← runLCS2 env snd q goal region
      runLCS2 env snd p nex.goal region
  | Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextM env.mine goal)
      let (don, rec, o) ← intoLS next a
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← runLCS2 env snd v (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← runLCS2 env snd q (CGoalL.next nexR.laz nexDon.th) region
      copyLS nexRec nexDon.laz
  | Nomm.n2 p q info, goal, region =>
      callLS env (runLCS2 env snd p) (runLCS2 env snd q) p q info goal region
-- BEGIN gen runlch:s2hint
-- the hint cases of `+run` (after the text of `runLCHG`, with one
-- difference: `+copy` reads `sofp.gen`, so it is `copyLS`)
  | Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then runLCS2 env snd q goal region else do
      let nex ← liftS (simpleNextM env.mine goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← runLCS2 env snd q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← runLCS2 env snd q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← runLCS2 env snd h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyLS nexToke nexFol.laz
      else do
      let nex ← liftS (simpleNextM env.mine goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [match traceTag? tag with | some _ => Pole.hte | Option.none => Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← runLCS2 env snd q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [match traceTag? tag with | some t => Pole.htp t toke body | Option.none => Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← runLCS2 env snd h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyLS nexToke nexFol2.laz
  | Nomm.mean p b q body k, goal, region =>
      let konst := meanKonst env b
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← liftS (simpleNextM env.mine goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hte], Termin.hop nex.th⟩)
          let nexFol1 ← runLCS2 env snd q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none [] Rets.one nexFol2.th.there (some body)
            softBond nexArg0 region : CMS Map (NextL S))
          let nexTrap ← runLCS2 env snd p (CGoalL.next nexArg.laz nexArg.th) region
          copyLS nexTrap nexFol2.laz
  | Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextM env.mine goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← runLCS2 env snd q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← runLCS2 env snd p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyLS nexRef nexPath.laz

end Comp
end SkaModel
end Formalization
