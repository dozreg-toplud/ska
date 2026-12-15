import lemmas.Ska.SccLoopReal
import lemmas.Ska.CompRunLC
import lemmas.Ska.CompRingCall
import lemmas.Run.Model.Ska.SccLoopSoft

/-! # Soft calls in the member compile: `runLCS` (README Gaps 21.15)

**What a soft call is** (`desk/lib/nock-compilation.hoon`), in five sentences.
1. A direct call `[%2 p q]` with no memo key is soft (`sof`, lines 3968 to 3975) when the
   subject formula does not make the callee's need `b-ned` by conses (`!(sound (made p sup)
   b-ned)`, `+sound-far`) and either the callee may read a part that is not sure to be a cell
   (`+need-soft b-ned b-sur less`) or `p` or `q` is hinted (`+hinted`).
2. At `mono` `|`, `+soft-new` (lines 4007 and 4019, arm at line 5196) puts in `soft.gen`, at
   the block `o` of the call, the entry `[kin b rin sub-ned b-sur o o o pro out aux ~]`
   (`kin` `%tail` under `%done`, else `%call`), and right after `+soft-bond` (line 4047) emits
   three hops `h → o' → l → o`, moves the entry to `o'` (with `head h`, `last l`) and hands the
   subject formula the lazy need `[*sure ~ [o' [sub-ned ~] ~ ~]~]` from `h` instead of
   `[sub-ned ~]` from `o`.
3. `soft.gen` is read again inside `+run`: `+kern` (under `+kerf` and `+lazy-shut`) records in a
   soft block what it would take apart there (`+soft-ask`, the field `req`) instead of emitting
   the ops, `+soft-less` leaves the soft bonds out of the size `+lazy-big` reads (`%6`,
   `+lazy-shut`), and `+soft-fork` makes `%6` on `%next` kerf its goal when a soft bond's need is
   not sound in both branches.
4. After the run `soft.gen` is read once more, by `finish` on `%done` (`+soft-done`, line 3569,
   after `+coerce-lazy`), which emits the blocks of each entry (`+soft-emit`): neither
   `+collapse-shape` nor `+bake-need` nor `+sure-of` reads it, so the `need-new` and `sur` of a
   member see a soft call only through the `laz` of the run.
5. A soft requirement does not fail the compile: a part the callee reads first thing (`sur`) is
   fetched with a crash, as the callee would crash on it, every other part is tried at run time
   and a noun that is not a cell sends the call to the callee's subject version, whole, and
   `+soft-emit` itself crashes only when `+soft-free` fails (line 5458).

**The model.**  `GenSf` is `Gen` with `soft.gen`, `CMS` its state monad, `liftS` a step of `CM`
on the `Gen` part.  `runLCS env snd` is `runLC env` (`Ska/CompRunLC.lean`, not changed) with the
direct call of `callL` taken when `env.sof` holds (`callLS`: `softNew`, `softBond`), `+kern` with
`softAsk` (`kernS`), and `+soft-less`, `+soft-fork` reading the state (`withSoft`); `snd` is
`+sound` (`code.long-ska`), read by `+soft-fork` only.  `memDoneMS` is `memDoneM` with `runLCS`
from an empty `soft.gen`.  With an empty `soft.gen` and no soft call, `runLCS` is `runLC`
(`runLCS_eq`, `Ska/SccLoopSoftEq.lean`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]











/-- **`+run` at `mono` `|` with soft calls**: `runLC` with `callLS`, `kernS`, `lazyShutS` and
`+soft-less` / `+soft-fork` reading `soft.gen`. -/
def runLCS [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL S → List Nat → CMS Map (NextL S)
  | sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CMS Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← runLCS env snd sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runLCS env snd sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← runLCS env snd sup q (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runLCS env snd sup p (CGoalL.next nexh.laz nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.done => fun _ => Option.none
  | sup, Nomm.n0 ax, goal, region => liftS (runLC env sup (Nomm.n0 ax) goal region)
  | sup, Nomm.n1 k, goal, region => liftS (runLC env sup (Nomm.n1 k) goal region)
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runLCS env snd sup p (CGoalL.next laz th) region else do
            let a ← liftS (collapseLazyAtomL ⟨laz, th⟩)
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                runLCS env snd sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          runLCS env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          runLCS env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          runLCS env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          runLCS env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← liftS (collapseLazyAtomL ⟨laz, th⟩)
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS Map (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          runLCS env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done => do
            let (o0, o1) ← liftS doneBlocks
            liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
        | CGoalL.next laz th => do
            let a ← liftS (collapseLazyAtomL ⟨laz, th⟩)
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS Map Nat)
      let nexq ← runLCS env snd sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← runLCS env snd sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      liftS (copyL nexp nexq.laz)
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLCS env.cod snd (runLCS env snd sup p) (runLCS env snd sup q)
          (runLCS env snd sup r) p q r 3 laz th region
      | _ => do
          let nex1 ← runLCS env snd sup r goal region
          let nex0 ← runLCS env snd sup q goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← runLCS env snd sup p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← lazyShutS o lazy
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← runLCS env snd (some p) q goal region
      runLCS env snd sup p nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← runLCS env snd sup v (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← runLCS env snd sup q (CGoalL.next nexR.laz nexDon.th) region
      liftS (copyL nexRec nexDon.laz)
  | sup, Nomm.n2 p q info, goal, region =>
      callLS env (runLCS env snd sup p) (runLCS env snd sup q) p q info sup goal region
  | _, _, _, _ => fun _ => Option.none

/-- An empty `soft.gen` on a state. -/
def GenSf.ofGen (g : Gen Map) : GenSf Map := ⟨g, HoonMap.empty, HoonMap.empty⟩

end Comp
end SkaModel

namespace SkaModel.SccLoop

open Nock Formalization.Hoon Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-- **The `%done` compile of a member with soft calls**: `memDoneM` with `runLCS env snd ~`
from an empty `soft.gen`; the chain after the run does not read `soft.gen` (sentence 4). -/
noncomputable def memDoneMS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (m : MemInfo) :
    Option (Out NeedOrd) :=
  (runLCS (S := CSet) (Map := TreapMap mugF) env snd Option.none m.nm CGoalL.done [] (GenSf.ofGen gen0)).bind
    fun (nex, g1) =>
      if nex.th.args ≠ [] then Option.none else
      (shapeColT nex.laz m.cape).bind fun ord =>
        (needOrdAllocRegs ord g1.g).bind fun (nedF, _) =>
          (sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok m.cape).map fun sur =>
            ⟨needToOrd (bakeNeed nedF (Sock.mk m.cape m.data)).1, sur⟩

/-- **The member compile of a real SCC with soft calls**: `compReal` with `memDoneMS` on `%done`;
`snd` is `+sound` on `code.long-ska`. -/
noncomputable def compRealS (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (b : Noun) (mode : Mode)
    (vn vs : Noun → NeedOrd) : Out NeedOrd :=
  let env := envView r.env r.scc vn vs
  let o := match mode with
    | Mode.done => memDoneMS env snd (r.info b)
    | _ => sweepM r mode env (r.info b)
  o.getD ⟨NeedOrd.none, NeedOrd.none⟩

/-- `cfgReal` with `compRealS`. -/
noncomputable def cfgRealS (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) : Cfg Noun NeedOrd :=
  ⟨r.scc, order, kids, NeedOrd.none, fun b a p => msgOrdKept a p (r.info b).cape, meetSure, compRealS r snd⟩

/-- **`DoneRet` with soft calls**: the `%done` compile returns on every view. -/
def DoneRetS (r : RealCfg) (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ b ∈ r.scc, ∀ vn vs, (memDoneMS (envView r.env r.scc vn vs) snd (r.info b)).isSome

theorem compRealS_done (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (b : Noun) (vn vs : Noun → NeedOrd)
    (o : Out NeedOrd) (h : memDoneMS (envView r.env r.scc vn vs) snd (r.info b) = some o) :
    compRealS r snd b Mode.done vn vs = o := by
  simp [compRealS, h]

end SkaModel.SccLoop
end Formalization
