import lemmas.Total.RetMono
import lemmas.Total.WalkMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+run` at `mono` `&` on every state: the run `runSM` (track RUM, run one, 2026-12-24)

The gate and the trap of `+run` are one bell at both values of `mono`.  The Hoon reads `mono` at three lines only
(4053 and 4065: the direct call; 4310: `%mean`); in every other branch the Nock at `mono` `&` does what it does at
`mono` `|`: it calls the arms that read `soft.gen` and `sofp.gen` (`+copy`, `+split`, `+kerf`, ..).  The model of the
walk at `mono` `&`, `liftS (runLCHR env snd true ..)`, is a run in `CM` with the plain arms: it is what the Nock
computes only from a state with no soft table.  The link of the trap is an induction on the nomm whose hypotheses
are asked at EVERY state, so it is stated of a run on every state:

* **`runSM env snd`**: the Hoon at `mono` `&`, soft tables as they are.  In the twelve constructors that do not
  read `mono` and at the indirect call its text is the text of `runLCS2` (`stepS env snd (runSM env snd)`:
  `runSM_step`); the direct call is `callDMS` (`callDMR` with `+kerf` reading `soft.gen` and the test of
  `soft.gen` at the call block, Hoon 4095); `%mean` with no constant is the dynamic hint at the tag `%mean` (Hoon
  4310: `runSM_meanD`), with a constant the text of `mono` `|`.
* **`runSM_lift`**: from a state with no soft table (`NoSf`: no part, no soft call) `runSM` is the lifted model.
  The proofs are track TOT's `monoStep_*` (`lemmas/Total/RetMono.lean`), over a run `R` that is the lifted model
  where `NoSf` (`RunLift`), in the place of `runMS`.
* **`runSM_le`**: `runSM` is monotone in the needs (`CallLeM`), on every state.

`runSM` is a definition of this file with a proved equation to the model of the top; no statement of the top
names it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- **The call blocks at `mono` `&`, reading `soft.gen`** (Hoon 4052 to 4082, then `+mono-try-call` at 4087):
`monoBlocksR` (`lemmas/Run/Model/Ska/CompRingCall.lean`) step by step in `CMS`, with `+kerf` as `kerfS`. -/
def monoBlocksRS (b : Bell) (rin key : Option Noun) (subNed : Need) (goal : CGoalL LS) : CMS TM (Nat × Nat) :=
  match key, goal with
  | Option.none, CGoalL.done => do
      let subPes ← Comp.liftS re
      let opt ← Comp.liftS (emit ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩)
      let pes ← Comp.liftS (emit ⟨[], [], jumpOpR b rin (some subPes) (flattenNeed subNed)⟩)
      let o ← Comp.liftS (monoTryCall subNed opt subPes pes)
      pure (subPes, o)
  | _, g => do
      let nex ← Comp.liftS (simpleNextL g)
      let (out, pro) ← kerfS nex
      let merged ← Comp.liftS re
      let subPes ← Comp.liftS re
      let merge ← Comp.liftS (emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩)
      let proOpt ← Comp.liftS re
      let proPes ← Comp.liftS re
      let opt ← Comp.liftS (emit ⟨[], [callOpR b rin key Option.none (flattenNeed subNed) proOpt],
        Termin.hop ⟨[some proOpt], merge⟩⟩)
      let pes ← Comp.liftS (emit ⟨[], [callOpR b rin key (some subPes) (flattenNeed subNed) proPes],
        Termin.hop ⟨[some proPes], merge⟩⟩)
      let o ← Comp.liftS (monoTryCall subNed opt subPes pes)
      pure (subPes, o)

/-- **The direct call at `mono` `&`, on every state** (Hoon 3981 to 4106 at `mono` `&`): `callDMR` over runs in
`CMS`, with `monoBlocksRS`, the test `(~(has by soft.gen) call-block)` of Hoon 4095 (`+soft-bond` where it says
yes: no walk at `mono` `&` from a state with no soft call comes there) and `+copy` reading `sofp.gen`.  The need
`sof` and the sure need `b-sur`, which the Hoon computes before it reads `mono`, are in no block. -/
def callDMS (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) :=
  let drop : Option Jmp := match goal with
    | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
    | _ => Option.none
  match drop with
  | some th => do
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) th) region : CMS TM (NextL LS))
      let nexFol ← Comp.liftS (pastL env.cod nexFol p region)
      let nexSub ← rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
      copyLS nexSub nexFol.laz
  | Option.none =>
      match memoNeed key (env.need b) with
      | some bNed => do
        let subNed ← Comp.liftS (needOrdAllocRegs bNed)
        let (subPes, callBlock) ← monoBlocksRS b (env.ring b) key subNed goal
        let nexArg0 : NextL LS := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
        let nexFol ← Comp.liftS (pastL env.cod nexFol p region)
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz
      | Option.none => fun _ => Option.none

/-- **`$` of `+run` at `mono` `&`, on every state.**  The cases that do not read `mono` are the text of `runLCS2`
(`lemmas/Run/Model/Ska/SccLoopSoft2.lean`, copied by `S/rum/src/mk.sh`; `runSM_step` says so); the direct call
and `%mean` are the Hoon's branches at `mono` `&`. -/
def runSM (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS)
  | sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CMS TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← runSM env snd sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runSM env snd sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyLS nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitLS ⟨laz, th⟩
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← runSM env snd sup q (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runSM env snd sup p (CGoalL.next nexh.laz nex2.th) region
          copyLS nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | _, Nomm.n0 ax, goal, _ =>
      if ax = 0 then liftS (bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none))
      else do
        let nex ← liftS (simpleNextL goal)
        if ax = 1 then pure nex else do
        let laz ← softFrom ax nex.laz
        match fromL ax laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env sup (Nomm.n1 k) g region)
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runSM env snd sup p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                runSM env snd sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          runSM env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          runSM env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          runSM env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          runSM env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          runSM env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done => do
            let (o0, o1) ← liftS doneBlocks
            liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS TM Nat)
      let nexq ← runSM env snd sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← runSM env snd sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyLS nexp nexq.laz
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLCS (runSM env snd sup p) (runSM env snd sup q)
          (runSM env snd sup r) q r laz th region
      | _ => do
          let nex1 ← runSM env snd sup r goal region
          let nex0 ← runSM env snd sup q goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy : Lazy LS := ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩
          let nexCond ← runSM env snd sup p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          copyLS nexCond lazy
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← runSM env snd (some p) q goal region
      runSM env snd sup p nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← intoLS next a
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← runSM env snd sup v (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← runSM env snd sup q (CGoalL.next nexR.laz nexDon.th) region
      copyLS nexRec nexDon.laz
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then runSM env snd sup q goal region else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← runSM env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← runSM env snd sup q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← runSM env snd sup h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyLS nexToke nexFol.laz
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← runSM env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← runSM env snd sup h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyLS nexToke nexFol2.laz
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← runSM env snd sup q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← runSM env snd sup p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyLS nexRef nexPath.laz
  | sup, Nomm.n2 p q info, goal, region =>
      match info with
      | Option.none => callLS env (runSM env snd sup p) (runSM env snd sup q) p q Option.none sup goal region
      | some (b, key) => callDMS env (runSM env snd sup p) (runSM env snd sup q) p q b key goal region
  | sup, Nomm.mean p b q body k, goal, region =>
      match meanKonst env b with
      | Option.none => do
          -- Hoon 4310: `$(nomm [%11 [%mean p.nomm] q.nomm body.nomm])`, the dynamic hint at the tag `%mean`
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let toke ← liftS (re)
          let epil ← liftS (emit ⟨[], [Pole.hde Tag.mean toke body], Termin.hop nex.th⟩)
          let nexFol1 ← runSM env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hdp Tag.mean toke body], Termin.hop nexFol2.th⟩)
          let nexToke ← runSM env snd sup p (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
          copyLS nexToke nexFol2.laz
      | some n => do
          -- Hoon 4313 to 4343 at a constant: the need of the arm is `[%none ~]`
          let subNed ← liftS (needOrdAllocRegs NeedOrd.none)
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩)
          let nexFol1 ← runSM env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p NeedOrd.none then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← runSM env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
          copyLS nexTrap nexFol2.laz

section

variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool}

/-! ## The text of `runSM` -/

/-- **Where the Hoon does not read `mono`, `runSM` is `stepS` of itself**: the text of `runLCS2` over the run
`runSM env snd`.  Not at a direct call and not at `%mean`. -/
theorem runSM_step (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat)
    (h2 : ∀ p q b key, nm ≠ Nomm.n2 p q (some (b, key))) (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k) :
    runSM env snd sup nm goal region = stepS env snd (runSM env snd) sup nm goal region := by
  cases nm with
  | n2 p q info =>
    cases info with
    | none => simp only [runSM, stepS]
    | some bk => exact absurd rfl (h2 p q bk.1 bk.2)
  | mean p b q body k => exact absurd rfl (hm p b q body k)
  | _ => simp only [runSM, stepS] <;> delta_matchers <;> rfl

/-- The direct call: `callDMS` over the runs of the parts. -/
theorem runSM_n2d (sup : Option Nomm) (p q : Nomm) (b : Bell) (key : Option Noun) (goal : CGoalL LS)
    (region : List Nat) :
    runSM env snd sup (Nomm.n2 p q (some (b, key))) goal region =
      callDMS env (runSM env snd sup p) (runSM env snd sup q) p q b key goal region := by
  simp only [runSM]

/-- **`%mean` with no constant is the dynamic hint at the tag `%mean`** (Hoon 4310). -/
theorem runSM_meanD (sup : Option Nomm) (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun)
    (hk : meanKonst env b = Option.none) (goal : CGoalL LS) (region : List Nat) :
    runSM env snd sup (Nomm.mean p b q body k) goal region =
      stepS env snd (runSM env snd) sup (Nomm.n11d Tag.mean p q body) goal region := by
  have ht : (!(hintDynamic Tag.mean)) = false := by decide
  simp only [runSM, stepS, hk, ht, Bool.false_eq_true, if_false]

/-- **`%mean` with a constant is the text of `mono` `|`.** -/
theorem runSM_meanK (sup : Option Nomm) (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun) {n : Noun}
    (hk : meanKonst env b = some n) (goal : CGoalL LS) (region : List Nat) :
    runSM env snd sup (Nomm.mean p b q body k) goal region =
      stepS env snd (runSM env snd) sup (Nomm.mean p b q body k) goal region := by
  simp only [runSM, stepS, hk]

end

/-! ## From a state with no soft table `runSM` is the lifted model

The proofs below the shadowed names are track TOT's (`lemmas/Total/RetMono.lean` 82 to 382, 584 to 603, 668 to
699; `lemmas/Total/LiftS.lean` 240 to 283), copied by `S/rum/src/mk.sh` with a run `R` of the class `RunLift` in the
place of `runMS env snd` and `NoSf` in the place of `NoPart`. -/

/-- No soft table: no label names a part, and `soft.gen` is empty. -/
def NoSf (s : GenSf TM) : Prop := NoPart s ∧ ∀ l, HoonMap.get s.soft l = none

theorem NoSf.lift {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (hs : NoSf s)
    (h : Comp.liftS m s = some (a, s')) : NoSf s' :=
  ⟨hs.1.lift h, fun l => by rw [(RunSpec.liftS_soft h).1]; exact hs.2 l⟩

theorem noSf_gen0 : NoSf (GenSf.ofGen (gen0 : Comp.Gen TM)) := ⟨noPart_gen0, fun l => HoonMap.get_empty l⟩

/-- **A run that is the lifted model where there is no soft table.** -/
class RunLift (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (R : RunFn) : Prop where
  at_ : ∀ (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM), NoSf s →
    R sup nm goal region s = Comp.liftS (runLCHR env snd true sup nm goal region) s

namespace SM

/-! The names of TOT's lemmas, at `NoSf` and at a run of the class. -/

theorem liftP_bind {α β : Type} {x : CMS TM α} {y : CM TM α} {f : α → CMS TM β} {g : α → CM TM β}
    (hx : ∀ s : GenSf TM, NoSf s → x s = Comp.liftS y s)
    (hf : ∀ a (s : GenSf TM), NoSf s → f a s = Comp.liftS (g a) s)
    (s : GenSf TM) (hs : NoSf s) : (x >>= f) s = Comp.liftS (y >>= g) s := by
  rw [liftS_bind]
  show (x s).bind (fun p => f p.1 p.2) = (Comp.liftS y s).bind (fun p => Comp.liftS (g p.1) p.2)
  rw [hx s hs]
  cases h : Comp.liftS y s with
  | none => rfl
  | some r =>
    obtain ⟨a, s'⟩ := r
    show f a s' = Comp.liftS (g a) s'
    exact hf a s' (hs.lift h)

theorem copyLS_lift (first : NextL LS) (second : Lazy LS) (s : GenSf TM) (hs : NoSf s) :
    copyLS first second s = Comp.liftS (copyL first second) s := Total.copyLS_lift first second s hs.1

theorem medeLS_lift (th : Jmp) (som : Noun) (laz : Lazy LS) (s : GenSf TM) (hs : NoSf s) :
    medeLS th som laz s = Comp.liftS (medeL th som laz) s := Total.medeLS_lift th som laz s hs.1

theorem softFrom_lift (ax : Nat) (laz : Lazy LS) (s : GenSf TM) (hs : NoSf s) :
    softFrom ax laz s = some (laz, s) := Total.softFrom_lift ax laz s hs.1

theorem kerfS_lift (nex : NextL LS) (s : GenSf TM) (hs : NoSf s) : kerfS nex s = Comp.liftS (kerf nex) s :=
  Total.kerfS_lift nex s hs.1

theorem lerfS_lift (nex : NextL LS) (q r : Nomm) (s : GenSf TM) (hs : NoSf s) :
    lerfS nex q r s = Comp.liftS (lerf nex q r) s := Total.lerfS_lift nex q r s hs.1

theorem splitLS_lift (nex : NextL LS) (s : GenSf TM) (hs : NoSf s) :
    splitLS nex s = Comp.liftS (splitL nex) s := RunSpec.splitLS_lift nex s hs.1

theorem intoLS_lift (nex : NextL LS) (axe : Nat) (s : GenSf TM) (hs : NoSf s) :
    intoLS nex axe s = Comp.liftS (intoL nex axe) s := RunSpec.intoLS_lift nex axe s hs.1

theorem collapseLS_lift (nex : NextL LS) (s : GenSf TM) (hs : NoSf s) :
    collapseLazyAtomLS nex s = Comp.liftS (collapseLazyAtomL nex) s := RunSpec.collapseLS_lift nex s hs.1

section Six

variable {Rp Rq Rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
  {rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)}

/-- **`sixNextSimpleCS` over runs that are lifted where there is no part is the lifted `sixNextSimpleC`.** -/
theorem sixNextSimpleCS_lift
    (hp : ∀ goal region (s : GenSf TM), NoSf s → Rp goal region s = liftS (rp goal region) s)
    (hq : ∀ goal region (s : GenSf TM), NoSf s → Rq goal region s = liftS (rq goal region) s)
    (hr : ∀ goal region (s : GenSf TM), NoSf s → Rr goal region s = liftS (rr goal region) s)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s : GenSf TM) (hs : NoSf s) :
    sixNextSimpleCS Rp Rq Rr laz th region s = liftS (sixNextSimpleC rp rq rr laz th region) s := by
  unfold sixNextSimpleCS sixNextSimpleC
  refine liftP_bind (fun _ _ => rfl) (fun o0 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun o1 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun ⟨s0, s1⟩ s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun rid s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun condBefore s hs => ?_) s hs
  refine liftP_bind (hr _ _) (fun nex1 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun condBetween s hs => ?_) s hs
  refine liftP_bind (hq _ _) (fun nex0 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun ⟨lazy, yes, nuh⟩ s hs => ?_) s hs
  dsimp only
  exact liftP_bind (hp _ _) (fun nexCond s hs => copyLS_lift nexCond lazy s hs) s hs

/-- **`sixNextLCS` over runs that are lifted where there is no part is the lifted `sixNextLC`.** -/
theorem sixNextLCS_lift
    (hp : ∀ goal region (s : GenSf TM), NoSf s → Rp goal region s = liftS (rp goal region) s)
    (hq : ∀ goal region (s : GenSf TM), NoSf s → Rq goal region s = liftS (rq goal region) s)
    (hr : ∀ goal region (s : GenSf TM), NoSf s → Rr goal region s = liftS (rr goal region) s)
    (q r : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) (s : GenSf TM) (hs : NoSf s) :
    sixNextLCS Rp Rq Rr q r laz th region s = liftS (sixNextLC rp rq rr q r laz th region) s := by
  unfold sixNextLCS sixNextLC
  by_cases hn : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [if_pos hn, if_pos hn]
    refine liftP_bind (lerfS_lift _ q r) (fun ler s hs => ?_) s hs
    cases ler with
    | some n => exact sixNextSimpleCS_lift hp hq hr _ _ _ s hs
    | none =>
      exact liftP_bind (kerfS_lift _) (fun ⟨out, pro⟩ s hs => sixNextSimpleCS_lift hp hq hr _ _ _ s hs) s hs
  · rw [if_neg hn, if_neg hn]
    exact sixNextSimpleCS_lift hp hq hr _ _ _ s hs

end Six

section

variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} [RunLift env snd R]

theorem runMS_at {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat} {s : GenSf TM}
    (hs : NoSf s) : R sup nm goal region s = Comp.liftS (runLCHR env snd true sup nm goal region) s :=
  RunLift.at_ sup nm goal region s hs

/-- A lifted step, then a continuation that is lifted where there is no part. -/
theorem lb {α β : Type} {y : CM TM α} {f : α → CMS TM β} {g : α → CM TM β}
    (hf : ∀ a (s : GenSf TM), NoSf s → f a s = liftS (g a) s) (s : GenSf TM) (hs : NoSf s) :
    (liftS y >>= f) s = liftS (y >>= g) s :=
  liftP_bind (fun _ _ => rfl) hf s hs

/-- A sub-run, then a continuation that is lifted where there is no part. -/
theorem rb {β : Type} {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat}
    {f : NextL LS → CMS TM β} {g : NextL LS → CM TM β}
    (hf : ∀ a (s : GenSf TM), NoSf s → f a s = liftS (g a) s) (s : GenSf TM) (hs : NoSf s) :
    (R sup nm goal region >>= f) s = liftS (runLCHR env snd true sup nm goal region >>= g) s :=
  liftP_bind (fun _ hs => runMS_at hs) hf s hs

/-- The end of most cases: a sub-run, then `+copy` of what it hands back with a need that waited. -/
theorem rcopy {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat} (w : Lazy LS)
    (s : GenSf TM) (hs : NoSf s) :
    (R sup nm goal region >>= fun nex => copyLS nex w) s =
      liftS (runLCHR env snd true sup nm goal region >>= fun nex => copyL nex w) s :=
  rb (fun nex s hs => copyLS_lift nex w s hs) s hs

/-! ## The cases that are the text of `stepS` -/

theorem monoStep_cons (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.cons p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.cons p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine liftP_bind (fun s hs => ?_) (fun goal' s hs => ?_) s hs
  · cases goal with
    | done =>
      dsimp only
      refine lb (fun r s hs => ?_) s hs
      refine lb (fun o s hs => ?_) s hs
      rfl
    | next laz th => rfl
    | pick z o => rfl
  · cases goal' with
    | done => rfl
    | pick z o =>
      dsimp only
      refine lb (fun o s hs => ?_) s hs
      refine rb (fun nex2 s hs => ?_) s hs
      refine lb (fun nex2' s hs => ?_) s hs
      exact rcopy _ s hs
    | next laz th =>
      dsimp only
      refine liftP_bind (splitLS_lift _) (fun x s hs => ?_) s hs
      obtain ⟨hed, tel, o⟩ := x
      dsimp only
      refine lb (fun nexh s hs => ?_) s hs
      refine rb (fun nex2 s hs => ?_) s hs
      refine lb (fun nex2' s hs => ?_) s hs
      exact rcopy _ s hs

theorem monoStep_n0 (sup : Option Nomm) (ax : Nat) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n0 ax) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n0 ax) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  by_cases h0 : ax = 0
  · rw [if_pos h0, if_pos h0]
    cases goal <;> rfl
  · rw [if_neg h0, if_neg h0]
    refine lb (fun nex s hs => ?_) s hs
    by_cases h1 : ax = 1
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      rw [cms_bind_some _ (softFrom_lift ax nex.laz s hs)]
      cases fromL ax nex.laz <;> rfl

theorem monoStep_n1 (sup : Option Nomm) (k : Noun) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n1 k) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n1 k) goal region) s := by
  simp only [stepS]
  cases goal with
  | next laz th =>
    simp only [runLCHR, runLCHG, runLCX]
    exact liftP_bind (medeLS_lift th k laz) (fun o _ _ => by rfl) s hs
  | done => simp only [runLCHR, runLCHG, runLC, runLCG, runLCX]
  | pick z o => simp only [runLCHR, runLCHG, runLC, runLCG, runLCX]

theorem monoStep_n3 (sup : Option Nomm) (p : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n3 p) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n3 p) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  cases goal with
  | next laz th =>
    dsimp only
    by_cases hn : noneEquivalentL laz = true
    · rw [if_pos hn, if_pos hn]; exact runMS_at hs
    · rw [if_neg hn, if_neg hn]
      refine liftP_bind (collapseLS_lift _) (fun a s hs => ?_) s hs
      cases a with
      | none => rfl
      | some x =>
        obtain ⟨r, o⟩ := x
        dsimp only
        refine lb (fun y s hs => ?_) s hs
        obtain ⟨z, o'⟩ := y
        dsimp only
        refine lb (fun r' s hs => ?_) s hs
        refine lb (fun oc s hs => ?_) s hs
        exact runMS_at hs
  | pick z o =>
    dsimp only
    refine lb (fun r s hs => ?_) s hs
    refine lb (fun oc s hs => ?_) s hs
    exact runMS_at hs
  | done =>
    dsimp only
    refine lb (fun y s hs => ?_) s hs
    obtain ⟨o0, o1⟩ := y
    dsimp only
    refine lb (fun r s hs => ?_) s hs
    refine lb (fun oc s hs => ?_) s hs
    exact runMS_at hs

theorem monoStep_n4 (sup : Option Nomm) (p : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n4 p) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n4 p) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  cases goal with
  | done =>
    dsimp only
    refine lb (fun pro s hs => ?_) s hs
    refine lb (fun arg s hs => ?_) s hs
    refine lb (fun o s hs => ?_) s hs
    exact runMS_at hs
  | pick z o =>
    dsimp only
    refine lb (fun pro s hs => ?_) s hs
    refine lb (fun arg s hs => ?_) s hs
    refine lb (fun o s hs => ?_) s hs
    exact runMS_at hs
  | next laz th =>
    dsimp only
    refine liftP_bind (collapseLS_lift _) (fun a s hs => ?_) s hs
    refine liftP_bind (fun s hs => ?_) (fun x s hs => ?_) s hs
    · cases a with
      | some x => rfl
      | none =>
        dsimp only
        refine lb (fun r s hs => ?_) s hs
        by_cases ha : th.args = []
        · rw [if_pos ha, if_pos ha]; rfl
        · rw [if_neg ha, if_neg ha]; rfl
    · obtain ⟨pro, th'⟩ := x
      dsimp only
      refine lb (fun arg s hs => ?_) s hs
      refine lb (fun o s hs => ?_) s hs
      exact runMS_at hs

theorem monoStep_n5 (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n5 p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n5 p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine lb (fun rp s hs => ?_) s hs
  refine lb (fun rq s hs => ?_) s hs
  refine liftP_bind (fun s hs => ?_) (fun o s hs => ?_) s hs
  · cases goal with
    | pick z o => rfl
    | done =>
      dsimp only
      refine lb (fun y s hs => ?_) s hs
      rfl
    | next laz th =>
      dsimp only
      refine liftP_bind (collapseLS_lift _) (fun a s hs => ?_) s hs
      cases a with
      | none =>
        dsimp only
        by_cases ha : th.args = []
        · rw [if_pos ha, if_pos ha]
        · rw [if_neg ha, if_neg ha]; rfl
      | some x =>
        obtain ⟨r, o⟩ := x
        dsimp only
        refine lb (fun y s hs => ?_) s hs
        rfl
  · refine rb (fun nexq s hs => ?_) s hs
    refine lb (fun nexq' s hs => ?_) s hs
    exact rcopy _ s hs

theorem monoStep_n6 (sup : Option Nomm) (p q r : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n6 p q r) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n6 p q r) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  cases goal with
  | next laz th =>
    dsimp only
    exact sixNextLCS_lift (Rp := R sup p) (Rq := R sup q) (Rr := R sup r)
      (rp := runLCHR env snd true sup p) (rq := runLCHR env snd true sup q) (rr := runLCHR env snd true sup r)
      (fun _ _ _ hs => runMS_at hs) (fun _ _ _ hs => runMS_at hs) (fun _ _ _ hs => runMS_at hs)
      q r laz th region s hs
  | done =>
    dsimp only
    refine rb (fun nex1 s hs => ?_) s hs
    refine rb (fun nex0 s hs => ?_) s hs
    refine lb (fun yes s hs => ?_) s hs
    refine lb (fun nuh s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    by_cases h0 : nex0.th.args ≠ []
    · rw [if_pos h0, if_pos h0]; rfl
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : nex1.th.args ≠ []
      · rw [if_pos h1, if_pos h1]; rfl
      · rw [if_neg h1, if_neg h1]
        exact rcopy _ s hs
  | pick z o =>
    dsimp only
    refine rb (fun nex1 s hs => ?_) s hs
    refine rb (fun nex0 s hs => ?_) s hs
    refine lb (fun yes s hs => ?_) s hs
    refine lb (fun nuh s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    by_cases h0 : nex0.th.args ≠ []
    · rw [if_pos h0, if_pos h0]; rfl
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : nex1.th.args ≠ []
      · rw [if_pos h1, if_pos h1]; rfl
      · rw [if_neg h1, if_neg h1]
        exact rcopy _ s hs

theorem monoStep_n7 (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n7 p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n7 p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine rb (fun nex s hs => ?_) s hs
  exact runMS_at hs

theorem monoStep_n10 (sup : Option Nomm) (a : Nat) (v q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n10 a v q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n10 a v q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine lb (fun next s hs => ?_) s hs
  refine liftP_bind (intoLS_lift _ _) (fun x s hs => ?_) s hs
  obtain ⟨don, rec, o⟩ := x
  dsimp only
  refine lb (fun nexR s hs => ?_) s hs
  refine rb (fun nexDon s hs => ?_) s hs
  refine lb (fun nexDon' s hs => ?_) s hs
  exact rcopy _ s hs

theorem monoStep_n11s (sup : Option Nomm) (tag : Nat) (q : Nomm) (body : Noun) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n11s tag q body) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n11s tag q body) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  by_cases ht : (!(hintStatic tag)) = true
  · rw [if_pos ht, if_pos ht]; exact runMS_at hs
  · rw [if_neg ht, if_neg ht]
    refine lb (fun nex s hs => ?_) s hs
    refine lb (fun nex' s hs => ?_) s hs
    refine lb (fun epil s hs => ?_) s hs
    refine rb (fun nexFol s hs => ?_) s hs
    refine lb (fun nexFol' s hs => ?_) s hs
    refine lb (fun prol s hs => ?_) s hs
    rfl

theorem monoStep_n11d (sup : Option Nomm) (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n11d tag h q body) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n11d tag h q body) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  by_cases ht : (!(hintDynamic tag)) = true
  · rw [if_pos ht, if_pos ht]
    refine rb (fun nexFol s hs => ?_) s hs
    by_cases hsafe : safeNomm h = true
    · rw [if_pos hsafe, if_pos hsafe]; rfl
    · rw [if_neg hsafe, if_neg hsafe]
      refine lb (fun nexFol' s hs => ?_) s hs
      exact rcopy _ s hs
  · rw [if_neg ht, if_neg ht]
    refine lb (fun nex s hs => ?_) s hs
    refine lb (fun nex' s hs => ?_) s hs
    refine lb (fun toke s hs => ?_) s hs
    refine lb (fun epil s hs => ?_) s hs
    refine rb (fun nexFol1 s hs => ?_) s hs
    refine lb (fun nexFol2 s hs => ?_) s hs
    refine lb (fun prol s hs => ?_) s hs
    exact rcopy _ s hs

theorem monoStep_n12 (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n12 p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n12 p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine lb (fun nex s hs => ?_) s hs
  refine liftP_bind (kerfS_lift _) (fun x s hs => ?_) s hs
  obtain ⟨out, pro⟩ := x
  dsimp only
  refine lb (fun rPath s hs => ?_) s hs
  refine lb (fun rRef s hs => ?_) s hs
  refine lb (fun oSpy s hs => ?_) s hs
  refine rb (fun nexPath s hs => ?_) s hs
  refine lb (fun nexPath' s hs => ?_) s hs
  exact rcopy _ s hs

/-- The indirect call `[%2 p q ~]`. -/
theorem monoStep_n2i (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n2 p q Option.none) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n2 p q Option.none) goal region) s := by
  simp only [stepS, callLS, runLCHR, runLCHG, runLCX, callLMR, callLR]
  refine lb (fun nex s hs => ?_) s hs
  refine liftP_bind (kerfS_lift _) (fun x s hs => ?_) s hs
  obtain ⟨out, pro⟩ := x
  dsimp only
  refine lb (fun rSub s hs => ?_) s hs
  refine lb (fun rFol s hs => ?_) s hs
  refine lb (fun o s hs => ?_) s hs
  refine rb (fun nexFol s hs => ?_) s hs
  refine lb (fun nexFol' s hs => ?_) s hs
  exact rcopy _ s hs

/-- The end of a direct call (`call_tail`), lifted. -/
theorem callTail_lift (sup : Option Nomm) (p q : Nomm) (region : List Nat) (nexArg : NextL LS) (s : GenSf TM)
    (hs : NoSf s) :
    (do
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else R sup q (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
        let nexFol ← Comp.liftS (pastL env.cod nexFol p region)
        let nexSub ← R sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz : CMS TM (NextL LS)) s =
      Comp.liftS (do
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else runLCHR env snd true sup q (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM TM (NextL LS))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← runLCHR env snd true sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz) s := by
  refine liftP_bind (fun s hs => ?_) (fun nexFol s hs => ?_) s hs
  · by_cases hsafe : safeFolFol q = true
    · rw [if_pos hsafe, if_pos hsafe]; rfl
    · rw [if_neg hsafe, if_neg hsafe]; exact runMS_at hs
  · refine lb (fun nexFol' s hs => ?_) s hs
    exact rcopy _ s hs

theorem monoStep_meanK (hsnd : SndOK snd) (sup : Option Nomm) (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) {n : Noun} (hk : meanKonst env b = some n) (goal : CGoalL LS) (region : List Nat)
    (s : GenSf TM) (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.mean p b q body k) goal region s =
      liftS (runLCHR env snd true sup (Nomm.mean p b q body k) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX, hk]
  refine lb (fun subNed s hs => ?_) s hs
  refine lb (fun nex s hs => ?_) s hs
  refine lb (fun nex' s hs => ?_) s hs
  refine lb (fun epil s hs => ?_) s hs
  refine rb (fun nexFol1 s hs => ?_) s hs
  refine lb (fun nexFol2 s hs => ?_) s hs
  refine lb (fun prol s hs => ?_) s hs
  have hsn : snd p NeedOrd.none = true := (hsnd p).1
  simp only [hsn, if_true, Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
  exact rcopy _ s hs

theorem monoStep_meanD (sup : Option Nomm) (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (hk : meanKonst env b = Option.none) (goal : CGoalL LS) (region : List Nat)
    (s : GenSf TM) (hs : NoSf s) :
    stepS env snd (R) sup (Nomm.n11d Tag.mean p q body) goal region s =
      liftS (runLCHR env snd true sup (Nomm.mean p b q body k) goal region) s := by
  have ht : (!(hintDynamic Tag.mean)) = false := by decide
  simp only [stepS, runLCHR, runLCHG, runLCX, hk, ht, Bool.false_eq_true, if_false, if_true]
  refine lb (fun nex s hs => ?_) s hs
  refine lb (fun nex' s hs => ?_) s hs
  refine lb (fun toke s hs => ?_) s hs
  refine lb (fun epil s hs => ?_) s hs
  refine rb (fun nexFol1 s hs => ?_) s hs
  refine lb (fun nexFol2 s hs => ?_) s hs
  refine lb (fun prol s hs => ?_) s hs
  exact rcopy _ s hs

/-! ## The direct call (not in TOT's file: there it is proved through `Ret`) -/

theorem monoBlocksRS_lift (b : Bell) (rin key : Option Noun) (subNed : Need) (goal : CGoalL LS) (s : GenSf TM)
    (hs : NoSf s) :
    monoBlocksRS b rin key subNed goal s = Comp.liftS (monoBlocksR b rin key subNed goal) s := by
  unfold monoBlocksRS monoBlocksR
  cases key <;> cases goal <;> dsimp only
  all_goals first
    | (refine lb (fun subPes s hs => ?_) s hs
       refine lb (fun opt s hs => ?_) s hs
       refine lb (fun pes s hs => ?_) s hs
       refine lb (fun o s hs => ?_) s hs
       rfl)
    | (refine lb (fun nex s hs => ?_) s hs
       refine liftP_bind (kerfS_lift _) (fun x s hs => ?_) s hs
       obtain ⟨out, pro⟩ := x
       dsimp only
       refine lb (fun merged s hs => ?_) s hs
       refine lb (fun subPes s hs => ?_) s hs
       refine lb (fun merge s hs => ?_) s hs
       refine lb (fun proOpt s hs => ?_) s hs
       refine lb (fun proPes s hs => ?_) s hs
       refine lb (fun opt s hs => ?_) s hs
       refine lb (fun pes s hs => ?_) s hs
       refine lb (fun o s hs => ?_) s hs
       rfl)

/-- The test of `soft.gen` at the call block says no where `soft.gen` is empty. -/
theorem withSoft_none {α : Type} (o : Nat) (a b : CMS TM α) (s : GenSf TM) (hs : NoSf s) :
    (withSoft fun sf => if sf o then a else b) s = b s := by
  show (if s.isSoft o = true then a else b) s = b s
  have h : s.isSoft o = false := by
    show (HoonMap.get s.soft o).isSome = false
    rw [hs.2 o]; rfl
  rw [h]; rfl

set_option hygiene false in
/-- The call proper of `callDMS_lift` (after the test "pure callee, product not used" said no). -/
local macro "dm_call" : tactic => `(tactic| (
  (try dsimp only)
  cases memoNeed key (env.need b) with
  | none => rfl
  | some bNed =>
    dsimp only
    refine lb (fun subNed s hs => ?_) s hs
    refine liftP_bind (monoBlocksRS_lift _ _ _ _ _) (fun x s hs => ?_) s hs
    obtain ⟨subPes, cb⟩ := x
    dsimp only
    refine (cms_bind_some _ (?_ : _ = some ((⟨ofSure (lazyReg subPes), jmp0 cb⟩ : NextL LS), s))).trans ?_
    · exact withSoft_none cb _ _ s hs
    · exact callTail_lift sup p q region ⟨ofSure (lazyReg subPes), jmp0 cb⟩ s hs))

/-- **The direct call at `mono` `&`**: `callDMS` over a run of the class is the lifted `callDMR`. -/
theorem callDMS_lift (sup : Option Nomm) (p q : Nomm) (b : Bell) (key : Option Noun) (goal : CGoalL LS)
    (region : List Nat) (s : GenSf TM) (hs : NoSf s) :
    callDMS env (R sup p) (R sup q) p q b key goal region s =
      Comp.liftS (callDMR env (runLCHR env snd true sup p) (runLCHR env snd true sup q) p q b key goal region) s := by
  unfold callDMS callDMR
  dsimp only
  cases goal with
  | next laz th =>
    by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · simp only [hd, if_true]
      exact callTail_lift sup p q region ⟨ofSure Sure.bunt, th⟩ s hs
    · simp only [hd, if_false]
      dm_call
  | pick z o => dm_call
  | done => dm_call

end

end SM

/-! ## The induction -/

/-- The number of constructors of a nomm. -/
def nsz : Nomm → Nat
  | Nomm.cons p q => nsz p + nsz q + 1
  | Nomm.n0 _ => 1
  | Nomm.n1 _ => 1
  | Nomm.n2 p q _ => nsz p + nsz q + 1
  | Nomm.n3 p => nsz p + 1
  | Nomm.n4 p => nsz p + 1
  | Nomm.n5 p q => nsz p + nsz q + 1
  | Nomm.n6 p q r => nsz p + nsz q + nsz r + 1
  | Nomm.n7 p q => nsz p + nsz q + 1
  | Nomm.n10 _ v q => nsz v + nsz q + 1
  | Nomm.n11s _ q _ => nsz q + 1
  | Nomm.n11d _ h q _ => nsz h + nsz q + 1
  | Nomm.n12 p q => nsz p + nsz q + 1
  | Nomm.mean p _ q _ _ => nsz p + nsz q + 1

section

variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool}

/-- **`stepS` reads its run at the parts of the nomm only.** -/
theorem stepS_congr {R R' : RunFn} (nm : Nomm)
    (h : ∀ nm', nsz nm' < nsz nm → ∀ sup, R sup nm' = R' sup nm') (sup : Option Nomm) (goal : CGoalL LS)
    (region : List Nat) : stepS env snd R sup nm goal region = stepS env snd R' sup nm goal region := by
  cases nm with
  | cons p q =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hp, hq]
  | n0 ax => simp only [stepS]
  | n1 k => simp only [stepS]
  | n2 p q info =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hp, hq]
  | n3 p =>
    have hp := h p (by simp only [nsz]; omega)
    simp only [stepS, hp]
  | n4 p =>
    have hp := h p (by simp only [nsz]; omega)
    simp only [stepS, hp]
  | n5 p q =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hp, hq]
  | n6 p q r =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    have hr := h r (by simp only [nsz]; omega)
    simp only [stepS, hp, hq, hr]
  | n7 p q =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hp, hq]
  | n10 a v q =>
    have hv := h v (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hv, hq]
  | n11s tag q body =>
    have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hq]
  | n11d tag x q body =>
    have hx := h x (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hx, hq]
  | n12 p q =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hp, hq]
  | mean p b q body k =>
    have hp := h p (by simp only [nsz]; omega); have hq := h q (by simp only [nsz]; omega)
    simp only [stepS, hp, hq]

open Classical in
/-- `runSM` at the nomms below a size, the lifted model at the others: a run of the class once `runSM` is the
lifted model below that size. -/
noncomputable def runSMBelow (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (n : Nat) : RunFn :=
  fun sup nm goal region s =>
    if nsz nm < n then runSM env snd sup nm goal region s
    else Comp.liftS (runLCHR env snd true sup nm goal region) s

theorem runSMBelow_eq {n : Nat} {nm : Nomm} (h : nsz nm < n) (sup : Option Nomm) :
    runSM env snd sup nm = runSMBelow env snd n sup nm := by
  funext goal region s
  exact (if_pos h).symm

theorem runSM_lift_aux (hsnd : SndOK snd) : ∀ (n : Nat) (nm : Nomm), nsz nm < n → ∀ (sup : Option Nomm)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM), NoSf s →
    runSM env snd sup nm goal region s = Comp.liftS (runLCHR env snd true sup nm goal region) s
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, nm, hn => by
    intro sup goal region s hs
    have ih := runSM_lift_aux hsnd n
    haveI : RunLift env snd (runSMBelow env snd n) := ⟨fun sup nm' goal region s hs => by
      by_cases h : nsz nm' < n
      · exact (if_pos h).trans (ih nm' h sup goal region s hs)
      · exact if_neg h⟩
    have hsub : ∀ nm', nsz nm' < nsz nm → ∀ sup, runSM env snd sup nm' = runSMBelow env snd n sup nm' :=
      fun nm' h sup => runSMBelow_eq (by omega) sup
    have step : ∀ (h2 : ∀ p q b key, nm ≠ Nomm.n2 p q (some (b, key)))
        (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k),
        runSM env snd sup nm goal region s = stepS env snd (runSMBelow env snd n) sup nm goal region s :=
      fun h2 hm => by rw [runSM_step sup nm goal region h2 hm, stepS_congr nm hsub]
    cases nm with
    | cons p q => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_cons sup p q goal region s hs)
    | n0 ax => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n0 sup ax goal region s hs)
    | n1 k => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n1 sup k goal region s hs)
    | n3 p => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n3 sup p goal region s hs)
    | n4 p => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n4 sup p goal region s hs)
    | n5 p q => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n5 sup p q goal region s hs)
    | n6 p q r => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n6 sup p q r goal region s hs)
    | n7 p q => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n7 sup p q goal region s hs)
    | n10 a v q => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n10 sup a v q goal region s hs)
    | n11s tag q body =>
      exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n11s sup tag q body goal region s hs)
    | n11d tag x q body =>
      exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n11d sup tag x q body goal region s hs)
    | n12 p q => exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n12 sup p q goal region s hs)
    | n2 p q info =>
      cases info with
      | none =>
        exact (step (by intros; nofun) (by intros; nofun)).trans (SM.monoStep_n2i sup p q goal region s hs)
      | some bk =>
        obtain ⟨b, key⟩ := bk
        have hp := hsub p (by simp only [nsz]; omega) sup
        have hq := hsub q (by simp only [nsz]; omega) sup
        rw [runSM_n2d, hp, hq]
        refine (SM.callDMS_lift (snd := snd) (R := runSMBelow env snd n) sup p q b key goal region s hs).trans ?_
        simp only [runLCHR, runLCHG, runLCX, callLMR]
    | mean p b q body k =>
      have hp := hsub p (by simp only [nsz]; omega)
      have hq := hsub q (by simp only [nsz]; omega)
      cases hk : meanKonst env b with
      | none =>
        rw [runSM_meanD sup p q b body k hk, stepS_congr (R' := runSMBelow env snd n) (Nomm.n11d Tag.mean p q body)
          (fun nm' h sup => runSMBelow_eq (by simp only [nsz] at h hn; omega) sup)]
        exact SM.monoStep_meanD sup p q b body k hk goal region s hs
      | some v =>
        rw [runSM_meanK sup p q b body k hk, stepS_congr (Nomm.mean p b q body k) hsub]
        exact SM.monoStep_meanK hsnd sup p q b body k hk goal region s hs

/-- **THE MODEL THEOREM: from a state with no soft table, `runSM` is the model of the walk at `mono` `&`**
(`runModel true`), where `+sound` passes a need `[%none ~]` (`SndOK`: `sndOK_sndOf`). -/
theorem runSM_lift (hsnd : SndOK snd) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat)
    (s : GenSf TM) (hs : NoSf s) :
    runSM env snd sup nm goal region s = Comp.liftS (runLCHR env snd true sup nm goal region) s :=
  runSM_lift_aux hsnd (nsz nm + 1) nm (Nat.lt_succ_self _) sup goal region s hs

/-- At the start of a compile (`gen0`, no soft table). -/
theorem runSM_gen0 (hsnd : SndOK snd) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) :
    runSM env snd sup nm goal region (GenSf.ofGen gen0) =
      Comp.liftS (runLCHR env snd true sup nm goal region) (GenSf.ofGen gen0) :=
  runSM_lift hsnd sup nm goal region _ noSf_gen0

end

/-! ## `runSM` is monotone in the needs -/

theorem callLS_none_le {env env' : CallEnv} (h : CallLeM env env')
    {rp rp' rq rq' : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (p q : Nomm)
    (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat) :
    SLe (callLS env rp rq p q Option.none sup goal region) (callLS env' rp' rq' p q Option.none sup goal region) := by
  unfold callLS
  dsimp only
  simp only [h.cod]
  repeat' sle_step

theorem callDMS_le {env env' : CallEnv} (h : CallLeM env env')
    {rp rp' rq rq' : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL LS) (region : List Nat) :
    SLe (callDMS env rp rq p q b key goal region) (callDMS env' rp' rq' p q b key goal region) := by
  unfold callDMS
  dsimp only
  simp only [h.pure, h.cod, h.ring]
  cases key with
  | none =>
    dsimp only [memoNeed]
    cases hn : env.need b with
    | none =>
      dsimp only
      repeat' sle_step
    | some nd =>
      rw [h.need b nd hn]
      dsimp only
      repeat' sle_step
  | some k =>
    cases k with
    | atom a =>
      dsimp only [memoNeed]
      cases hn : env.need b with
      | none =>
        dsimp only
        repeat' sle_step
      | some nd =>
        rw [h.need b nd hn]
        dsimp only
        repeat' sle_step
    | cell x y =>
      dsimp only [memoNeed]
      repeat' sle_step

/-- **`runSM` is monotone in the needs**: where it returns under an environment, it returns the same under every
environment above it (`CallLeM`), from every state. -/
theorem runSM_le {env env' : CallEnv} (h : CallLeM env env') (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat),
      SLe (runSM env snd sup nm goal region) (runSM env' snd sup nm goal region) := by
  have h6 := @sixNextLCS_le LS _ TM _ _
  have e1 := meanKonst_callLeM h
  have e2 := @runLC_n1 LS _ TM _ _ env env'
  intro nm
  induction nm with
  | mean p b q x k ihp ihq =>
    intro sup goal region
    conv => lhs; rw [runSM.eq_def]
    conv => rhs; rw [runSM.eq_def]
    dsimp only
    simp only [e1]
    cases hk : meanKonst env b <;> dsimp only <;> repeat' sle_step
  | n2 p q info ihp ihq =>
    intro sup goal region
    conv => lhs; rw [runSM.eq_def]
    conv => rhs; rw [runSM.eq_def]
    cases info with
    | none =>
      dsimp only
      exact callLS_none_le h (ihp sup) (ihq sup) p q sup goal region
    | some bk =>
      obtain ⟨b, key⟩ := bk
      dsimp only
      exact callDMS_le h (ihp sup) (ihq sup) p q b key goal region
  | n6 p q r ihp ihq ihr =>
    intro sup goal region
    conv => lhs; rw [runSM.eq_def]
    conv => rhs; rw [runSM.eq_def]
    cases goal with
    | next laz th =>
      dsimp only
      exact h6 (ihp sup) (ihq sup) (ihr sup) q r laz th region
    | pick z o =>
      dsimp only
      repeat' sle_step
    | done =>
      dsimp only
      repeat' sle_step
  | _ =>
    intro sup goal region
    conv => lhs; rw [runSM.eq_def]
    conv => rhs; rw [runSM.eq_def]
    dsimp only
    try simp only [h.cod, e2]
    repeat' sle_step

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.runSM_step
#print axioms Formalization.SkaModel.Total.runSM_meanD
#print axioms Formalization.SkaModel.Total.runSM_meanK
#print axioms Formalization.SkaModel.Total.runSM_lift
#print axioms Formalization.SkaModel.Total.runSM_gen0
#print axioms Formalization.SkaModel.Total.runSM_le
