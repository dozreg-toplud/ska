import lemmas.Ska.CompRunLCM

/-!
# A model of the run (generated)

Written by `tools/gen/lokr.py`; do not edit by hand.  `LCMod S Map`: a call
environment, a run, and the equations of the cases of the run that the
generic lemmas over it unfold (`cons`, `%0`, `%1`, `%2` without a bell, `%3`,
`%4`, `%5`, `%7`, `%10`), each the text of the case of `runLC`
(CompRunLC.lean) with `run` for `runLC env`.  `lcModC env` (`runLC env`) and
`lcModM env mono` (`runLCM env mono`, whose `%2` without a bell is `callL`:
`callLM_none`) meet them.  The generic lemmas over it: track C's constructors
of `LOKS` (CompLSR.lean) and track D's frame and liveness arms
(RawInvCLFrameRun.lean, RawInvCLFrameCons.lean, RawInvCLRunL.lean,
RawInvCLConsArm.lean, RawInvCLTen.lean).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A model of the run**: a call environment, a run, and the equations of
the cases of the run that the generic lemmas unfold (the text of the cases of
`runLC`, with `run` for `runLC env`). -/
structure LCMod (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] where
  env : CallEnv
  run : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)
  cons : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.cons p q) goal region = (do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CM Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← run sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← run sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← run sup q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← run sup p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none)
  n0 : ∀ (sup : Option Nomm) (ax : Nat) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n0 ax) goal region = (
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextL goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none)
  n1 : ∀ (sup : Option Nomm) (k : Noun) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n1 k) goal region = (
      match goal with
      | CGoalL.done => do
          let r ← re
          let o ← emit ⟨[], [Pole.imm k r], Termin.don r⟩
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | CGoalL.pick z o =>
          if k = A 0 then pure ⟨ofSure Sure.bunt, z⟩
          else if k = A 1 then pure ⟨ofSure Sure.bunt, o⟩
          else bombL Option.none
      | CGoalL.next laz th => do
          let o ← medeL th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩)
  n2 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n2 p q Option.none) goal region =
      callL env (run sup p) (run sup q) p q Option.none sup goal region
  n3 : ∀ (sup : Option Nomm) (p : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n3 p) goal region = (
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then run sup p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                run sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          run sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          run sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region)
  n4 : ∀ (sup : Option Nomm) (p : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n4 p) goal region = (
      match goal with
      | CGoalL.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region)
  n5 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n5 p q) goal region = (do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | CGoalL.done => do
            let (o0, o1) ← doneBlocks
            emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
      let nexq ← run sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← run sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz)
  n7 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n7 p q) goal region = (do
      let nex ← run (some p) q goal region
      run sup p nex.goal region)
  n10 : ∀ (sup : Option Nomm) (a : Nat) (v q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n10 a v q) goal region = (do
      let next ← simpleNextL goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
      let nexDon ← run sup v (CGoalL.next don nexR.th) region
      let nexDon ← pastL env.cod nexDon q region
      let nexRec ← run sup q (CGoalL.next nexR.laz nexDon.th) region
      copyL nexRec nexDon.laz)

/-- **`runLC env` is a model of the run.** -/
def lcModC (env : CallEnv) : LCMod S Map where
  env := env
  run := runLC env
  cons _ _ _ _ _ := rfl
  n0 _ _ _ _ := rfl
  n1 _ _ _ _ := rfl
  n2 sup p q goal region := rfl
  n3 _ _ _ _ := rfl
  n4 _ _ _ _ := rfl
  n5 _ _ _ _ _ := rfl
  n7 _ _ _ _ _ := rfl
  n10 _ _ _ _ _ _ := rfl

/-- **`runLCM env mono` is a model of the run** (`%2` without a bell: `callLM_none`). -/
def lcModM (env : CallEnv) (mono : Bool) : LCMod S Map where
  env := env
  run := runLCM env mono
  cons _ _ _ _ _ := rfl
  n0 _ _ _ _ := rfl
  n1 _ _ _ _ := rfl
  n2 sup p q goal region := callLM_none env mono _ _ p q sup goal region
  n3 _ _ _ _ := rfl
  n4 _ _ _ _ := rfl
  n5 _ _ _ _ _ := rfl
  n7 _ _ _ _ _ := rfl
  n10 _ _ _ _ _ _ := rfl

end Comp
end SkaModel
end Formalization
