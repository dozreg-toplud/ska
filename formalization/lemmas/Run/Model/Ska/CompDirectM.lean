import core.Nock
import lemmas.Run.Model.Compiler.CompSetTreapKeys
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompDirectM.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The loop of `+mono-try-call`**: the need `ned` of the callee with its
registers, the register `r` that holds the noun to take apart, the block `o`
to go to once it is taken apart; `fail` is the pessimistic call block. -/
def monoTryLoop (fail : Nat) : Need → Nat → Nat → CM Map Nat
  | Need.none, _, o => pure o
  -- `%lax-in-a-shape`: the need of a callee holds no `%lax`
  | Need.lax _ _ _ _, _, _ => crashM
  | Need.this rn, r, o =>
      if r = rn then crashM else emit ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩
  | Need.pair h t, r, o => do
      let rt ← re
      let rh ← re
      let ot ← monoTryLoop fail t rt o
      let oh ← monoTryLoop fail h rh ot
      let os ← emit ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop (jmp0 oh)⟩
      emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩
  | Need.both rn h t, r, o => do
      let rt ← re
      let rh ← re
      let ot ← monoTryLoop fail t rt o
      let oh ← monoTryLoop fail h rh ot
      if r = rn then crashM else do
      let os ← emit ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
      emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩

/-- **`+mono-try-call`** of `[ned opt [sub pes]]`. -/
def monoTryCall (ned : Need) (opt sub pes : Nat) : CM Map Nat :=
  monoTryLoop pes ned sub opt

/-- **The call blocks with `mono` `&`** (lines 4002 to 4038, no ring): the register
`sub-pes` and the block that `+mono-try-call` returns; the tail blocks under `%done` with no memo
key only, else `callOp` of `key` into the merge block. -/
def monoBlocks (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) : CM Map (Nat × Nat) :=
  let subV := flattenNeed subNed
  match key, goal with
  | Option.none, CGoalL.done => do
      let subPes ← re
      let opt ← emit ⟨[], [], Termin.jmp b subV⟩
      let pes ← emit ⟨[], [], Termin.jsp b subPes⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)
  | _, g => do
      let nex ← simpleNextL g
      let (out, pro) ← kerf nex
      let merged ← re
      let subPes ← re
      let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
      let proOpt ← re
      let proPes ← re
      let opt ← emit ⟨[], [callOp b key Option.none subV proOpt], Termin.hop ⟨[some proOpt], merge⟩⟩
      let pes ← emit ⟨[], [callOp b key (some subPes) subV proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)

/-- **The direct call with `mono` `&` past `b-ned`**: `monoBlocks` and the rest as in
`callPathL` with the need `this sub-pes`. -/
def callPathDM (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm) (b : Bell)
    (key : Option Noun) (bNed : NeedOrd) (goal : CGoalL S) (region : List Nat) : CM Map (NextL S) := do
  let subNed ← needOrdAllocRegs bNed
  let (subPes, callBlock) ← monoBlocks b key subNed goal
  let nexArg : NextL S := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
  let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
    else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
  let nexFol ← pastL env.cod nexFol p region
  let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
  copyL nexSub nexFol.laz

/-- **The direct call with `mono` `&`**, with the runs of the subject `p`
and the formula `q` as parameters: the drop of `callL`, else `callPathDM` for
no memo key and no ring, or for a memo key (`b-ned` by `memoNeed`, any ring).
`none` on the cases not modelled (a ring with no key, no need). -/
def callDM (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL S) (region : List Nat) : CM Map (NextL S) :=
  let drop : Option Jmp := match goal with
    | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
    | _ => Option.none
  match drop with
  | some th => do
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S))
      let nexFol ← pastL env.cod nexFol p region
      let nexSub ← rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
      copyL nexSub nexFol.laz
  | Option.none =>
      match key, env.ring b, env.need b with
      | Option.none, Option.none, some bNed => callPathDM env rp rq p q b Option.none bNed goal region
      | some k, _, need =>
        match memoNeed (some k) need with
        | some bNed => callPathDM env rp rq p q b (some k) bNed goal region
        | Option.none => fun _ => Option.none
      | _, _, _ => fun _ => Option.none

/-- **The case `%2` of `run` with `mono`**: a direct call with `mono` `&`
is `callDM`; everything else (`mono` `|`, an indirect call) is `callL`. -/
def callLM (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  match mono, info with
  | true, some (b, key) => callDM env rp rq p q b key goal region
  | _, _ => callL env rp rq p q info sup goal region

end Comp
end SkaModel
end Formalization
