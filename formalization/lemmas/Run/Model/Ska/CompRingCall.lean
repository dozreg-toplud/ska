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
import lemmas.Run.Model.Ska.CompDirectM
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

/-! Definitions moved from `lemmas/Ska/CompRingCall.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The atoms of a list noun (a cell head that is not an atom reads `0`). -/
def ringAtoms : Noun → List Nat
  | Noun.cell (Noun.atom a) t => a :: ringAtoms t
  | Noun.cell (Noun.cell _ _) t => 0 :: ringAtoms t
  | Noun.atom _ => []

/-- **The `Ring` of the noun `u.rin`**: `[path axe]`. -/
def ringOfNoun : Noun → Ring
  | Noun.cell p (Noun.atom a) => ⟨ringAtoms p, a⟩
  | Noun.cell p (Noun.cell _ _) => ⟨ringAtoms p, 0⟩
  | Noun.atom _ => ⟨[], 0⟩

/-- **`call-op`** of `[pes pro]`: with a memo key `k`, `%cam b sub-v pro k` on an atom key,
`%csm b -.sub-v pro k` on a cell key (whose `b-ned` is `this`: `sub-v` is one register; the Hoon
crashes on `-.~`, which no call reaches), `%csm b pes pro k` with `pes`; with none, `%cal` /
`%csl` without a ring, `%caf` / `%csf` with one. -/
def callOpR (b : Bell) (rin key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) : Pole :=
  match key, pes with
  | some (Noun.atom a), Option.none => Pole.cam b subV pro (Noun.atom a)
  | some (Noun.cell h t), Option.none => Pole.csm b (subV.headD 0) pro (Noun.cell h t)
  | some k, some s => Pole.csm b s pro k
  | Option.none, _ =>
    match rin, pes with
    | Option.none, Option.none => Pole.cal b subV pro
    | Option.none, some s => Pole.csl b s pro
    | some u, Option.none => Pole.caf b subV pro (ringOfNoun u)
    | some u, some s => Pole.csf b s pro (ringOfNoun u)

/-- **`jump-op`** of `pes`: `%jmp` / `%jsp` without a ring, `%jmf` / `%jsf` with one. -/
def jumpOpR (b : Bell) (rin : Option Noun) (pes : Option Nat) (subV : List Nat) : Termin :=
  match rin, pes with
  | Option.none, Option.none => Termin.jmp b subV
  | Option.none, some s => Termin.jsp b s
  | some u, Option.none => Termin.jmf b subV (ringOfNoun u)
  | some u, some s => Termin.jsf b s (ringOfNoun u)

/-- **The case `%2` of `run` for `mono` `|`, rings and memo keys included**: `callL` whose direct
call (`b-ned` by `memoNeed`, `sof` false or a key) emits `jumpOpR b (env.ring b) ~ sub-v` under
`%done` with no key and `callOpR b (env.ring b) key ~ sub-v pro` otherwise. -/
def callLR (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  match info with
  | Option.none => do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      let rSub ← re
      let rFol ← re
      let o ← emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩
      let nexFol ← rq (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← pastL env.cod nexFol p region
      let nexSub ← rp (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      copyL nexSub nexFol.laz
  | some (b, key) =>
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
          match memoNeed key (env.need b) with
          | some bNed =>
            if key.isNone && env.sof (made p sup) p q b bNed then fun _ => Option.none else do
            let subNed ← needOrdAllocRegs bNed
            let subV := flattenNeed subNed
            let callBlock ← (match key, goal with
              | Option.none, CGoalL.done => emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩
              | _, g => do
                  let nex ← simpleNextL g
                  let (out, pro) ← kerf nex
                  emit ⟨[], [callOpR b (env.ring b) key Option.none subV pro], Termin.hop (jmp0 out)⟩ : CM Map Nat)
            let nexArg : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
            let nexFol ← pastL env.cod nexFol p region
            let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
            copyL nexSub nexFol.laz
          | Option.none => fun _ => Option.none

/-- **The call blocks with `mono` `&`, rings and memo keys included**: `monoBlocks` with
`jumpOpR` / `callOpR` of `rin` and `key`, the tail blocks under `%done` with no key only. -/
def monoBlocksR (b : Bell) (rin key : Option Noun) (subNed : Need) (goal : CGoalL S) : CM Map (Nat × Nat) :=
  let subV := flattenNeed subNed
  match key, goal with
  | Option.none, CGoalL.done => do
      let subPes ← re
      let opt ← emit ⟨[], [], jumpOpR b rin Option.none subV⟩
      let pes ← emit ⟨[], [], jumpOpR b rin (some subPes) subV⟩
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
      let opt ← emit ⟨[], [callOpR b rin key Option.none subV proOpt], Termin.hop ⟨[some proOpt], merge⟩⟩
      let pes ← emit ⟨[], [callOpR b rin key (some subPes) subV proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)

/-- **The direct call with `mono` `&`, rings and memo keys included**: `callDM` with
`monoBlocksR b (env.ring b) key` and `b-ned` by `memoNeed`. -/
def callDMR (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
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
      match memoNeed key (env.need b) with
      | some bNed => do
        let subNed ← needOrdAllocRegs bNed
        let (subPes, callBlock) ← monoBlocksR b (env.ring b) key subNed goal
        let nexArg : NextL S := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz
      | Option.none => fun _ => Option.none

/-- **The case `%2` of `run` with `mono`, rings and memo keys included.** -/
def callLMR (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  match mono, info with
  | true, some (b, key) => callDMR env rp rq p q b key goal region
  | _, _ => callLR env rp rq p q info sup goal region

end Comp
end SkaModel
end Formalization
