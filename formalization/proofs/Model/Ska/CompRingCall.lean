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
import proofs.Model.Ska.CompRets
import proofs.Model.Ska.CompDirectM
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`call-op`** of `[pes pro]`: with a memo key `k`, `%cam b sub-v pro k` on an atom key,
`%csm b -.sub-v pro k` on a cell key (whose `b-ned` is `this`: `sub-v` is one register; the Hoon
crashes on `-.~`, which no call reaches), `%csm b pes pro k` with `pes`; with none, `%cal` /
`%csl` without a ring, `%caf` / `%csf` with one. -/
def callOpR (b : Bell) (rin : Option Ring) (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) : Pole :=
  match key, pes with
  | some (Noun.atom a), Option.none => Pole.cam b subV pro (Noun.atom a)
  | some (Noun.cell h t), Option.none => Pole.csm b (subV.headD 0) pro (Noun.cell h t)
  | some k, some s => Pole.csm b s pro k
  | Option.none, _ =>
    match rin, pes with
    | Option.none, Option.none => Pole.cal b subV pro
    | Option.none, some s => Pole.csl b s pro
    | some u, Option.none => Pole.caf b subV pro u
    | some u, some s => Pole.csf b s pro u

/-- **`jump-op`** of `pes`: `%jmp` / `%jsp` without a ring, `%jmf` / `%jsf` with one. -/
def jumpOpR (b : Bell) (rin : Option Ring) (pes : Option Nat) (subV : List Nat) : Termin :=
  match rin, pes with
  | Option.none, Option.none => Termin.jmp b subV
  | Option.none, some s => Termin.jsp b s
  | some u, Option.none => Termin.jmf b subV u
  | some u, some s => Termin.jsf b s u

/-- **The case `%2` of `run` for `mono` `|`, rings and memo keys included**: `callL` whose direct
call (`b-ned` by `memoNeed`, `sof` false or a key) emits `jumpOpR b (env.ring b) ~ sub-v` under
`%done` with no key where the callee returns in the shape of this function (`=(ret mine)`), and otherwise
the block `recvBlock` that receives the product in the parts of the callee's shape (`+spread`, `rtls`). -/
def callLR (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK)) (goal : CGoalL S) (region : List Nat)
    (mine : Rets) : CM Map (NextL S) :=
  match info with
  | Option.none => do
      let nex ← simpleNextM mine goal
      let (out, pro) ← kerf nex
      let rSub ← re
      let rFol ← re
      let o ← emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩
      let nexFol ← rq (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← pastL env.cod nexFol p region
      let nexSub ← rp (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      copyL nexSub nexFol.laz
  | some (b, key, a) =>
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
            if key.isNone && env.sof a p q b bNed then fun _ => Option.none else do
            let subNed ← needOrdAllocRegs bNed
            let subV := flattenNeed subNed
            let ret ← liftO (calleeRets env b key)
            let callBlock ← (match key, goal, decide (ret = mine) with
              | Option.none, CGoalL.done, true => emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩
              | _, g, _ => do
                  let (o, _, _) ← recvBlock mine ret (callOpR b (env.ring b) key Option.none subV) g
                  pure o : CM Map Nat)
            let nexArg : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
            let nexFol ← pastL env.cod nexFol p region
            let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
            copyL nexSub nexFol.laz
          | Option.none => fun _ => Option.none

/-- **The call blocks with `mono` `&`, rings and memo keys included**: the calls are
`jumpOpR` / `callOpR` of `rin` and `key`, the tail blocks under `%done` with no key only, and only where the
callee returns one noun (`=(ret mine)`: a function of its whole subject returns one noun).  A product that the
callee returns in the parts of `ret` is received in fresh registers (`+rets-regs`, `rtls`) and consed
(`+whole-of`): a function of its whole subject takes the product whole. -/
def monoBlocksR (b : Bell) (rin : Option Ring) (key : Option Noun) (subNed : Need) (goal : CGoalL S)
    (ret : Rets := Rets.one) : CM Map (Nat × Nat) :=
  let subV := flattenNeed subNed
  match key, goal, ret with
  | Option.none, CGoalL.done, Rets.one => do
      let subPes ← re
      let opt ← emit ⟨[], [], jumpOpR b rin Option.none subV⟩
      let pes ← emit ⟨[], [], jumpOpR b rin (some subPes) subV⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)
  | _, g, ret => do
      let nex ← simpleNextL g
      let (out, pro) ← kerf nex
      let merged ← re
      let subPes ← re
      let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
      let proPes ← re
      let regs ← retsRegs ret
      let (r0, rest) ← lest regs
      let (kon, proOpt) ← wholeOf ret regs
      let opt ← emit ⟨[], callOpR b rin key Option.none subV r0 :: (rtls rest ++ kon),
        Termin.hop ⟨[some proOpt], merge⟩⟩
      let pes ← emit ⟨[], [callOpR b rin key (some subPes) subV proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)

/-- **The direct call with `mono` `&`, rings and memo keys included**: its blocks are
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
        let ret ← liftO (calleeRets env b key)
        let (subPes, callBlock) ← monoBlocksR b (env.ring b) key subNed goal ret
        let nexArg : NextL S := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz
      | Option.none => fun _ => Option.none

/-- **The case `%2` of `run` with `mono`, rings and memo keys included.** -/
def callLMR (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK)) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  match mono, info with
  | true, some (b, key, _) => callDMR env rp rq p q b key goal region
  | _, _ => callLR env rp rq p q info goal region (retsMine mono env)

end Comp
end SkaModel
end Formalization
