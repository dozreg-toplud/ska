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
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.CompRunLC
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.CompUnproxyTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.ShapeCol
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.SofModel
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/SccLoopSoft.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+soft-bond` (Hoon line 5257): three hops before the call, the entry of `soft` moved to the middle one
(`+got:by` crashes on a missing entry), and the main label, which names the whole subject of the callee
(`(soft-name o 1 1)`): the need of the callee is its entry.  A crash where that need asks for nothing
(`+ent-ne`). -/
def softBond (nex : NextL S) (region : List Nat) : CMS Map (NextL S) := do
  let call := nex.th.there
  let l ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let o ← liftS (emit ⟨[], [], Termin.hop (jmp0 l)⟩)
  let h ← liftS (emit ⟨[], [], Termin.hop (jmp0 o)⟩)
  liftS (setTag o region)
  (fun s => (HoonMap.get s.soft call).map fun c =>
    ((), { s with soft := HoonMap.put (HoonMap.del s.soft call) o { c with head := h, last := l } }) :
    CMS Map Unit)
  let n ← softName ⟨o, 1, 1⟩
  let e ← liftS (liftO (entNe ⟨n, [], nex.laz.sure⟩))
  pure ⟨⟨Sure.bunt, [e]⟩, jmp0 h⟩

/-- **The case `%6` for a goal `%next` with no lazy entry** (Hoon lines 4208 to 4249), in `CMS`:
`sixNextSimpleC` with runs that read the soft maps, and `+copy` reading `sofp.gen`. -/
def sixNextSimpleCS [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S))
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CMS Map (NextL S) := do
  let o0 ← liftS oo
  let o1 ← liftS oo
  let (s0, s1) ← liftS (forkSure laz.sure th.there o0 o1)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← liftS getCond
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 o0 o1 rb condBefore condBetween)
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  copyLS nexCond lazy

/-- **The case `%6` for a goal `%next`** (Hoon lines 4201 to 4207), reading `sofp.gen`: `+lerf`, and where it
answers `~` (the entry of a soft call is not met by moves alone) `+kerf`.  As in `sixNextLC` the call of the
case on the new goal, which has no entry, is the call of `sixNextSimpleCS`. -/
def sixNextLCS [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (q r : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CMS Map (NextL S) :=
  if !(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy S)) then do
    let ler ← lerfS ⟨laz, th⟩ q r
    match ler with
    | some n => sixNextSimpleCS rp rq rr n.laz n.th region
    | Option.none => do
        let (out, pro) ← kerfS ⟨laz, th⟩
        sixNextSimpleCS rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
  else sixNextSimpleCS rp rq rr laz th region

/-- **The block of a memo-keyed call, reading `soft.gen`** (track K48): lines 4046, 4047 and 4049
of the Hoon, taken under EVERY goal by a call with a key (line 4035, "Memoized calls are never
TCO'd": `?:  &(?=(~ key) ?=(%done -.goal))` is false at a key),

    =^  nex  gen  simple-next
    =^  [out=@uwoo pro=@uvre]  gen  (kerf nex)
    ?.  mono
      =^  o  gen  (emit ~ ~[(call-op ~ pro)] %hop ~ out)

and that `+kerf` is `+kern`, which reads `soft.gen` (a lazy fork of the goal at a soft block gets
`+soft-ask`): the step is `kerfS`, as at the call with no key.  It is `callBlockL b (some k)` of
`Ska/CompCall.lean` with `kerfS` for `kerf`.  Since the keyed fix (track LG1) the call has `sof`
as any other: `+soft-new` with the key (line 4051). -/
def keyBlockS (env : CallEnv) (sof : Bool) (b : Bell) (k : Noun) (subNed : Need) (goal : CGoalL S) :
    CMS Map Nat := do
  let nex ← liftS (simpleNextL goal)
  let (out, pro) ← kerfS nex
  let o ← liftS (emit ⟨[], [callOp b (some k) Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩)
  if sof then softNew o 0 b (env.ring b) subNed (env.sure b) pro out Option.none (some k)
  pure o

/-- **The case `%2` with soft calls** (`callL` of `Ska/CompCall.lean` plus the direct call with
`sof`): `+soft-new` at the block of the call, then `+soft-bond` when the block is soft.  A
memo-keyed call has no `sof` and is never a tail call: its block is `keyBlockS` under every goal
(until track K48 it was `liftS (callBlockL b (some k) ..)`, the PLAIN `kerf`: wrong when the goal's
lazy need holds a fork at a soft block, track K47's input `z2`).  The ring `env.ring b` of the callee
is a parameter of the direct call with no key (lines 3951, 3985 to 4006): the call block holds
`jumpOpR` / `callOpR` of it (`%jmf` / `%caf` with a ring, `%jmp` / `%cal` without), and the entry
of `+soft-new` holds it as `rin` (`tools/hoon/softring.hoon`). -/
def callLS (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CMS Map (NextL S) :=
  match info with
  | Option.none => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rSub ← liftS re
      let rFol ← liftS re
      let o ← liftS (emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩)
      let nexFol ← rq (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← liftS (pastL env.cod nexFol p region)
      let nexSub ← rp (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      copyLS nexSub nexFol.laz
  | some (b, key) =>
      let drop : Option Jmp := match goal with
        | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
        | _ => Option.none
      match drop with
      | some th => do
          let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
            else rq (CGoalL.next (ofSure Sure.bunt) th) region : CMS Map (NextL S))
          let nexFol ← liftS (pastL env.cod nexFol p region)
          let nexSub ← rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
          copyLS nexSub nexFol.laz
      | Option.none =>
          match key, env.need b with
          | Option.none, some bNed => do
            let sof := env.sof (made p sup) p q b bNed
            let subNed ← liftS (needOrdAllocRegs bNed)
            let subV := flattenNeed subNed
            let callBlock ← (match goal with
              | CGoalL.done => do
                  let o ← liftS (emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩)
                  if sof then softNew o 1 b (env.ring b) subNed (env.sure b) 0 0
                  pure o
              | g => do
                  let nex ← liftS (simpleNextL g)
                  let (out, pro) ← kerfS nex
                  let o ← liftS (emit ⟨[], [callOpR b (env.ring b) Option.none Option.none subV pro],
                    Termin.hop (jmp0 out)⟩)
                  if sof then softNew o 0 b (env.ring b) subNed (env.sure b) pro out
                  pure o : CMS Map Nat)
            let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
            let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
            let nexFol ← liftS (pastL env.cod nexFol p region)
            let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
            copyLS nexSub nexFol.laz
          | some k, need =>
            match memoNeed (some k) need with
            | some bNed => do
              let subNed ← liftS (needOrdAllocRegs bNed)
              let callBlock ← keyBlockS env (env.sof (made p sup) p q b bNed) b k subNed goal
              let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
              let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
              let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
                else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
              let nexFol ← liftS (pastL env.cod nexFol p region)
              let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
              copyLS nexSub nexFol.laz
            | Option.none => fun _ => Option.none
          | Option.none, Option.none => fun _ => Option.none

end Comp
end SkaModel

end Formalization
