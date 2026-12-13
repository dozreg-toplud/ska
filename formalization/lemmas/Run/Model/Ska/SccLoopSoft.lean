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

/-- `+soft-bond` (line 5212): three hops before the call, the entry moved to the middle one
(`+got:by` crashes on a missing entry). -/
def softBond (nex : NextL S) (region : List Nat) : CMS Map (NextL S) := do
  let call := nex.th.there
  let l ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let o ← liftS (emit ⟨[], [], Termin.hop (jmp0 l)⟩)
  let h ← liftS (emit ⟨[], [], Termin.hop (jmp0 o)⟩)
  liftS (setTag o region)
  fun s => (HoonMap.get s.soft call).map fun c =>
    (⟨mk Sure.bunt [] [(o, ofSure nex.laz.sure)], jmp0 h⟩,
     ⟨s.g, HoonMap.put (HoonMap.del s.soft call) o { c with head := h, last := l }⟩)

/-- **`+kern`** (line 5070), with `+soft-ask` in a soft block. -/
def kernS (o : Nat) (laz : Lazy S) : CMS Map Nat := do
  let r ← liftS re
  let s ← get
  if s.g.drop then pure r else do
    walkLazyS (fun oLaz sur => do
      let ned ← liftS (sureRequireLook sur)
      if ned = Need.none then pure () else do
      let src ← (if oLaz = o then pure r else liftS (proxy r oLaz) : CMS Map Nat)
      withSoft fun sf => if sf oLaz then softAsk oLaz src ned else do
      let ops ← liftS (kernNeed src ned)
      liftS (addOps oLaz ops)) o laz
    pure r

/-- `+lazy-shut` (line 5037), `+soft-less` reading the state. -/
def lazyShutS (o : Nat) (laz : Lazy S) : CMS Map (Lazy S) :=
  withSoft fun sf => if !(lazyBig (softLess sf laz)) then pure laz else do
    let r ← kernS o laz
    pure (ofSure ⟨Need.this r, HoonSet.empty⟩)

/-- `+kerf` (line 5044). -/
def kerfS (nex : NextL S) : CMS Map (Nat × Nat) := do
  let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let r ← kernS o nex.laz
  pure (o, r)

/-- The walk of **`+soft-rest`** down the need `ned` of the soft call's entry at `o`, along the axis of the edit:
the need of the way is `[%none ~]` at the edited part, and each sibling of the way that the callee needs is put
in one fresh register, read through `+proxy` in the block of the bond, with the request `[src sib]` (`+soft-ask`).
A register of the callee's on the way (`%this`, `%both`) is a crash (`!!`), and so is the axis `0` (`+cap`). -/
def softRestGo (o : Nat) (axe : Nat) (ned : Need) : CMS Map Need :=
  if h1 : axe = 1 then pure Need.none else
  if h0 : axe = 0 then fun _ => Option.none else
  match (match ned with
    | Need.none => some (Need.none, Need.none)
    | Need.pair h t => some (h, t)
    | _ => Option.none : Option (Need × Need)) with
  | Option.none => fun _ => Option.none
  | some (h, t) =>
    let hd : Bool := cap axe = 2
    softRestGo o (mas axe) (if hd then h else t) >>= fun way =>
    let sib := if hd then t else h
    (if sib = Need.none then pure sib else
      liftS re >>= fun r => liftS (proxy r o) >>= fun src => softAsk o src sib >>= fun _ => pure (Need.this r) :
        CMS Map Need) >>= fun kid =>
    pure (if hd then consNeed way kid else consNeed kid way)
termination_by axe
decreasing_by exact mas_lt axe (by omega)

/-- **`+soft-rest`**: the need `rec` of the noun that an edit at `axe` is made in (`+into`), when a soft call takes
parts of the edited noun (`+soft-in`): the goal held only the bond of the call (asserted), and the need handed on
is an ordinary sure need of this function's: `[%none ~]` on the way, one register per sibling that the callee
needs (`softRestGo`). -/
def softRest (rec : Lazy S) (axe : Nat) : CMS Map (Lazy S) :=
  withSoft fun sf => if !(softIn sf rec) then pure rec else
  match rec with
  | mk ⟨Need.none, lok⟩ [] [(o, mk es [] [])] =>
    if !(sf o) then fun _ => Option.none else do
      let ned ← softRestGo o axe es.ned
      pure (ofSure ⟨ned, lok⟩)
  | _ => fun _ => Option.none

/-- `!&((sound q ned) (sound r ned))` of `+soft-fork`, on the ordered need. -/
def unsoundQR (snd : Nomm → NeedOrd → Bool) (q r : Nomm) (n : Need) : Bool :=
  !(snd q (needToOrd n) && snd r (needToOrd n))

def sixNextForkCS [HoonMapKeys Map] (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (p : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CMS Map (NextL S) := do
  let rCond ← liftS re
  let (g0, g1) ← liftS (forkL ⟨laz, th⟩ rCond)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← liftS getCond
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let o ← liftS (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← lazyShutS o lazy
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  liftS (copyL nexCond lazy)

def sixNextSimpleCS [HoonMapKeys Map] (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (p : Nomm)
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
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

def sixNextLCS [HoonMapKeys Map] (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (p q r : Nomm) :
    Nat → Lazy S → Jmp → List Nat → CMS Map (NextL S)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    -- the rule of `$soft-call` at the top of `$` of `+run`: a fork whose product a soft call takes parts of
    -- makes it in one register (`+kerf`, where `+kern` makes the request), and the case runs again on it
    withSoft fun sf => if softIn sf laz then do
      let (out, pro) ← kerfS ⟨laz, th⟩
      sixNextLCS cod snd rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
    else
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixNextLCS cod snd rp rq rr p q r fuel rest th region
      liftS (copyAll nex bys)
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        withSoft fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (unsoundQR snd q r) laz then do
          let (out, pro) ← kerfS ⟨laz, th⟩
          sixNextLCS cod snd rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else sixNextForkCS cod rp rq rr p laz th region
      else sixNextSimpleCS cod rp rq rr p laz th region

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
      liftS (copyL nexSub nexFol.laz)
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
          liftS (copyL nexSub nexFol.laz)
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
            liftS (copyL nexSub nexFol.laz)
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
              liftS (copyL nexSub nexFol.laz)
            | Option.none => fun _ => Option.none
          | Option.none, Option.none => fun _ => Option.none

end Comp
end SkaModel

end Formalization
