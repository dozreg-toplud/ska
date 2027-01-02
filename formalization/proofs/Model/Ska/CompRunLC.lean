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
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRets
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
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+past-if`: unless meeting the sure need cannot crash (`+sound`, and no look but at the
noun itself), it is met in a block of its own past the hint's epilogue: it becomes the entry of a new block, in
front of the entries.  A crash where it asks for nothing (`+ent-ne`). -/
def pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    CM Map (NextL S) :=
  if HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true then
    pure nex else do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  setTag o region
  let e ← liftO (entNe ⟨o, [], nex.laz.sure⟩)
  pure ⟨⟨Sure.bunt, e :: nex.laz.ents⟩, jmp0 o⟩

/-- `+mean-konst` (it takes the bell alone and reads `+eval-finalized` of it; the field `k` of the nomm is not read). -/
def meanKonst (env : CallEnv) (b : Bell) : Option Noun := env.konst b

/-- **The case `%6` for a goal `%next` with no lazy entry** (Hoon lines 4899 to 4940, "No lazy needs
captured"): the sure need is forked (`+fork-sure`), the branches run toward the two blocks in a region of
their own, `r` first, `+sect` threads the proxies and makes the need of the fork, and the test runs toward
`%pick`.  The entries of `laz` are not read: the Hoon comes here when each asks for nothing. -/
def sixNextSimpleC [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CM Map (NextL S))
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CM Map (NextL S) := do
  let o0 ← oo
  let o1 ← oo
  let (s0, s1) ← forkSure laz.sure th.there o0 o1
  let rid ← idM
  let rb := rid :: region
  let condBefore ← getCond
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← getCond
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  let (lazy, yes, nuh) ← sect nex0 nex1 o0 o1 rb condBefore condBetween
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  copyL nexCond lazy

/-- **The case `%6` for a goal `%next`** (Hoon lines 4892 to 4898), no soft label in the need.  Where an entry
asks for something, the blocks of the need read the product from one need (`+lerf`), and where `+lerf` gives
`~` the product goes into one register (`+kerf`).  The Hoon then calls the case again (`$(goal u.ler)`,
`$(goal [%next (lazy-from-need this+pro) ~ out])`) with a goal that has no entry, which takes the path of
`sixNextSimpleC`: the model calls that path. -/
def sixNextLC [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (q r : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) (lay : Nomm → Lay → Option Lay := layOf) : CM Map (NextL S) :=
  if !(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy S)) then do
    let ler ← lerf ⟨laz, th⟩ q r lay
    match ler with
    | some n => sixNextSimpleC rp rq rr n.laz n.th region
    | Option.none => do
        let (out, pro) ← kerf ⟨laz, th⟩
        sixNextSimpleC rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
  else sixNextSimpleC rp rq rr laz th region

/-- `mine` of `+run` (`(rets-mine mono)`) at the hint of `runLCX`: the shape of the function at `mono` `|`, and
`~` at `mono` `&` and in the run with no hint case. -/
def hintMine (env : CallEnv) (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) : Rets :=
  match hint with
  | some (_, false) => env.mine
  | _ => Rets.one

/-- `+lay-of` at the `mono` of the hint of `runLCX`: `layOfR` of the shapes of the callees at `mono` `|`, and
`layOf` at `mono` `&` and in the run with no hint case. -/
def hintLay (env : CallEnv) (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) : Nomm → Lay → Option Lay :=
  match hint with
  | some (_, false) => layOfR env.rets
  | _ => layOf

/-- **The one run**: `runLC` with the case `%2` as `call` applied to the runs of `p` and `q`, and
the hint cases of `+run` at `hint = some (snd, mono)` (`none` at `hint = none`).  Its abbrevs:
`runLCG` (no hint case, with `runLC`) and `runLCHG` (with `runLCHR`). -/
def runLCX [HoonMapKeys Map] (env : CallEnv)
    (call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL S → List Nat → CM Map (NextL S)) :
    Option ((Nomm → NeedOrd → Bool) × Bool) → Nomm → CGoalL S → List Nat → CM Map (NextL S)
  | hint, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let nex ← doneNext (hintMine env hint)
            pure nex.goal
        | g => pure g : CM Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← runLCX env call hint q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runLCX env call hint p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← runLCX env call hint q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runLCX env call hint p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | hint, Nomm.n0 ax, goal, _ =>
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextM (hintMine env hint) goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | hint, Nomm.n1 k, goal, _ =>
      match goal with
      | CGoalL.done =>
          match hintMine env hint with
          | Rets.one => do
              let r ← re
              let o ← emit ⟨[], [Pole.imm k r], Termin.don r⟩
              pure ⟨ofSure Sure.bunt, jmp0 o⟩
          | Rets.pair a b => do
              let nex ← doneNext (S := S) (Rets.pair a b)
              let o ← medeL nex.th k nex.laz
              pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | CGoalL.pick z o =>
          if k = A 0 then pure ⟨ofSure Sure.bunt, z⟩
          else if k = A 1 then pure ⟨ofSure Sure.bunt, o⟩
          else bombL Option.none
      | CGoalL.next laz th => do
          let o ← medeL th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
  | hint, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runLCX env call hint p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                runLCX env call hint p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          runLCX env call hint p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done =>
          match hintMine env hint with
          | Rets.one => do
              let (o0, o1) ← doneBlocks
              let r ← re
              let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
              runLCX env call hint p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
          | Rets.pair _ _ => fun _ => Option.none
  | hint, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done =>
          match hintMine env hint with
          | Rets.one => do
              let pro ← re
              let arg ← re
              let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
              runLCX env call hint p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
          | Rets.pair _ _ => fun _ => Option.none
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          runLCX env call hint p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          runLCX env call hint p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | hint, Nomm.n5 p q, goal, region => do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | CGoalL.done =>
            match hintMine env hint with
            | Rets.one => do
                let (o0, o1) ← doneBlocks
                emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
            | Rets.pair _ _ => fun _ => Option.none
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
      let nexq ← runLCX env call hint q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← runLCX env call hint p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz
  | hint, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLC (runLCX env call hint p) (runLCX env call hint q) (runLCX env call hint r) q r laz th region
          (hintLay env hint)
      | _ => do
          let nex1 ← runLCX env call hint r goal region
          let nex0 ← runLCX env call hint q goal region
          let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
          let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
          setTag yes region
          setTag nuh region
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy : Lazy S := ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩
          let nexCond ← runLCX env call hint p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          copyL nexCond lazy
  | hint, Nomm.n7 p q, goal, region => do
      let nex ← runLCX env call hint q goal region
      runLCX env call hint p nex.goal region
  | hint, Nomm.n10 a v q, goal, region => do
      let next ← simpleNextM (hintMine env hint) goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
      let nexDon ← runLCX env call hint v (CGoalL.next don nexR.th) region
      let nexDon ← pastL env.cod nexDon q region
      let nexRec ← runLCX env call hint q (CGoalL.next nexR.laz nexDon.th) region
      copyL nexRec nexDon.laz
  | hint, Nomm.n2 p q info, goal, region =>
      call (runLCX env call hint p) (runLCX env call hint q) p q info goal region
  | some (snd, mono), Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then runLCX env call (some (snd, mono)) q goal region else do
      let nex ← simpleNextM (hintMine env (some (snd, mono))) goal
      let nex ← pastIfL snd nex q region
      let epil ← emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩
      let nexFol ← runLCX env call (some (snd, mono)) q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← lazyBound nexFol region
      let prol ← emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩
      pure ⟨nexFol.laz, jmp0 prol⟩
  | some (snd, mono), Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← runLCX env call (some (snd, mono)) q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← pastL env.cod nexFol h region
        let nexToke ← runLCX env call (some (snd, mono)) h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyL nexToke nexFol.laz
      else do
      let nex ← simpleNextM (hintMine env (some (snd, mono))) goal
      let nex ← pastIfL snd nex q region
      let toke ← re
      let epil ← emit ⟨[], [match traceTag? tag with | some _ => Pole.hte | Option.none => Pole.hde tag toke body], Termin.hop nex.th⟩
      let nexFol1 ← runLCX env call (some (snd, mono)) q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← lazyBound nexFol1 region
      let prol ← emit ⟨[], [match traceTag? tag with | some t => Pole.htp t toke body | Option.none => Pole.hdp tag toke body], Termin.hop nexFol2.th⟩
      let nexToke ← runLCX env call (some (snd, mono)) h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyL nexToke nexFol2.laz
  | some (snd, mono), Nomm.mean p b q body k, goal, region =>
      match meanKonst env b with
      | Option.none =>
          if mono then do
            let nex ← simpleNextM (hintMine env (some (snd, mono))) goal
            let nex ← pastIfL snd nex q region
            let toke ← re
            let epil ← emit ⟨[], [Pole.hte], Termin.hop nex.th⟩
            let nexFol1 ← runLCX env call (some (snd, mono)) q (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← lazyBound nexFol1 region
            let prol ← emit ⟨[], [Pole.htp TraceTag.mean toke body], Termin.hop nexFol2.th⟩
            let nexToke ← runLCX env call (some (snd, mono)) p (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
            copyL nexToke nexFol2.laz
          else fun _ => Option.none
      | some n => do
          let subNed ← needOrdAllocRegs NeedOrd.none
          let nex ← simpleNextM (hintMine env (some (snd, mono))) goal
          let nex ← pastIfL snd nex q region
          let epil ← emit ⟨[], [Pole.hte], Termin.hop nex.th⟩
          let nexFol1 ← runLCX env call (some (snd, mono)) q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← lazyBound nexFol1 region
          let prol ← emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩
          if !(snd p NeedOrd.none) then fun _ => Option.none else do
          let nexTrap ← runLCX env call (some (snd, mono)) p (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyL nexTrap nexFol2.laz
  | some (snd, mono), Nomm.n12 p q, goal, region => do
      let nex ← simpleNextM (hintMine env (some (snd, mono))) goal
      let (out, pro) ← kerf nex
      let rPath ← re
      let rRef ← re
      let oSpy ← emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩
      let nexPath ← runLCX env call (some (snd, mono)) q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← pastL env.cod nexPath p region
      let nexRef ← runLCX env call (some (snd, mono)) p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyL nexRef nexPath.laz
  | _, _, _, _ => fun _ => Option.none

/-- **`runLCG env call`**: the run over the call law `call` with no hint case (`runLCX` at
`none`).  Its abbrev: `runLC`. -/
abbrev runLCG [HoonMapKeys Map] (env : CallEnv)
    (call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL S → List Nat → CM Map (NextL S)) :
    Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCX env call Option.none

/-- **`runLC env`**: the run over a call law at `callL env` (`CompCall.lean`). -/
abbrev runLC [HoonMapKeys Map] (env : CallEnv) : Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCG env (callL env)

end Comp
end SkaModel
end Formalization
