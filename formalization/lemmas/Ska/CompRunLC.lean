import lemmas.Ska.CompCall

/-!
# `run` with calls and hints: `runLCX`, `runLCG` and `runLC` (generated)

Written by `tools/gen/runlc.py` from the text of `runL`, `sixNextFork`,
`sixNextSimple` and `sixNextL` of `CompLazyRun.lean` and the hint cases of
`+run`; do not edit by hand.

* `pastIfL snd nex nom region`: `+past-if` (line 5153).  The sure need of
  the product goes to a block of its own past the hint's epilogue, unless its
  lock is small and `+sound` of `nom` holds of its ordered form; `snd` is
  `+sound` (`+sound-far` with the code table and depth `3`), a parameter of
  the hinted run (`SofModel.lean` has its model, `soundFar`).
* `meanKonst env b k`: `+mean-konst` (line 4627), the constant pushed for a
  deferred `%mean` instead of its arm: `k` when the arm's code entry is pure.
* `sixNextForkC`, `sixNextSimpleC`, `sixNextLC`: the arms of `%6` for a goal
  `%next` with the code table `cod` that `+hinted` reads (the originals
  pass `noCode`, which answers no callee).
* `runLCX env call hint sup`: `runL` with the case `%2` as `call` applied to
  the runs of `p` and `q` (the call law), the code table `env.cod` for
  `+past` and `+past-fork`, the parameter `sup` of `+run` (`some p` when `q`
  of `[7 p q]` is compiled, inherited everywhere else: the Hoon's
  `$(nomm q.nomm, sup `p.nomm)` and `$(nomm ..., goal ...)`, which keeps the
  sample's `sup`), and the hint law `hint`: at `some (snd, mono)` the cases
  of `+run` for hints (lines 4269 to 4360) with `+sound` `snd` and the flag
  `mono`, at `none` the answer `none` there.  The hint cases:
  * `n11s`: a tag that is not `hint-static` is `q` alone; a static one gets
    `+simple-next`, `+past-if`, the epilogue `%hse`, `q`, `+lazy-bound`, the
    prologue `%hsp`;
  * `n11d`: a tag that is not `hint-dynamic` is `q`, then (unless
    `+safe-nomm` of the clue) `+past` and the clue run with no need, `+copy`;
    a dynamic one is the static case with a register `toke`, `%hde`, `%hdp`,
    and the clue run last into `toke`;
  * `mean`: with `mono` and no constant (`+mean-konst`) the dynamic case for
    `%mean`; with a constant the same with `%hce`/`%hcp` and the trap run
    with no need; with `mono` `|` and no constant `none` (not modelled here:
    the deferred `%mean` with the soft calls of `+soft-new`/`+soft-bond`,
    which `runLCS2` has);
  * `n12`: `+simple-next`, `+kerf`, the block of `%spy`, the path then the
    reference.
* `runLCG env call`: `runLCX env call none`.  `runLC env`: `runLCG` at
  `callL env` (README Gaps 12.9).  `runLCM` (`CompRunLCM.lean`) and `runLCMR`
  (`CompRingRun.lean`) are the abbrevs at `callLM env mono` and
  `callLMR env mono`; `runLCHG env snd mono call` (`CompRunLCH.lean`) is
  `runLCX env call (some (snd, mono))`.  A site that unfolds one of them by
  name also names `runLCG` or `runLCHG`, and `runLCX`
  (`simp only [runLC, runLCG, runLCX]`).

On nomms without `%2` and hints `runLC` is `runL` (`runLC_eq`, `CompRunLCEq.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+past-if`. -/
def pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    CM Map (NextL S) :=
  if HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true then
    pure nex else do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  setTag o region
  pure ⟨mk Sure.bunt nex.laz.fork ((o, mk nex.laz.sure [] []) :: nex.laz.bond), jmp0 o⟩

/-- `+mean-konst`. -/
def meanKonst (env : CallEnv) (b : Bell) (k : Option Noun) : Option Noun :=
  match k with
  | Option.none => Option.none
  | some n => if env.pure b then some n else Option.none

def sixNextForkC [HoonMapKeys Map] (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CM Map (NextL S) := do
  let rCond ← re
  let (g0, g1) ← forkL ⟨laz, th⟩ rCond
  let rid ← idM
  let rb := rid :: region
  let condBefore ← getCond
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← getCond
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  let (lazy, yes, nuh) ← sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween
  let lazy ← liftO (pastFork cod lazy p)
  let o ← emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩
  let lazy ← lazyShut o lazy
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  copyL nexCond lazy

def sixNextSimpleC [HoonMapKeys Map] (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p : Nomm)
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
  let lazy ← liftO (pastFork cod lazy p)
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
    let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
    let lazy ← lazyShut o lazy
    copyL ⟨nexCond.laz, jmp0 o⟩ lazy

def sixNextLC [HoonMapKeys Map] (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p q r : Nomm) :
    Nat → Lazy S → Jmp → List Nat → CM Map (NextL S)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixNextLC cod rp rq rr p q r fuel rest th region
      copyAll nex bys
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess noSoft laz) ||
            softFork noSoft (fun _ => false) laz then do
          let (out, pro) ← kerf ⟨laz, th⟩
          sixNextLC cod rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else sixNextForkC cod rp rq rr p laz th region
      else sixNextSimpleC cod rp rq rr p laz th region

/-- **The one run**: `runLC` with the case `%2` as `call` applied to the runs of `p` and `q`, and
the hint cases of `+run` at `hint = some (snd, mono)` (`none` at `hint = none`).  Its abbrevs:
`runLCG` (no hint case: `runLC`, `runLCM`, `runLCMR`) and `runLCHG` (`runLCH`, `runLCHR`). -/
def runLCX [HoonMapKeys Map] (env : CallEnv)
    (call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun) → Option Nomm → CGoalL S → List Nat → CM Map (NextL S)) :
    Option ((Nomm → NeedOrd → Bool) × Bool) → Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)
  | hint, sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CM Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← runLCX env call hint sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runLCX env call hint sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← runLCX env call hint sup q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runLCX env call hint sup p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | _, _, Nomm.n0 ax, goal, _ =>
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextL goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | _, _, Nomm.n1 k, goal, _ =>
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
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
  | hint, sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runLCX env call hint sup p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | hint, sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | hint, sup, Nomm.n5 p q, goal, region => do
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
      let nexq ← runLCX env call hint sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← runLCX env call hint sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz
  | hint, sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLC env.cod (runLCX env call hint sup p) (runLCX env call hint sup q) (runLCX env call hint sup r) p q r 3 laz th region
      | _ => do
          let nex1 ← runLCX env call hint sup r goal region
          let nex0 ← runLCX env call hint sup q goal region
          let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
          let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
          setTag yes region
          setTag nuh region
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)
          let nexCond ← runLCX env call hint sup p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
            let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
            let lazy ← lazyShut o lazy
            copyL ⟨nexCond.laz, jmp0 o⟩ lazy
  | hint, sup, Nomm.n7 p q, goal, region => do
      let nex ← runLCX env call hint (some p) q goal region
      runLCX env call hint sup p nex.goal region
  | hint, sup, Nomm.n10 a v q, goal, region => do
      let next ← simpleNextL goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
      let nexDon ← runLCX env call hint sup v (CGoalL.next don nexR.th) region
      let nexDon ← pastL env.cod nexDon q region
      let nexRec ← runLCX env call hint sup q (CGoalL.next nexR.laz nexDon.th) region
      copyL nexRec nexDon.laz
  | hint, sup, Nomm.n2 p q info, goal, region =>
      call (runLCX env call hint sup p) (runLCX env call hint sup q) p q info sup goal region
  | some (snd, mono), sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then runLCX env call (some (snd, mono)) sup q goal region else do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      let epil ← emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩
      let nexFol ← runLCX env call (some (snd, mono)) sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← lazyBound nexFol region
      let prol ← emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩
      pure ⟨nexFol.laz, jmp0 prol⟩
  | some (snd, mono), sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← runLCX env call (some (snd, mono)) sup q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← pastL env.cod nexFol h region
        let nexToke ← runLCX env call (some (snd, mono)) sup h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyL nexToke nexFol.laz
      else do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      let toke ← re
      let epil ← emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩
      let nexFol1 ← runLCX env call (some (snd, mono)) sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← lazyBound nexFol1 region
      let prol ← emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩
      let nexToke ← runLCX env call (some (snd, mono)) sup h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyL nexToke nexFol2.laz
  | some (snd, mono), sup, Nomm.mean p b q body k, goal, region =>
      match meanKonst env b k with
      | Option.none =>
          if mono then do
            let nex ← simpleNextL goal
            let nex ← pastIfL snd nex q region
            let toke ← re
            let epil ← emit ⟨[], [Pole.hde Tag.mean toke body], Termin.hop nex.th⟩
            let nexFol1 ← runLCX env call (some (snd, mono)) sup q (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← lazyBound nexFol1 region
            let prol ← emit ⟨[], [Pole.hdp Tag.mean toke body], Termin.hop nexFol2.th⟩
            let nexToke ← runLCX env call (some (snd, mono)) sup p (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
            copyL nexToke nexFol2.laz
          else fun _ => Option.none
      | some n => do
          let subNed ← needOrdAllocRegs NeedOrd.none
          let nex ← simpleNextL goal
          let nex ← pastIfL snd nex q region
          let epil ← emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩
          let nexFol1 ← runLCX env call (some (snd, mono)) sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← lazyBound nexFol1 region
          let prol ← emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩
          if !(snd p NeedOrd.none) then fun _ => Option.none else do
          let nexTrap ← runLCX env call (some (snd, mono)) sup p (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyL nexTrap nexFol2.laz
  | some (snd, mono), sup, Nomm.n12 p q, goal, region => do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      let rPath ← re
      let rRef ← re
      let oSpy ← emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩
      let nexPath ← runLCX env call (some (snd, mono)) sup q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← pastL env.cod nexPath p region
      let nexRef ← runLCX env call (some (snd, mono)) sup p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyL nexRef nexPath.laz
  | _, _, _, _, _ => fun _ => Option.none

/-- **`runLCG env call`**: the run over the call law `call` with no hint case (`runLCX` at
`none`).  Its abbrevs: `runLC`, `runLCM`, `runLCMR`. -/
abbrev runLCG [HoonMapKeys Map] (env : CallEnv)
    (call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun) → Option Nomm → CGoalL S → List Nat → CM Map (NextL S)) :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCX env call Option.none

/-- **`runLC env`**: the run over a call law at `callL env` (`CompCall.lean`). -/
abbrev runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCG env (callL env)

end Comp
end SkaModel
end Formalization
