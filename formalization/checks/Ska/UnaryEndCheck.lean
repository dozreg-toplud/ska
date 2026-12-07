import checks.Ska.DireMapCheck
import checks.Ska.RawStRunCheck

/-! # `LUEnd` at the end of the whole-subject run, EXECUTED (track U1, TEST ONLY)

`Raw.LUEnd g o` (`lemmas/Ska/TotInvUnary.lean`) is the named premise that `Glue.unaryFacts_of` asks
(through `Glue.UnaryEnd`) of the state `g` the whole-subject finish `finishLUCH` hands to
`+to-straight`: `runLCH env snd true` toward `%done` from `gen0`, then `+kerf` (`o` its block).  Its
four fields, as Bools on that state:

* `cnt`: the count over `keyDK` (`GXD (keyDK fun _ => false) g []`), EXACT: at every register defined
  (a parameter or an op's destination, `RawStRunCheck.defsAll`) or a key of `cond`, the definitions,
  the key mark and "at or above `re`" add up to at most one;
* `downPar`: `RawStRunCheck.downParAllB` (all blocks of the state); since track U3 the theorem
  `Raw.downPar_luFin` from the open steps at `DI` (`Raw.UnaryDIOpen`); one of them, `MonoKeep`, executed
  below (`gateM`), is the theorem `Raw.monoKeep_DI` since track U5;
* `argNoKey`: no argument of a jump a key of `cond`, EXACT;
* `noDefLive`: the twin of `NoDefLive (unpM g) o`: `RawInvRegCheck.defFirstB` on the blocks renamed by
  `unproxy` with the entry `o` moved to `0` (`TotInvGenCheck.entryAt0`).

EVALUATED at the keys of `DireMapCheck`: the tables of the REGISTERED corpus (105 keys) and of
`tabdump.py`'s 73 one-poke tables (241 keys), at the compiler's environment without rings
(`SoftAgreeCheck.envK .. |>.noRing`) and `+sound` of the table, as `DireMapCheck.unaryAt`.

RESULT: NOTHING FAILS: all four fields hold at the 346 states (105 + 241, every run and `+kerf`
answer; 3,288 + 8,196 blocks).  Not vacuous: `cnt` fails on every state at `re := 0`, `noDefLive` at
the lowest block other than the entry on 345 of 346.  About 5 s.  The guards at the end. -/

namespace Formalization.SkaModel.Raw.UnaryEndCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)
open Formalization.SkaModel.Raw.DireMapCheck (TM tabsR tabsT)
open Lazy (ofSure mk noneEquivalentL fromL pastFork lazyBig softLess noSoft)

/-- `GXD (keyDK fun _ => false) g []`, exact. -/
def cntB (g : Comp.Gen TM) : Bool :=
  let D := RawStRunCheck.defsAll g
  let K := (TreapMap.tap g.cond).map (·.1)
  (D ++ K).all fun y => D.count y + (if K.contains y then 1 else 0) + (if g.re ≤ y then 1 else 0) ≤ 1

/-- `ArgNoKey g.cond g.blocks`, exact. -/
def argNoKeyB (g : Comp.Gen TM) : Bool :=
  (TreapMap.tap g.blocks).all fun (_, b) => (Opt.getJmps b.fin).all fun j => j.args.all fun a =>
    match a with
    | some r => (HoonMap.get g.cond r).isNone
    | Option.none => true

/-- The twin of `NoDefLive (unpM g) o`: `DefFirst` from the entry, on the renamed blocks. -/
def noDefLiveB (g : Comp.Gen TM) (o : Nat) : Bool :=
  let a := RawInvRegCheck.mkBlk (TotInvGenCheck.entryAt0 (unpM g) o)
  (RawInvRegCheck.defFirstB a (RawInvRegCheck.reach a)).getD false

/-- At a key: `none` when the run or `+kerf` fails, else `[cnt, downPar, argNoKey, noDefLive]` of the
state and its number of blocks. -/
def endAt (ks : List Key) (k : Key) : Option (List Bool × Nat) :=
  let env := (SoftAgreeCheck.envK ks true k.bell).noRing
  (runLCH (S := LS) (Map := TM) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun ((o, _), g) =>
      ([cntB g, RawStRunCheck.downParAllB g, argNoKeyB g, noDefLiveB g o], (TreapMap.tap g.blocks).length)

/-- Per table list: `(keys, states reached, failures per field, blocks in all)`. -/
def endOf (tabs : List (List Key)) : Nat × Nat × List Nat × Nat :=
  let ys := tabs.flatMap fun ks => ks.map (endAt ks)
  let xs := ys.filterMap id
  (ys.length, xs.length, (List.range 4).map (fun i => (xs.filter fun x => x.1.getD i true == false).length),
    (xs.map (·.2)).sum)

/-- Not vacuous: per table list, the states where `cntB` fails at `re := 0` and where `noDefLiveB`
fails at the lowest label that is not the entry. -/
def vacOf (tabs : List (List Key)) : Nat × Nat :=
  let ys : List (Bool × Bool) := tabs.flatMap fun ks => ks.filterMap fun k =>
    let env := (SoftAgreeCheck.envK ks true k.bell).noRing
    (runLCH (S := LS) (Map := TM) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).bind fun (nex, g1) =>
      (kerf nex g1).map fun ((o, _), g) =>
        let other := ((TreapMap.tap g.blocks).map (·.1)).filter (· != o)
        (!cntB { g with re := 0 }, match other.min? with | some z => !noDefLiveB g z | Option.none => false)
  ((ys.filter (·.1)).length, (ys.filter (·.2)).length)

/-! ## The call blocks of `mono` `&` keep `DI` (track U3, EXECUTED)

`runHG gate` is the text of `runLCH` (`Ska/CompRunLCH.lean`) with `monoBlocks` in `callPathDM`
through a gate (`callPathDG`, `callDMG`, `callLMG`: the texts of `callPathDM`, `callDM`, `callLM`).
The gate `gateM mode` reads the state before `monoBlocks b key subNed goal` and its answer
`(sub-pes, o)`: `diB g T` is the twin of `DI` at the one tree `T` (the soft map is empty): `DPV`
(`DownParV.dpvSt`), the parameters distinct, below `re` and no key of `cond` (`parB`, `AB`), every
jump argument below `re` (`ArgLt`), `RawSt` (`stB`), the tree's registers below `re` and its labels
below `bo` where it has registers (`vlt`, `vbo`).  Before: `T` the goal's tree; after: the argument's
tree `lazyReg sub-pes` at `o` (`callPathDM`'s `nexArg`).  Modes: `1` fail when before fails, `2`
fail when before holds and after fails (THE STEP), `8` fail when after fails, `4` fail at every gate
(the runs that reach one).  Not vacuous: `32` fails at a gate whose new blocks hold a jump with
arguments (the hops into the merge block passing `pro-opt`, `pro-pes`), and `16` at such a gate where
`dpvB` does NOT see each such argument put as a virtual parameter at its jump's target.

RESULT: NOTHING FAILS.  At the 346 states' runs, the copy computes what `runLCH` computes (all 346);
91 + 233 runs reach `monoBlocks`, 40 + 34 of them a gate with the merge block (`32`); at every gate
the state before meets the twin (`1`), the state after meets it at the argument's tree (`2`, `8`),
and the twin sees a passed register put as a virtual parameter (`16`).  About 10 s. -/

/-- A gate on `monoBlocks b key subNed goal`: the state before and the step's answer, `none` to fail. -/
abbrev MonoGate := Bell → Option Noun → Need → CGoalL LS → Comp.Gen TM → Option ((Nat × Nat) × Comp.Gen TM) →
  Option ((Nat × Nat) × Comp.Gen TM)

/-- `callPathDM` with `monoBlocks` through the gate. -/
def callPathDG (gate : MonoGate) (env : CallEnv) (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (bNed : NeedOrd) (goal : CGoalL LS) (region : List Nat) : CM TM (NextL LS) := do
  let subNed ← needOrdAllocRegs bNed
  let (subPes, callBlock) ← (fun s => gate b key subNed goal s (monoBlocks b key subNed goal s) : CM TM (Nat × Nat))
  let nexArg : NextL LS := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
  let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
    else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM TM (NextL LS))
  let nexFol ← pastL env.cod nexFol p region
  let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
  copyL nexSub nexFol.laz

/-- `callDM` with `callPathDG`. -/
def callDMG (gate : MonoGate) (env : CallEnv) (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL LS) (region : List Nat) : CM TM (NextL LS) :=
  let drop : Option Jmp := match goal with
    | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
    | _ => Option.none
  match drop with
  | some th => do
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM TM (NextL LS))
      let nexFol ← pastL env.cod nexFol p region
      let nexSub ← rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
      copyL nexSub nexFol.laz
  | Option.none =>
      match key, env.ring b, env.need b with
      | Option.none, Option.none, some bNed => callPathDG gate env rp rq p q b Option.none bNed goal region
      | some k, _, need =>
        match memoNeed (some k) need with
        | some bNed => callPathDG gate env rp rq p q b (some k) bNed goal region
        | Option.none => fun _ => Option.none
      | _, _, _ => fun _ => Option.none

/-- `callLM` with `callDMG`. -/
def callLMG (gate : MonoGate) (env : CallEnv) (mono : Bool) (rp rq : CGoalL LS → List Nat → CM TM (NextL LS))
    (p q : Nomm) (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat) :
    CM TM (NextL LS) :=
  match mono, info with
  | true, some (b, key) => callDMG gate env rp rq p q b key goal region
  | _, _ => callL env rp rq p q info sup goal region

/-- The text of `runLCH` with `callLMG` at `%2`. -/
def runHG (gate : MonoGate) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Option Nomm → Nomm → CGoalL LS → List Nat → CM TM (NextL LS)
  | sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CM TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← runHG gate env snd mono sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runHG gate env snd mono sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← runHG gate env snd mono sup q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runHG gate env snd mono sup p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | _, Nomm.n0 ax, goal, _ =>
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextL goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | _, Nomm.n1 k, goal, _ =>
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
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runHG gate env snd mono sup p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM TM (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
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
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM TM Nat)
      let nexq ← runHG gate env snd mono sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLC env.cod (runHG gate env snd mono sup p) (runHG gate env snd mono sup q) (runHG gate env snd mono sup r) p q r 3 laz th region
      | _ => do
          let nex1 ← runHG gate env snd mono sup r goal region
          let nex0 ← runHG gate env snd mono sup q goal region
          let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
          let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
          setTag yes region
          setTag nuh region
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)
          let nexCond ← runHG gate env snd mono sup p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
            let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
            let lazy ← lazyShut o lazy
            copyL ⟨nexCond.laz, jmp0 o⟩ lazy
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← runHG gate env snd mono (some p) q goal region
      runHG gate env snd mono sup p nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← simpleNextL goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
      let nexDon ← runHG gate env snd mono sup v (CGoalL.next don nexR.th) region
      let nexDon ← pastL env.cod nexDon q region
      let nexRec ← runHG gate env snd mono sup q (CGoalL.next nexR.laz nexDon.th) region
      copyL nexRec nexDon.laz
  | sup, Nomm.n2 p q info, goal, region =>
      callLMG gate env mono (runHG gate env snd mono sup p) (runHG gate env snd mono sup q) p q info sup goal region
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then runHG gate env snd mono sup q goal region else do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      let epil ← emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩
      let nexFol ← runHG gate env snd mono sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← lazyBound nexFol region
      let prol ← emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← runHG gate env snd mono sup q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← pastL env.cod nexFol h region
        let nexToke ← runHG gate env snd mono sup h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyL nexToke nexFol.laz
      else do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      let toke ← re
      let epil ← emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩
      let nexFol1 ← runHG gate env snd mono sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← lazyBound nexFol1 region
      let prol ← emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩
      let nexToke ← runHG gate env snd mono sup h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyL nexToke nexFol2.laz
  | sup, Nomm.mean p b q body k, goal, region =>
      match meanKonst env b k with
      | Option.none =>
          if mono then do
            let nex ← simpleNextL goal
            let nex ← pastIfL snd nex q region
            let toke ← re
            let epil ← emit ⟨[], [Pole.hde Tag.mean toke body], Termin.hop nex.th⟩
            let nexFol1 ← runHG gate env snd mono sup q (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← lazyBound nexFol1 region
            let prol ← emit ⟨[], [Pole.hdp Tag.mean toke body], Termin.hop nexFol2.th⟩
            let nexToke ← runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
            copyL nexToke nexFol2.laz
          else fun _ => Option.none
      | some n => do
          let subNed ← needOrdAllocRegs NeedOrd.none
          let nex ← simpleNextL goal
          let nex ← pastIfL snd nex q region
          let epil ← emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩
          let nexFol1 ← runHG gate env snd mono sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← lazyBound nexFol1 region
          let prol ← emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩
          if !(snd p NeedOrd.none) then fun _ => Option.none else do
          let nexTrap ← runHG gate env snd mono sup p (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyL nexTrap nexFol2.laz
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      let rPath ← re
      let rRef ← re
      let oSpy ← emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩
      let nexPath ← runHG gate env snd mono sup q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← pastL env.cod nexPath p region
      let nexRef ← runHG gate env snd mono sup p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyL nexRef nexPath.laz

/-- Every jump argument below `re` (`ArgLt`). -/
def argLtB (g : Comp.Gen TM) : Bool :=
  (TreapMap.tap g.blocks).all fun (_, b) => (Opt.getJmps b.fin).all fun j => (Opt.jmpRegs j).all (· < g.re)

/-- **The twin of `DI` at one tree** `T` (its target), the soft map empty. -/
def diB (g : Comp.Gen TM) (T : Option (Lazy LS × Nat)) : Bool :=
  let V := (T.map fun (laz, th) => DownParV.virtTree laz th).getD []
  DownParV.dpvSt (TreapMap.tap g.blocks) T [] && RawStRunCheck.parB g && argLtB g && RawStRunCheck.stB g &&
    V.all fun (z, rs) => rs.all (· < g.re) && (rs.isEmpty || z < g.bo)

/-- The gate of `mode` (see the section's doc). -/
def gateM (mode : Nat) : MonoGate := fun _ _ _ goal g r =>
  match r with
  | Option.none => Option.none
  | some ((subPes, o), g') =>
    if mode &&& 4 != 0 then Option.none else
    let pre := diB g (DownParV.goalT goal)
    let post := diB g' (some (ofSure (lazyReg subPes), o))
    if mode &&& 1 != 0 && !pre then Option.none else
    if mode &&& 2 != 0 && pre && !post then Option.none else
    if mode &&& 8 != 0 && !post then Option.none else
    let js := (TreapMap.tap g'.blocks).flatMap fun (z, b) =>
      if g.bo ≤ z then (Opt.getJmps b.fin).filter (fun j => !(Opt.jmpRegs j).isEmpty) else []
    if mode &&& 32 != 0 && !js.isEmpty then Option.none else
    if mode &&& 16 != 0 && !js.isEmpty &&
      DownParV.dpvB (TreapMap.tap g'.blocks) (js.map fun j => (j.there, Opt.jmpRegs j)) then Option.none else
    some ((subPes, o), g')

/-- At a key: the run of `runHG (gateM mode)` from `gen0` toward `%done`, its jump's target, `re`, `bo`. -/
def monoAt (mode : Nat) (ks : List Key) (k : Key) : Option (Nat × Nat × Nat) :=
  let env := (SoftAgreeCheck.envK ks true k.bell).noRing
  (runHG (gateM mode) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).map fun (nex, g) =>
    (nex.th.there, g.re, g.bo)

/-- Per table list: `(keys, mode 0 agrees with runLCH, runs that reach a gate, runs that pass mode)`. -/
def monoOf (mode : Nat) (tabs : List (List Key)) : Nat × Nat × Nat × Nat :=
  let ys := tabs.flatMap fun ks => ks.map fun k =>
    let env := (SoftAgreeCheck.envK ks true k.bell).noRing
    let r := (runLCH (S := LS) (Map := TM) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).map fun (nex, g) =>
      (nex.th.there, g.re, g.bo)
    (monoAt 0 ks k == r, (monoAt 4 ks k).isNone, (monoAt mode ks k).isSome)
  (ys.length, (ys.filter (·.1)).length, (ys.filter (·.2.1)).length, (ys.filter (·.2.2)).length)

end Formalization.SkaModel.Raw.UnaryEndCheck

open Formalization.SkaModel.Raw.UnaryEndCheck
open Formalization.SkaModel.Raw.DireMapCheck (tabsR tabsT)

-- THE CHECK.  `(keys, states reached, failures of [cnt, downPar, argNoKey, noDefLive], blocks)`: the
-- registered tables, then `tabdump.py`'s.  NOTHING FAILS.
#guard endOf tabsR == (105, 105, [0, 0, 0, 0], 3288)
#guard endOf tabsT == (241, 241, [0, 0, 0, 0], 8196)
-- Not vacuous: `cnt` fails at `re := 0` on every state, `noDefLive` at a block other than the entry on
-- all but one.
#guard vacOf tabsR == (105, 105)
#guard vacOf tabsT == (241, 240)
-- The call blocks of `mono` `&` keep `DI` (track U3): `(keys, the copy agrees with runLCH, runs that
-- reach a gate, runs that pass the mode)`.  NOTHING FAILS: before, the step, after.
#guard [1, 2, 8].map (monoOf · tabsR) == List.replicate 3 (105, 105, 91, 105)
#guard [1, 2, 8].map (monoOf · tabsT) == List.replicate 3 (241, 241, 233, 241)
-- Not vacuous: 40 and 34 runs reach a gate with a merge block (`32`), and there the twin sees every
-- passed register put as a virtual parameter at its target (`16`).
#guard (monoOf 32 tabsR, monoOf 16 tabsR) == ((105, 105, 91, 65), (105, 105, 91, 105))
#guard (monoOf 32 tabsT, monoOf 16 tabsT) == ((241, 241, 233, 207), (241, 241, 233, 241))
