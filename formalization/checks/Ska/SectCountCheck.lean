import checks.Ska.DFEndCheck
import checks.Ska.UnaryEndCheck
import checks.Ska.DownParCondCheck
import lemmas.Ska.DownParVRun

/-! # `+sect`'s run facts EXECUTED on both sides, with the calculus' goal stack (track U6, TEST ONLY)

`Raw.diSectCond_of` (`Ska/DownParVRunAt.lean`) gives the cond fact of `+sect` (`DISectCond`) from three
premises over the run kind `Rk` of a `%6` arm's branch runs: the run clause (`RunCondAt`), the body frame
(`BodyKeepAt`) and the count (`DISectCount`).  `Raw.UnaryDIOpen` asks them at `runKH` (the whole-subject
run, `runLCH` with `mono` `&`), `downPar_finishLFCS2_treap` at `runLCS2`.  Here all of them, and
`DISectCond` itself, are EXECUTED on both sides with the goal stack of the run calculus: `runS` is
O51e's stack-aware copy of `runLCS2` (`scratch-2026-12-07/track-o51/h2.lean`: every sub-run gets the
top's riders `R` and the pending elements `Gs` as the calculus' case lemmas push them; the `%6` branches
`(goal, []) :: (next bunt th, R) :: Gs`), with `uni` the text of `runLCH` (`callDM`'s `callPathDM`
riders as `kur_callPathDM`, `%mean` with `mono`, the unsound test of `sixNextLC`).  A hook right before
`sect` (`cntB`, at the stack `(nex0, []) :: (nex1, []) :: (next bunt th, R) :: Gs` of `DISectCount`) and
a wrapper of every sub-run (`WC`) fail the run where a clause of the mask fails:
* (hook, where `DISectCount`'s antecedent holds: a region, the end `th0` a block that hops) `1` every
  virtual parameter (`softV` and `elsV`, read by `elEs`) defined in no block (`defD = 0`), `2` below
  `re`, `4` at one label only (with `1`, `2`: the count's witness `l` exists); `8` fail there (the runs
  that reach one); `16` fail where the state drops; `32` fail where the pending element or `Gs` holds a
  register (where the stack beyond the branches matters); `512` `SectCondOK` at the join's target with
  those virtual parameters (`DISectCond` itself); `1024` fail where `+sect` threads a definition; `4096`
  (track U10) the writers' clause of a run family (`pendB`: no proxy of a `+fork`'s test register new to an
  enclosing branch run while the register is defined nowhere and in no tree of the stack; FAILS exactly where
  `RunCond` does, see the last guards); `8192` (track U11) `4` as `DISectCount` now states it (a register at
  two labels only where both are below the arm's start; `4` FAILS at a rider of an outer `%pick` goal, `enumC`);
* (every sub-run) `64` `RunCond` (`DownParCondCheck.runCondB`), `128` with the entries, `256` `BodyKeep`
  (`bodyKeepB`), `2048` `RunCondV`: `RunCond` or the definition a register of a node of the result's
  tree at a label the sub-run made that the goal's target and entries do not reach (`runCondVB`); `16384`
  (track U11, U10 7.4) the reach clause of a run family (`mainLineB`: that label on the sub-run's main line,
  reached from the result's start and reaching the goal's target, and no entry of the goal's tree reaching it),
  `32768` fail where it is not vacuous.
`hm = 0`: the copy computes what `runLCS2` / `runLCH` computes (jump, `re`, `bo`, number of blocks).

RESULT (full runs; the guards below are the unary side whole and the n-ary side at every 8th record).
Unary (`UnaryEndCheck`'s 105 + 241 runs; the copy agrees at all 346): `RunCond`, its entries, `BodyKeep`
and `RunCondV` at every sub-run, `1`, `2`, `4`, `512` at every `+sect`; 14 + 14 runs reach a `+sect`
with the antecedent, at 0 + 5 of them the stack beyond the branches holds a register; no `+sect`
threads a definition (`DISectCond` vacuous there); nothing drops.
N-ary (the registered corpus 257 + 171 + 55 + 18 and `MeanForkCheck`'s 396 witnesses; the copy agrees at
all 897): `BodyKeep`, `RunCondV`, `1`, `2`, `4`, `512` hold everywhere; 66 + 104 + 31 + 11 + 348 runs
reach a `+sect` with the antecedent, at 49 + 64 + 20 + 8 + 308 the stack beyond the branches holds a
register, 0 + 9 + 2 + 0 + 24 thread a definition; nothing drops.  **`RunCond` FAILS** (bits `64`,
`128`) at 24 of the 396 `MeanForkCheck` witnesses (indices 100-104, 180-184, 250-259, 340, 367, 388,
391: a `%6` with a `%6` branch in the trap of a `%mean` whose bond is soft, bells `V`, `W`, `X`): a
branch run reads, through a proxy of a lazy block outside the region (tag `[]`), the ROOT register of
its result's tree (at witness 100: proxy `21` of `14`, the result's root at its target `28`), a
virtual parameter defined in no block; `RunCondV` holds there.  So `RunCondAt runLCS2` is false as
C4 / C9k stated it and is restated as `RunCondV` (`Ska/SectRunCond.lean`).  Track U11: the reach clause
(`16384`) holds at every sub-run, whole, not vacuous at 0 + 9 + 2 + 0 + 24 runs (the 24 where `RunCond` fails),
never on the unary side; `DISectCount`'s old uniqueness (`4`) FAILS at 192 of the 256 runs of `enumC` (a rider of
an outer `%pick` goal at both its targets), its restatement (`8192`) holds everywhere.  About 70 s. -/

namespace Formalization.SkaModel.Raw.SectCountCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.GoalRegCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.DefFirstRunCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB)
open Formalization.Compiler (TreapMap)
open Lazy

abbrev El := CGoalL LS × List (Lazy LS)
abbrev Stk := List El
abbrev WrS := List (Lazy LS) → Stk → (CGoalL LS → List Nat → CMS TM (NextL LS)) → CGoalL LS → List Nat →
  CMS TM (NextL LS)
abbrev RS := List (Lazy LS) → Stk → CGoalL LS → List Nat → CMS TM (NextL LS)
/-- The hook right before `sect`: the stack there, the two branch results, the two ends, the region, the
two cond reads; track U10: the test's register (`+fork` path only); track U11: `bo` at the arm's start (`DISectCount`'s
`s0.g.bo`). -/
abbrev HookS := Stk → NextL LS → NextL LS → Nat → Nat → List Nat → TM (Nat × List Nat) → TM (Nat × List Nat) →
  Option Nat → Nat → CMS TM Unit

def ck {α : Type} (_ : String) (_ : Stk) (_ : α → Stk) (m : CM TM α) : CMS TM α := liftS m

/-- `+fork` path of `%6` on `%next`, stack-aware -/
def forkS (hk : HookS) (cod : Bell → Option Bool) (rp rq rr : RS) (p : Nomm) (R : List (Lazy LS)) (Gs : Stk)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let gA ← liftS (get : CM TM (Comp.Gen TM))
  let rCond ← liftS re
  let (g0, g1) ← liftS (forkL ⟨laz, th⟩ rCond)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let P : El := (CGoalL.next (ofSure Sure.bunt) th, R)
  let nex1 ← rr [] ((g0.goal, []) :: P :: Gs) (CGoalL.next g1.laz g1.th) rb
  let condBetween ← liftS getCond
  let nex0 ← rq [] ((nex1.goal, []) :: P :: Gs) (CGoalL.next g0.laz g0.th) rb
  hk ((nex0.goal, []) :: (nex1.goal, []) :: P :: Gs) nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween (some rCond) gA.bo
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let o ← liftS (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← lazyShutS o lazy
  let nexCond ← rp (lazy :: R) Gs (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  liftS (copyL nexCond lazy)

/-- `+fork-sure` path of `%6` on `%next`, stack-aware -/
def simpleS (hk : HookS) (cod : Bell → Option Bool) (rp rq rr : RS) (p : Nomm) (R : List (Lazy LS)) (Gs : Stk)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let gA ← liftS (get : CM TM (Comp.Gen TM))
  let o0 ← liftS oo
  let o1 ← liftS oo
  let (s0, s1) ← liftS (forkSure laz.sure th.there o0 o1)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let P : El := (CGoalL.next (ofSure Sure.bunt) th, R)
  let nex1 ← rr [] ((CGoalL.next (ofSure s0) (jmp0 o0), []) :: P :: Gs) (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← liftS getCond
  let nex0 ← rq [] ((nex1.goal, []) :: P :: Gs) (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  hk ((nex0.goal, []) :: (nex1.goal, []) :: P :: Gs) nex0 nex1 o0 o1 rb condBefore condBetween Option.none gA.bo
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 o0 o1 rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let nexCond ← rp (lazy :: R) Gs (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

/-- `sixNextLCS`, stack-aware -/
def sixS (uni : Bool) (hk : HookS) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool) (rp rq rr : RS) (p q r : Nomm) :
    Nat → List (Lazy LS) → Stk → Lazy LS → Jmp → List Nat → CMS TM (NextL LS)
  | 0, _, _, _, _, _ => fun _ => Option.none
  | fuel + 1, R, Gs, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixS uni hk cod snd rp rq rr p q r fuel (bys ++ R) Gs rest th region
      ck "copyAll" ((nex.goal, bys ++ R) :: Gs) (fun x => [(x.goal, R)] ++ Gs) (copyAll nex bys)
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        withSoft fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (if uni then fun _ => false else unsoundQR snd q r) laz then do
          let (out, pro) ← kerfS ⟨laz, th⟩
          sixS uni hk cod snd rp rq rr p q r fuel R Gs (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else forkS hk cod rp rq rr p R Gs laz th region
      else simpleS hk cod rp rq rr p R Gs laz th region

/-- `callLS`, stack-aware -/
def callS (uni : Bool) (env : CallEnv) (rp rq : RS) (p q : Nomm) (info : Option (Bell × Option Noun)) (sup : Option Nomm)
    (R : List (Lazy LS)) (Gs : Stk) (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) :=
  match info with
  | Option.none => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rSub ← liftS re
      let rFol ← liftS re
      let o ← liftS (emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩)
      let nexFol ← rq (ofSure (lazyReg rSub) :: R) Gs (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← liftS (pastL env.cod nexFol p region)
      let nexSub ← rp (nexFol.laz :: R) Gs (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      liftS (copyL nexSub nexFol.laz)
  | some (b, key) =>
      let drop : Option Jmp := match goal with
        | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
        | _ => Option.none
      match drop with
      | some th => do
          let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
            else rq (ofSure Sure.bunt :: R) Gs (CGoalL.next (ofSure Sure.bunt) th) region : CMS TM (NextL LS))
          let nexFol ← liftS (pastL env.cod nexFol p region)
          let nexSub ← rp (nexFol.laz :: R) Gs (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
          liftS (copyL nexSub nexFol.laz)
      | Option.none =>
          -- the unary run (`callDM`, `mono` `&`): `callPathDM`
          let pathDM (key : Option Noun) (bNed : NeedOrd) : CMS TM (NextL LS) := do
            let subNed ← liftS (needOrdAllocRegs bNed)
            let (subPes, callBlock) ← liftS (monoBlocks b key subNed goal)
            let nexArg : NextL LS := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (nexArg.laz :: R) Gs (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
            let nexFol ← liftS (pastL env.cod nexFol p region)
            let nexSub ← rp (nexFol.laz :: R) Gs (CGoalL.next nexArg.laz nexFol.th) region
            liftS (copyL nexSub nexFol.laz)
          if uni then
            match key, env.ring b, env.need b with
            | Option.none, Option.none, some bNed => pathDM Option.none bNed
            | some k, _, need =>
              match memoNeed (some k) need with
              | some bNed => pathDM (some k) bNed
              | Option.none => fun _ => Option.none
            | _, _, _ => fun _ => Option.none
          else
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
                  pure o : CMS TM Nat)
            let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
            let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (nexArg.laz :: R) Gs (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
            let nexFol ← liftS (pastL env.cod nexFol p region)
            let nexSub ← rp (nexFol.laz :: R) Gs (CGoalL.next nexArg.laz nexFol.th) region
            liftS (copyL nexSub nexFol.laz)
          | some k, need =>
            match memoNeed (some k) need with
            | some bNed => do
              let subNed ← liftS (needOrdAllocRegs bNed)
              let callBlock ← keyBlockS b k (flattenNeed subNed) goal
              let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
              let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
              let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
                else rq (nexArg.laz :: R) Gs (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
              let nexFol ← liftS (pastL env.cod nexFol p region)
              let nexSub ← rp (nexFol.laz :: R) Gs (CGoalL.next nexArg.laz nexFol.th) region
              liftS (copyL nexSub nexFol.laz)
            | Option.none => fun _ => Option.none
          | Option.none, Option.none => fun _ => Option.none

/-- `runG`, stack-aware: every sub-run gets the calculus' riders and pending elements -/
def runS (uni : Bool) (hk : HookS) (wr : WrS) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    List (Lazy LS) → Stk → Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS)
  | R, Gs, sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CMS TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let R1 := ofSure Sure.bunt :: R
          let nex2 ← wr R1 Gs (runS uni hk wr env snd R1 Gs sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← ck "past" ((nex2.goal, R1) :: Gs) (fun x => (x.goal, R1) :: Gs) (pastL env.cod nex2 p region)
          let R2 := nex2.laz :: R
          let nex1 ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          ck "copy" ((nex1.goal, R2) :: Gs) (fun x => (x.goal, R) :: Gs) (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← ck "split" ((CGoalL.next laz th, R) :: Gs)
            (fun x => (CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R) :: Gs) (splitL ⟨laz, th⟩)
          let nexh ← ck "past" ((CGoalL.next hed (jmp0 o), tel :: R) :: Gs) (fun x => (x.goal, tel :: R) :: Gs)
            (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let R1 := nexh.laz :: R
          let nex2 ← wr R1 Gs (runS uni hk wr env snd R1 Gs sup q) (CGoalL.next tel nexh.th) region
          let nex2 ← ck "past" ((nex2.goal, R1) :: Gs) (fun x => (x.goal, R1) :: Gs) (pastL env.cod nex2 p region)
          let R2 := nex2.laz :: R
          let nex1 ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p) (CGoalL.next nexh.laz nex2.th) region
          ck "copy" ((nex1.goal, R2) :: Gs) (fun x => (x.goal, R) :: Gs) (copyL nex1 nex2.laz)
      | CGoalL.done => fun _ => Option.none
  | _, _, sup, Nomm.n0 ax, goal, region => liftS (runLC env sup (Nomm.n0 ax) goal region)
  | _, _, sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env sup (Nomm.n1 k) g region)
  | R, Gs, sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | R, Gs, sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          wr R Gs (runS uni hk wr env snd R Gs sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | R, Gs, sup, Nomm.n5 p q, goal, region => do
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
      let R1 := ofSure (lazyReg rp) :: R
      let nexq ← wr R1 Gs (runS uni hk wr env snd R1 Gs sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← ck "past" ((nexq.goal, R1) :: Gs) (fun x => (x.goal, R1) :: Gs) (pastL env.cod nexq p region)
      let R2 := nexq.laz :: R
      let nexp ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      ck "copy" ((nexp.goal, R2) :: Gs) (fun x => (x.goal, R) :: Gs) (copyL nexp nexq.laz)
  | R, Gs, sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          sixS uni hk env.cod snd (fun R' Gs' => wr R' Gs' (runS uni hk wr env snd R' Gs' sup p))
            (fun R' Gs' => wr R' Gs' (runS uni hk wr env snd R' Gs' sup q))
            (fun R' Gs' => wr R' Gs' (runS uni hk wr env snd R' Gs' sup r)) p q r 3 R Gs laz th region
      | _ => do
          let G1 : Stk := (goal, R) :: Gs
          let nex1 ← wr [] G1 (runS uni hk wr env snd [] G1 sup r) goal region
          let G0 : Stk := (nex1.goal, []) :: (goal, R) :: Gs
          let nex0 ← wr [] G0 (runS uni hk wr env snd [] G0 sup q) goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let R1 := lazy :: R
          let nexCond ← wr R1 Gs (runS uni hk wr env snd R1 Gs sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← lazyShutS o lazy
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | R, Gs, sup, Nomm.n7 p q, goal, region => do
      let nex ← wr R Gs (runS uni hk wr env snd R Gs (some p) q) goal region
      wr R Gs (runS uni hk wr env snd R Gs sup p) nex.goal region
  | R, Gs, sup, Nomm.n10 a v q, goal, region => do
      let next ← ck "simpleNext" ((goal, R) :: Gs) (fun x => (x.goal, R) :: Gs) (simpleNextL goal)
      let (don, rec, o) ← ck "into" ((next.goal, R) :: Gs) (fun x => (CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R) :: Gs)
        (intoL next a)
      let nexR ← ck "past" ((CGoalL.next rec (jmp0 o), don :: R) :: Gs) (fun x => (x.goal, don :: R) :: Gs)
        (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let R1 := nexR.laz :: R
      let nexDon ← wr R1 Gs (runS uni hk wr env snd R1 Gs sup v) (CGoalL.next don nexR.th) region
      let nexDon ← ck "past" ((nexDon.goal, R1) :: Gs) (fun x => (x.goal, R1) :: Gs) (pastL env.cod nexDon q region)
      let R2 := nexDon.laz :: R
      let nexRec ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup q) (CGoalL.next nexR.laz nexDon.th) region
      ck "copy" ((nexRec.goal, R2) :: Gs) (fun x => (x.goal, R) :: Gs) (copyL nexRec nexDon.laz)
  | R, Gs, sup, Nomm.n2 p q info, goal, region =>
      callS uni env (fun R' Gs' => wr R' Gs' (runS uni hk wr env snd R' Gs' sup p))
        (fun R' Gs' => wr R' Gs' (runS uni hk wr env snd R' Gs' sup q)) p q info sup R Gs goal region
  | R, Gs, sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then wr R Gs (runS uni hk wr env snd R Gs sup q) goal region else do
      let nex ← ck "simpleNext" ((goal, R) :: Gs) (fun x => (x.goal, R) :: Gs) (simpleNextL goal)
      let nex ← ck "pastIf" ((nex.goal, R) :: Gs) (fun x => (x.goal, R) :: Gs) (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← wr R Gs (runS uni hk wr env snd R Gs sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← ck "lazyBound" ((nexFol.goal, R) :: Gs) (fun x => (x.goal, R) :: Gs) (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | R, Gs, sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← wr R Gs (runS uni hk wr env snd R Gs sup q) goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let R2 := nexFol.laz :: R
        let nexToke ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup h) (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        liftS (copyL nexToke nexFol.laz)
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← wr R Gs (runS uni hk wr env snd R Gs sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let R2 := nexFol2.laz :: R
      let nexToke ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup h) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      liftS (copyL nexToke nexFol2.laz)
  | R, Gs, sup, Nomm.mean p b q body k, goal, region =>
      if uni then
        -- the unary run (`runLCH`, `mono` `&`)
        match meanKonst env b k with
        | Option.none => do
            let nex ← liftS (simpleNextL goal)
            let nex ← liftS (pastIfL snd nex q region)
            let toke ← liftS re
            let epil ← liftS (emit ⟨[], [Pole.hde Tag.mean toke body], Termin.hop nex.th⟩)
            let nexFol1 ← wr R Gs (runS uni hk wr env snd R Gs sup q) (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← liftS (lazyBound nexFol1 region)
            let prol ← liftS (emit ⟨[], [Pole.hdp Tag.mean toke body], Termin.hop nexFol2.th⟩)
            let R2 := nexFol2.laz :: R
            let nexToke ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
            liftS (copyL nexToke nexFol2.laz)
        | some n => do
            let subNed ← liftS (needOrdAllocRegs NeedOrd.none)
            let nex ← liftS (simpleNextL goal)
            let nex ← liftS (pastIfL snd nex q region)
            let epil ← liftS (emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩)
            let nexFol1 ← wr R Gs (runS uni hk wr env snd R Gs sup q) (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← liftS (lazyBound nexFol1 region)
            let prol ← liftS (emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩)
            if !(snd p NeedOrd.none) then fun _ => Option.none else do
            let R2 := nexFol2.laz :: R
            let nexTrap ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p)
              (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
            liftS (copyL nexTrap nexFol2.laz)
      else
      let konst := meanKonst env b k
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩)
          let nexFol1 ← wr R Gs (runS uni hk wr env snd R Gs sup q) (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let R2 := nexFol2.laz :: R
          let nexTrap ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p) (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
  | R, Gs, sup, Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let R1 := ofSure (lazyReg rRef) :: R
      let nexPath ← wr R1 Gs (runS uni hk wr env snd R1 Gs sup q) (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← ck "past" ((nexPath.goal, R1) :: Gs) (fun x => (x.goal, R1) :: Gs) (pastL env.cod nexPath p region)
      let R2 := nexPath.laz :: R
      let nexRef ← wr R2 Gs (runS uni hk wr env snd R2 Gs sup p) (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      ck "copy" ((nexRef.goal, R2) :: Gs) (fun x => (x.goal, R) :: Gs) (copyL nexRef nexPath.laz)


/-! ## The checks -/

/-- The (label, registers) of every node of the stack's trees, as `elsV` reads them (`elEs`). -/
def stkV (St : Stk) : List (Nat × List Nat) :=
  St.flatMap fun (g, R) => (elEs ((g, R, ()) : GEl LS Unit)).map fun p => (p.1, flattenNeed p.2.sure.ned)

/-- The definitions of the blocks, as `defD` counts them (`Opt.blockDefs`). -/
def defsOf (s : GenSf TM) : List Nat := (TreapMap.tap s.g.blocks).flatMap fun (_, b) => Opt.blockDefs b

/-- `DISectCount`'s clauses at the hook, at the stack `St` there (`true` where its antecedent fails: no
region, no block at the end `o0end`, or one that does not hop): `1` every virtual parameter (the soft
calls' and the stack's, `softV` and `elsV`) defined in no block (`defD = 0`), `2` below `re`, `4` at one
label only; `8` fail where the antecedent holds (to count the runs that reach such a `+sect`); `16` fail
where the state drops; `32` fail where the stack below the two branch results (the pending element and
`Gs`) holds a register (to count where the stack beyond the branches matters); `512` the cond fact itself
(`DISectCond`: `SectCondOK` at the join's target `t` with the same virtual parameters); `1024` fail where
`+sect` threads a definition (to count where `512` is not vacuous); `8192` (track U11) `4` as `DISectCount` now
states it: a register at two labels only where both are below `bo0`, `bo` at the arm's start. -/
def cntB (hm : Nat) (St : Stk) (o0end : Nat) (rb : List Nat) (cb cw : TM (Nat × List Nat)) (bo0 : Nat) (s : GenSf TM) :
    Bool :=
  if hm &&& 16 != 0 && s.g.drop then false else
  match rb with
  | [] => true
  | rid :: _ =>
  match HoonMap.get s.g.blocks o0end with
  | Option.none => true
  | some b0 => match b0.fin with
    | Termin.hop t0 =>
      let V := DownParV.virtSoft (TreapMap.tap s.soft) ++ stkV St
      let ps := V.flatMap fun (z, rs) => rs.map (z, ·)
      let ds := defsOf s
      (hm &&& 8 == 0) &&
      (hm &&& 1 == 0 || ps.all fun (_, r) => !(ds.contains r)) &&
      (hm &&& 2 == 0 || ps.all fun (_, r) => r < s.g.re) &&
      (hm &&& 4 == 0 || ps.all fun (z, r) => ps.all fun (z', r') => r != r' || z == z') &&
      (hm &&& 8192 == 0 || ps.all fun (z, r) => ps.all fun (z', r') => r != r' || z == z' || (z < bo0 && z' < bo0)) &&
      (hm &&& 32 == 0 || (stkV (St.drop 2)).all fun (_, rs) => rs.isEmpty) &&
      (hm &&& (512 + 1024) == 0 ||
        let a := mkBlk (TreapMap.tap s.g.blocks)
        let rch := DownParCondCheck.reachFrom a t0.there
        let th := DownParCondCheck.threaded s.g.cond cb cw rid
        (hm &&& 1024 == 0 || th.isEmpty) &&
        (hm &&& 512 == 0 || th.all fun (df, _) => df < s.g.re &&
          (ps.all fun (z, r) => r != df || !(rch.getD z false)) &&
          (List.range a.size).all fun z => !(rch.getD z false) ||
            match getB a z with
            | Option.none => true
            | some bz => !bz.par.contains df))
    | _ => true

/-- **The writers' clause of a run family at `+sect`** (track U10): `true` unless the `+fork` that made this
`%6`'s branches put a `cond` entry (a proxy of the test's register `rc`) whose tag lacks the region head of an
ENCLOSING branch run (`rid ∈ rb.tail`, so the entry is new since that run's start), while `rc` is defined in no
block and is no register of a tree of the stack (`stkV`) or of a soft call (`softV`): a family over the
calculus' stack whose clause is "every new entry's definition is defined, or a register of the stack's trees"
fails there. -/
def pendB (St : Stk) (rb : List Nat) (rc : Option Nat) (s : GenSf TM) : Bool :=
  match rc with
  | Option.none => true
  | some c =>
    let V := DownParV.virtSoft (TreapMap.tap s.soft) ++ stkV St
    (defsOf s).contains c || V.any (fun (_, rs) => rs.contains c) ||
      (TreapMap.tap s.g.cond).all fun (_, (df, tag)) => df != c || rb.tail.all fun rid => tag.any (· == rid)

/-- The hook: fails the run where a clause of `hm` fails; `4096` the writers' clause (`pendB`). -/
def hookC (hm : Nat) : HookS := fun St _ _ o0end _ rb cb cw rc bo0 s =>
  if cntB hm St o0end rb cb cw bo0 s && (hm &&& 4096 == 0 || pendB St rb rc s) then some ((), s) else Option.none

/-- `RunCond` with a virtual alternative (the candidate restatement, track U6): every entry of `cond` the
sub-run put whose tag does not hold `rid` has its definition defined in a block the sub-run made, OR a
register of a node of the result's tree at a label the sub-run made, where no target of the goal nor
an entry of its tree reaches. -/
def runCondVB (s s' : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS) : Bool :=
  match region with
  | [] => true
  | rid :: _ =>
  if s'.g.drop then true else
  let a := mkBlk (TreapMap.tap s'.g.blocks)
  let xs := RawStRunCheck.tgtL goal ++ RawStRunCheck.entL goal
  let rs := xs.map (DownParCondCheck.reachFrom a)
  let ok (o : Nat) : Bool := s.g.bo ≤ o && o < s'.g.bo && rs.all fun r => !(r.getD o false)
  let vt := DownParV.virtTree nex.laz nex.th.there
  (TreapMap.tap s'.g.cond).all fun (k, (df, tag)) =>
    HoonMap.get s.g.cond k == some (df, tag) || tag.any (· == rid) ||
      (DownParCondCheck.defLabs a df).any ok || vt.any fun (z, rs) => rs.contains df && ok z

/-- **The reach clause of a run family** (track U11, U10 7.4): every entry of `cond` the sub-run put whose tag does
not hold `rid` (a lazy block outside the region reads `df` through a proxy) has `df` at a label `o` the sub-run
made (defined there, or a register of the result's tree there) ON THE MAIN LINE: `o` reached from the result's
start `nex.th.there` (`1`), reaching a target of the goal (`2`), and reached from no entry of the goal's tree
(`4`); `8` fails where such an entry exists (to count where the clause is not vacuous). -/
def mainLineB (m : Nat) (s s' : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS) : Bool :=
  match region with
  | [] => true
  | rid :: _ =>
  if s'.g.drop then true else
  let a := mkBlk (TreapMap.tap s'.g.blocks)
  let rf (t o : Nat) : Bool := t == o || (DownParCondCheck.reachFrom a t).getD o false
  let ok (o : Nat) : Bool := s.g.bo ≤ o && o < s'.g.bo &&
    (m &&& 1 == 0 || rf nex.th.there o) &&
    (m &&& 2 == 0 || (RawStRunCheck.tgtL goal).any (rf o)) &&
    (m &&& 4 == 0 || (RawStRunCheck.entL goal).all fun e => !(rf e o))
  let vt := DownParV.virtTree nex.laz nex.th.there
  (TreapMap.tap s'.g.cond).all fun (k, (df, tag)) =>
    HoonMap.get s.g.cond k == some (df, tag) || tag.any (· == rid) ||
      (m &&& 8 == 0 && ((DownParCondCheck.defLabs a df).any ok || vt.any fun (z, rs) => rs.contains df && ok z))

/-- The wrapper of every sub-run: `64` the run clause (`RunCond`, `DownParCondCheck.runCondB` at the
goal's targets), `128` with its entries too, `256` the body frame (`BodyKeep`, `bodyKeepB`); `2048` the
run clause with the virtual alternative (`runCondVB`); track U11: `16384` the reach clause (`mainLineB 7`), `32768`
fail where it is not vacuous (`mainLineB 8`). -/
def WC (hm : Nat) : WrS := fun _ _ f goal region s =>
  match f goal region s with
  | Option.none => Option.none
  | some (nex, s') =>
    if hm &&& 64 != 0 && !(DownParCondCheck.runCondB false s s' goal region) then Option.none else
    if hm &&& 128 != 0 && !(DownParCondCheck.runCondB true s s' goal region) then Option.none else
    if hm &&& 256 != 0 && !(DownParCondCheck.bodyKeepB s s' goal) then Option.none else
    if hm &&& 2048 != 0 && !(runCondVB s s' goal region nex) then Option.none else
    if hm &&& 16384 != 0 && !(mainLineB 7 s s' goal region nex) then Option.none else
    if hm &&& 32768 != 0 && !(mainLineB 8 s s' goal region nex) then Option.none else
    some (nex, s')

/-- The whole run, stack-aware, from `gen0` toward `%done`: `uni` the unary text (`runLCH` with `mono`
`&`), else `runLCS2`. -/
def runSt (uni : Bool) (hm : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    Option (NextL LS × GenSf TM) :=
  WC hm [] [] (runS uni (hookC hm) (WC hm) env snd [] [] Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)

/-- What a run computes: its jump, `re`, `bo`, the number of blocks. -/
def sig (x : NextL LS × Comp.Gen TM) : Jmp × Nat × Nat × Nat :=
  (x.1.th, x.2.re, x.2.bo, (TreapMap.tap x.2.blocks).length)

/-- At an n-ary record: `(the copy at mask 0 computes what runLCS2 computes, the copy at hm answers)`. -/
def atN (hm : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Bool × Bool) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).map fun (nex, s) =>
    (((runSt false 0 env snd nm).map fun (n, s') => sig (n, s'.g)) == some (sig (nex, s.g)),
     (runSt false hm env snd nm).isSome)

/-- At a unary key (`UnaryEndCheck.endAt`'s run): the same against `runLCH`. -/
def atU (hm : Nat) (ks : List Key) (k : Key) : Option (Bool × Bool) :=
  let env := (SoftAgreeCheck.envK ks true k.bell).noRing
  (runLCH (S := LS) (Map := TM) env (sndT ks) true Option.none k.nm CGoalL.done [] gen0).map fun r =>
    (((runSt true 0 env (sndT ks) k.nm).map fun (n, s') => sig (n, s'.g)) == some (sig r),
     (runSt true hm env (sndT ks) k.nm).isSome)

/-- `(runs, the copy agrees, the copy at hm answers)`. -/
def tal (xs : List (Bool × Bool)) : Nat × Nat × Nat :=
  (xs.length, (xs.filter (·.1)).length, (xs.filter (·.2)).length)

/-- The n-ary side: the four sets of the registered corpus (every `k`-th record), then `MeanForkCheck`'s
witnesses. -/
def tallyN (k hm : Nat) : List (Nat × Nat × Nat) :=
  (sets.map fun (rs, env, snd) => tal ((Sweep.stride k rs).filterMap fun g => match decode g.d with
      | some d => atN hm (env g g.d d) snd d.nm
      | Option.none => Option.none)) ++
  [tal ((Sweep.stride k MeanForkCheck.enumF).filterMap (atN hm MeanForkCheck.envF MeanForkCheck.sndS))]

/-- The unary side: the registered tables, then `tabdump.py`'s (`UnaryEndCheck`'s 105 + 241 keys). -/
def tallyU (hm : Nat) : List (Nat × Nat × Nat) :=
  [DireMapCheck.tabsR, DireMapCheck.tabsT].map fun tabs => tal (tabs.flatMap fun ks => ks.filterMap (atU hm ks))

/-- Track U11 (C9w 7.2's caveat): a rider of a `%pick` goal at both its targets.  The outer `%6` (`+fork-sure`, at the
cell's head, the tail `d`'s tree riding on it) tests a `%6` on its `%pick` goal (`dup0` keeps that goal with its
riders below the branches), whose first branch runs a `%6` with `+sect` under a `%5`.  (C9w's shape
`[[6 [5 [6 x y z] w] b c] d]` does not reach it: `%5` takes the `%pick` goal off the stack.) -/
def shC (x a b c w r b' c' d : Nomm) : Nomm :=
  Nomm.cons (Nomm.n6 (Nomm.n6 x (Nomm.n5 (Nomm.n6 a b c) w) r) b' c') d

def enumC : List Nomm :=
  [Nomm.n0 2, Nomm.n0 6].flatMap fun x => [Nomm.n0 2, Nomm.n0 6].flatMap fun a => [Nomm.n0 6].flatMap fun b =>
  [Nomm.n0 7, Nomm.n1 (A 0)].flatMap fun c => [Nomm.n0 2, Nomm.n1 (A 0)].flatMap fun w =>
  [Nomm.n1 (A 0), Nomm.n5 (Nomm.n0 2) (Nomm.n0 3)].flatMap fun r => [Nomm.n0 2, Nomm.n0 6].flatMap fun b' =>
  [Nomm.n0 3].flatMap fun c' => [Nomm.n0 3, Nomm.n0 2, Nomm.n0 1, Nomm.n1 (A 0)].map fun d => shC x a b c w r b' c' d

/-- `enumC` under `MeanForkCheck`'s environment, at both of its `+sound`s. -/
def tallyC (hm : Nat) : List (Nat × Nat × Nat) :=
  [MeanForkCheck.sndS, MeanForkCheck.sndN].map fun snd => tal (enumC.filterMap (atN hm MeanForkCheck.envF snd))

end Formalization.SkaModel.Raw.SectCountCheck

open Formalization.SkaModel.Raw.SectCountCheck

-- THE CHECKS.  Per table list / corpus set: `(runs, the copy agrees, the copy at the mask answers)`.
-- Unary, every run: the run facts at every sub-run (`RunCond`, entries, `BodyKeep`, `RunCondV`) and the
-- count's clauses, `DISectCond`, no drop at every `+sect`.  NOTHING FAILS.
#guard [64 + 128 + 256 + 2048 + 16384, 1 + 2 + 4 + 16 + 512 + 8192, 1024].map tallyU ==
  List.replicate 3 [(105, 105, 105), (241, 241, 241)]
-- Not vacuous: 14 + 14 runs reach a `+sect` with the antecedent, at 0 + 5 the stack beyond the branches
-- holds a register.
#guard [8, 32].map tallyU == [[(105, 105, 91), (241, 241, 227)], [(105, 105, 105), (241, 241, 236)]]
-- N-ary, every 8th record: `BodyKeep`, `RunCondV`, the count's clauses, `DISectCond`, no drop.  NOTHING FAILS.
#guard [256 + 2048 + 16384, 1 + 2 + 4 + 16 + 512 + 8192].map (tallyN 8) ==
  List.replicate 2 [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)]
-- `RunCond` FAILS at 3 of these 50 witnesses (104, 184, 256 of the 396); `+sect` threads at 3 + 3 runs;
-- 10 + 12 + 4 + 3 + 44 runs reach a `+sect` with the antecedent.
#guard [64, 1024, 8].map (tallyN 8) ==
  [[(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 33), (22, 22, 19), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 23), (22, 22, 10), (7, 7, 3), (3, 3, 0), (50, 50, 6)]]


-- Track U10, the writers' clause of a run family over the calculus' stack (`4096`, `pendB`): at a `+sect` of a
-- `+fork` path, no proxy of the test's register is new to an enclosing branch run while that register is defined
-- nowhere and in no tree of the stack.  Unary: never fails.  N-ary, every 8th record: FAILS at 3 of the 50
-- witnesses.  Whole (`scratch-2026-12-07/track-u2/u10/PendAll.lean`, `PendIdx.lean`): the registered corpus
-- never fails (257 + 171 + 55 + 18); 24 of `MeanForkCheck`'s 396 witnesses fail, EXACTLY the 24 where `RunCond`
-- (`64`) fails.
#guard [4096].map tallyU == [[(105, 105, 105), (241, 241, 241)]]
#guard [4096].map (tallyN 8) == [[(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 47)]]
-- Track U11, aim 0a (U10 7.4): the reach clause of a run family (`16384`, `mainLineB`): every definition a lazy block
-- outside the region reads through a proxy new to a sub-run sits at a label the sub-run made ON ITS MAIN LINE
-- (reached from the result's start, reaching the goal's target) that no entry of the goal's tree reaches; in the
-- NOTHING FAILS guards above, at EVERY sub-run (not only `%6` branch runs).  Not vacuous (`32768`): unary never
-- (no sub-run puts such an entry); n-ary, every 8th record, 3 + 3 runs.  Whole (`scratch-2026-12-07/track-u2/u11/
-- T0w.lean`, `t0w.log`): the clause never fails (257 + 171 + 55 + 18 records, 396 witnesses); not vacuous at
-- 0 + 9 + 2 + 0 + 24 runs, the 24 witnesses EXACTLY those where `RunCond` fails.
#guard [32768].map tallyU == [[(105, 105, 105), (241, 241, 241)]]
#guard [32768].map (tallyN 8) == [[(33, 33, 33), (22, 22, 19), (7, 7, 7), (3, 3, 3), (50, 50, 47)]]
-- Track U11, aim 0b (C9w 7.2's caveat): at a rider of an outer `%pick` goal (`enumC`), `DISectCount`'s old
-- uniqueness (`4`) FAILS at 192 of 256 runs (both `+sound`s): the tail's root register at both targets of the
-- `%pick`; its restatement (`8192`: two labels only below the arm's start) and the other clauses hold at all.
-- Every run reaches a `+sect` with the antecedent (`8`) and a register beyond the branches (`32`); none threads
-- a definition (`1024`); the reach clause holds and is vacuous there (`16384`, `32768`).
#guard [0, 4, 1 + 2 + 16 + 512 + 8192, 8, 32, 1024, 16384, 32768].map tallyC ==
  [[(256, 256, 256), (256, 256, 256)], [(256, 256, 64), (256, 256, 64)], [(256, 256, 256), (256, 256, 256)],
   [(256, 256, 0), (256, 256, 0)], [(256, 256, 0), (256, 256, 0)], [(256, 256, 256), (256, 256, 256)],
   [(256, 256, 256), (256, 256, 256)], [(256, 256, 256), (256, 256, 256)]]
