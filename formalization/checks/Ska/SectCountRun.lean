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
Track U13: every step of `runS` goes through `ck` with the step's name (the calculus field: `split`, `past`, `copy`,
`tail`, `hop`, `fork`, `forkSure`, `sect`, `pastFork`, `brn`, `lazyShut`, `kerf`, `collapse`, `forl`, `mede`, `leaf`,
`mono`, `softBond`, `meanBond`, `new`, `keyBlock`, `hopJoin`, `same`, ...), the contexts (a `Cx.pend` in front from
`+fork` to `brn`) and the stack that field has after it; `stepC` checks `CondFam`'s clause there (bits `67108864 * m`,
`checks/Ska/SectCondFamStep.lean`).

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
/-- Track U12: what a sub-run sees of the runs around it: an enclosing run's start (its `Gen`, goal and region, the
length of the stack below its goal and of its goal's riders, to cut the stack down to the run's own), or the
test register of a `+fork` whose branches are being compiled (the mark `Pd` puts on the pending element); track U13:
or the atom register `+collapse-lazy-atom` returned, from that step until the step that defines it (`+forl`'s block
parameter in `%3` / `%5`, the tail block's `inc` in `%4`). -/
inductive Cx where
  | run (g : Comp.Gen TM) (goal : CGoalL LS) (region : List Nat) (nG nR : Nat)
  | pend (rc : Nat)
  | atom (r : Nat)

abbrev WrS := List Cx → List (Lazy LS) → Stk → (List Cx → CGoalL LS → List Nat → CMS TM (NextL LS)) → CGoalL LS → List Nat →
  CMS TM (NextL LS)
abbrev RS := List Cx → List (Lazy LS) → Stk → CGoalL LS → List Nat → CMS TM (NextL LS)
/-- The hook right before `sect`: the stack there, the two branch results, the two ends, the region, the
two cond reads; track U10: the test's register (`+fork` path only); track U11: `bo` at the arm's start (`DISectCount`'s
`s0.g.bo`). -/
abbrev HookS := Stk → NextL LS → NextL LS → Nat → Nat → List Nat → TM (Nat × List Nat) → TM (Nat × List Nat) →
  Option Nat → Nat → CMS TM Unit

/-- Track U13: a check after a step of the run: the step's name (the calculus' field), the contexts (a `Cx.pend` in
front while `+fork`'s mark is on the pending element), the stack the field has after the step, the state. -/
abbrev StepC := String → List Cx → Stk → GenSf TM → Bool

/-- A step of the run, checked after it at the stack `post` of its calculus field and the contexts `cxf` of its
answer (track U13; at a check that always answers `true` it is the step itself). -/
def ckx {α : Type} (sc : StepC) (nm : String) (cxf : α → List Cx) (post : α → Stk) (m : CMS TM α) : CMS TM α := fun s =>
  match m s with
  | Option.none => Option.none
  | some (x, s') => if sc nm (cxf x) (post x) s' then some (x, s') else Option.none

/-- `ckx` at contexts that do not depend on the answer. -/
abbrev ck {α : Type} (sc : StepC) (nm : String) (cx : List Cx) (post : α → Stk) (m : CMS TM α) : CMS TM α :=
  ckx sc nm (fun _ => cx) post m

/-- The contexts after `+collapse-lazy-atom`: its atom register in front (track U13). -/
def atomCx (cx : List Cx) : Option (Nat × Nat) → List Cx
  | some (r, _) => Cx.atom r :: cx
  | Option.none => cx

/-- The sure tree `this r`. -/
abbrev thisL (r : Nat) : Lazy LS := ofSure ⟨Need.this r, HoonSet.empty⟩

/-- `+fork` path of `%6` on `%next`, stack-aware -/
def forkS (sc : StepC) (hk : HookS) (cod : Bell → Option Bool) (rp rq rr : RS) (p : Nomm) (cx : List Cx) (R : List (Lazy LS)) (Gs : Stk)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let gA ← liftS (get : CM TM (Comp.Gen TM))
  let rCond ← ck sc "same" cx (fun _ => (CGoalL.next laz th, R) :: Gs) (liftS re)
  let P : El := (CGoalL.next (ofSure Sure.bunt) th, R)
  let cxp := Cx.pend rCond :: cx
  let (g0, g1) ← ck sc "fork" cxp (fun x => (x.1.goal, []) :: (x.2.goal, []) :: P :: Gs) (liftS (forkL ⟨laz, th⟩ rCond))
  let rid ← ck sc "same" cxp (fun _ => (g0.goal, []) :: (g1.goal, []) :: P :: Gs) (liftS idM)
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr cxp [] ((g0.goal, []) :: P :: Gs) (CGoalL.next g1.laz g1.th) rb
  let condBetween ← liftS getCond
  let nex0 ← rq cxp [] ((nex1.goal, []) :: P :: Gs) (CGoalL.next g0.laz g0.th) rb
  hk ((nex0.goal, []) :: (nex1.goal, []) :: P :: Gs) nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween (some rCond) gA.bo
  let (lazy, yes, nuh) ← ck sc "sect" cxp (fun t => (CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R) :: Gs)
    (liftS (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween))
  let lazy ← ck sc "pastFork" cxp (fun l => (CGoalL.pick (jmp0 yes) (jmp0 nuh), l :: R) :: Gs) (liftS (liftO (pastFork cod lazy p)))
  let o ← ck sc "brn" cx (fun o => (CGoalL.next (thisL rCond) (jmp0 o), lazy :: R) :: Gs)
    (liftS (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩))
  let lazy ← ck sc "lazyShut" cx (fun l => (CGoalL.next (thisL rCond) (jmp0 o), l :: R) :: Gs) (lazyShutS o lazy)
  let nexCond ← rp cx (lazy :: R) Gs (CGoalL.next (thisL rCond) (jmp0 o)) region
  ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexCond lazy))

/-- The tail of `%6` after the `%pick` run (`+fork-sure` path and `%6` on a goal with no tree): `+copy`, or a hop,
`+lazy-shut` and `+copy` where the fork tree is big. -/
def sixTail (sc : StepC) (cx : List Cx) (R : List (Lazy LS)) (Gs : Stk) (nexCond : NextL LS) (lazy : Lazy LS) :
    CMS TM (NextL LS) :=
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexCond lazy))
  else do
    let o ← ck sc "hop" cx (fun o => (CGoalL.next nexCond.laz (jmp0 o), lazy :: R) :: Gs)
      (liftS (emit ⟨[], [], Termin.hop nexCond.th⟩))
    let lazy ← ck sc "lazyShut" cx (fun l => (CGoalL.next nexCond.laz (jmp0 o), l :: R) :: Gs) (lazyShutS o lazy)
    ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy))

/-- `+fork-sure` path of `%6` on `%next`, stack-aware -/
def simpleS (sc : StepC) (hk : HookS) (cod : Bell → Option Bool) (rp rq rr : RS) (p : Nomm) (cx : List Cx) (R : List (Lazy LS)) (Gs : Stk)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let gA ← liftS (get : CM TM (Comp.Gen TM))
  let P : El := (CGoalL.next (ofSure Sure.bunt) th, R)
  let (o0, o1, s0, s1) ← ck sc "forkSure" cx (fun x => (CGoalL.next (ofSure x.2.2.1) (jmp0 x.1), []) ::
      (CGoalL.next (ofSure x.2.2.2) (jmp0 x.2.1), []) :: P :: Gs) (do
    let o0 ← liftS oo
    let o1 ← liftS oo
    let (s0, s1) ← liftS (forkSure laz.sure th.there o0 o1)
    pure (o0, o1, s0, s1))
  let rid ← ck sc "same" cx (fun _ => (CGoalL.next (ofSure s0) (jmp0 o0), []) ::
      (CGoalL.next (ofSure s1) (jmp0 o1), []) :: P :: Gs) (liftS idM)
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr cx [] ((CGoalL.next (ofSure s0) (jmp0 o0), []) :: P :: Gs) (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← liftS getCond
  let nex0 ← rq cx [] ((nex1.goal, []) :: P :: Gs) (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  hk ((nex0.goal, []) :: (nex1.goal, []) :: P :: Gs) nex0 nex1 o0 o1 rb condBefore condBetween Option.none gA.bo
  let (lazy, yes, nuh) ← ck sc "sect" cx (fun t => (CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R) :: Gs)
    (liftS (sect nex0 nex1 o0 o1 rb condBefore condBetween))
  let lazy ← ck sc "pastFork" cx (fun l => (CGoalL.pick (jmp0 yes) (jmp0 nuh), l :: R) :: Gs) (liftS (liftO (pastFork cod lazy p)))
  let nexCond ← rp cx (lazy :: R) Gs (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  sixTail sc cx R Gs nexCond lazy

/-- `sixNextLCS`, stack-aware -/
def sixS (sc : StepC) (uni : Bool) (hk : HookS) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool) (rp rq rr : RS) (p q r : Nomm) :
    Nat → List Cx → List (Lazy LS) → Stk → Lazy LS → Jmp → List Nat → CMS TM (NextL LS)
  | 0, _, _, _, _, _, _ => fun _ => Option.none
  | fuel + 1, cx, R, Gs, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixS sc uni hk cod snd rp rq rr p q r fuel cx (bys ++ R) Gs rest th region
      ck sc "copyAll" cx (fun x => (x.goal, R) :: Gs) (liftS (copyAll nex bys))
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        withSoft fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (if uni then fun _ => false else unsoundQR snd q r) laz then do
          let (out, pro) ← ck sc "kerf" cx (fun x => (CGoalL.next (thisL x.2) (jmp0 x.1), R) :: Gs) (kerfS ⟨laz, th⟩)
          sixS sc uni hk cod snd rp rq rr p q r fuel cx R Gs (thisL pro) (jmp0 out) region
        else forkS sc hk cod rp rq rr p cx R Gs laz th region
      else simpleS sc hk cod rp rq rr p cx R Gs laz th region

/-- The call paths' tail: the formula's run at `fol` with the argument's tree `arg` riding on it (none where the
formula is safe), `+past`, the subject's run at `arg` with the formula's tree riding on it, `+copy`. -/
def callTail (sc : StepC) (env : CallEnv) (rp rq : RS) (p : Nomm) (safe : Bool) (cx : List Cx) (R : List (Lazy LS))
    (Gs : Stk) (arg fol : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let nexFol ← (if safe then pure ⟨fol, th⟩ else rq cx (arg :: R) Gs (CGoalL.next fol th) region : CMS TM (NextL LS))
  let nexFol ← ck sc "past" cx (fun x => (x.goal, arg :: R) :: Gs) (liftS (pastL env.cod nexFol p region))
  let nexSub ← rp cx (nexFol.laz :: R) Gs (CGoalL.next arg nexFol.th) region
  ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexSub nexFol.laz))

/-- The sure tree of a need. -/
abbrev nedL (n : Need) : Lazy LS := ofSure ⟨n, HoonSet.empty⟩

/-- `callLS`, stack-aware -/
def callS (sc : StepC) (uni : Bool) (env : CallEnv) (rp rq : RS) (p q : Nomm) (info : Option (Bell × Option Noun))
    (sup : Option Nomm) (cx : List Cx) (R : List (Lazy LS)) (Gs : Stk) (goal : CGoalL LS) (region : List Nat) :
    CMS TM (NextL LS) :=
  match info with
  | Option.none => do
      let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
      let (out, pro) ← ck sc "kerf" cx (fun x => (CGoalL.next (thisL x.2) (jmp0 x.1), R) :: Gs) (kerfS nex)
      let (rSub, rFol, o) ← ck sc "tail" cx
        (fun x => (CGoalL.next (ofSure (lazyReg x.2.1)) (jmp0 x.2.2), ofSure (lazyReg x.1) :: R) :: Gs) (do
        let rSub ← liftS re
        let rFol ← liftS re
        let o ← liftS (emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩)
        pure (rSub, rFol, o))
      callTail sc env rp rq p false cx R Gs (ofSure (lazyReg rSub)) (ofSure (lazyReg rFol)) (jmp0 o) region
  | some (b, key) =>
      let drop : Option Jmp := match goal with
        | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
        | _ => Option.none
      match drop with
      | some th => callTail sc env rp rq p (safeFolFol q) cx R Gs (ofSure Sure.bunt) (ofSure Sure.bunt) th region
      | Option.none =>
          -- the unary run (`callDM`, `mono` `&`): `callPathDM`
          let pathDM (key : Option Noun) (bNed : NeedOrd) : CMS TM (NextL LS) := do
            let subNed ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS (needOrdAllocRegs bNed))
            let (subPes, callBlock) ← ck sc "mono" cx (fun x => (CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R) :: Gs)
              (liftS (monoBlocks b key subNed goal))
            callTail sc env rp rq p (safeFolFol q) cx R Gs (ofSure (lazyReg subPes)) (ofSure Sure.bunt) (jmp0 callBlock) region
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
            let subNed ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS (needOrdAllocRegs bNed))
            let subV := flattenNeed subNed
            let callBlock ← (match goal with
              | CGoalL.done => do
                  let o ← ck sc "tail" cx (fun o => (CGoalL.next (nedL subNed) (jmp0 o), R) :: Gs)
                    (liftS (emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩))
                  if sof then (ck sc "new" cx (fun _ => (CGoalL.next (nedL subNed) (jmp0 o), R) :: Gs)
                    (softNew o 1 b (env.ring b) subNed (env.sure b) 0 0))
                  pure o
              | g => do
                  let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL g))
                  let (out, pro) ← ck sc "kerf" cx (fun x => (CGoalL.next (thisL x.2) (jmp0 x.1), R) :: Gs) (kerfS nex)
                  let o ← ck sc "tail" cx (fun o => (CGoalL.next (nedL subNed) (jmp0 o), R) :: Gs)
                    (liftS (emit ⟨[], [callOpR b (env.ring b) Option.none Option.none subV pro], Termin.hop (jmp0 out)⟩))
                  if sof then (ck sc "new" cx (fun _ => (CGoalL.next (nedL subNed) (jmp0 o), R) :: Gs)
                    (softNew o 0 b (env.ring b) subNed (env.sure b) pro out))
                  pure o : CMS TM Nat)
            let nexArg0 : NextL LS := ⟨nedL subNed, jmp0 callBlock⟩
            let nexArg ← withSoft fun sf => if sf callBlock then
              ck sc "softBond" cx (fun x => (x.goal, R) :: Gs) (softBond nexArg0 region) else pure nexArg0
            callTail sc env rp rq p (safeFolFol q) cx R Gs nexArg.laz (ofSure Sure.bunt) nexArg.th region
          | some k, need =>
            match memoNeed (some k) need with
            | some bNed => do
              let subNed ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS (needOrdAllocRegs bNed))
              let callBlock ← ck sc "keyBlock" cx (fun o => (CGoalL.next (nedL subNed) (jmp0 o), R) :: Gs)
                (keyBlockS b k (flattenNeed subNed) goal)
              let nexArg0 : NextL LS := ⟨nedL subNed, jmp0 callBlock⟩
              let nexArg ← withSoft fun sf => if sf callBlock then
                ck sc "softBond" cx (fun x => (x.goal, R) :: Gs) (softBond nexArg0 region) else pure nexArg0
              callTail sc env rp rq p (safeFolFol q) cx R Gs nexArg.laz (ofSure Sure.bunt) nexArg.th region
            | Option.none => fun _ => Option.none
          | Option.none, Option.none => fun _ => Option.none

/-- A dynamic hint (`%11` with a dynamic tag; `%mean` with no constant on the unary side, tag `%mean`): `+simple-next`,
`+past-if`, the token's register, the epilogue's hop, the formula's run (`rq`), `+lazy-bound`, the prologue's hop, the
token's run (`rh`), `+copy`. -/
def dynS (sc : StepC) (rq rh : RS) (snd : Nomm → NeedOrd → Bool) (tag : Nat) (q : Nomm) (body : Noun) (cx : List Cx)
    (R : List (Lazy LS)) (Gs : Stk) (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) := do
  let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
  let nex ← ck sc "pastIf" cx (fun x => (x.goal, R) :: Gs) (liftS (pastIfL snd nex q region))
  let toke ← ck sc "same" cx (fun _ => (nex.goal, R) :: Gs) (liftS re)
  let epil ← ck sc "hop" cx (fun o => (CGoalL.next nex.laz (jmp0 o), R) :: Gs)
    (liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩))
  let nexFol1 ← rq cx R Gs (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← ck sc "lazyBound" cx (fun x => (x.goal, R) :: Gs) (liftS (lazyBound nexFol1 region))
  let prol ← ck sc "hop" cx (fun o => (CGoalL.next nexFol2.laz (jmp0 o), R) :: Gs)
    (liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩))
  let R2 := nexFol2.laz :: R
  let nexToke ← rh cx R2 Gs (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
  ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexToke nexFol2.laz))

/-- `runG`, stack-aware: every sub-run gets the calculus' riders and pending elements; track U13: every step is
checked after it (`sc`) at the stack its calculus field has there -/
def runS (sc : StepC) (uni : Bool) (hk : HookS) (wr : WrS) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    List Cx → List (Lazy LS) → Stk → Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS)
  | cx, R, Gs, sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => ck sc "tail" cx (fun g => (g, R) :: Gs) (do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o)))
        | g => pure g : CMS TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let R1 := ofSure Sure.bunt :: R
          let o ← ck sc "tail" cx (fun o => (CGoalL.next (ofSure Sure.bunt) (jmp0 o), R1) :: Gs)
            (liftS (emit ⟨[], [], Termin.bom Option.none⟩))
          let nex2 ← wr cx R1 Gs (fun cx => runS sc uni hk wr env snd cx R1 Gs sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← ck sc "past" cx (fun x => (x.goal, R1) :: Gs) (liftS (pastL env.cod nex2 p region))
          let R2 := nex2.laz :: R
          let nex1 ← wr cx R2 Gs (fun cx => runS sc uni hk wr env snd cx R2 Gs sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nex1 nex2.laz))
      | CGoalL.next laz th => do
          let (hed, tel, o) ← ck sc "split" cx (fun x => (CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R) :: Gs)
            (liftS (splitL ⟨laz, th⟩))
          let nexh ← ck sc "past" cx (fun x => (x.goal, tel :: R) :: Gs) (liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region))
          let R1 := nexh.laz :: R
          let nex2 ← wr cx R1 Gs (fun cx => runS sc uni hk wr env snd cx R1 Gs sup q) (CGoalL.next tel nexh.th) region
          let nex2 ← ck sc "past" cx (fun x => (x.goal, R1) :: Gs) (liftS (pastL env.cod nex2 p region))
          let R2 := nex2.laz :: R
          let nex1 ← wr cx R2 Gs (fun cx => runS sc uni hk wr env snd cx R2 Gs sup p) (CGoalL.next nexh.laz nex2.th) region
          ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nex1 nex2.laz))
      | CGoalL.done => fun _ => Option.none
  | cx, R, Gs, sup, Nomm.n0 ax, goal, region =>
      ck sc "leaf" cx (fun x => (x.goal, R) :: Gs) (liftS (runLC env sup (Nomm.n0 ax) goal region))
  | cx, R, Gs, sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← ck sc "mede" cx (fun o => (CGoalL.next (ofSure Sure.bunt) (jmp0 o), R) :: Gs) (medeLS th k laz)
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => ck sc "leaf" cx (fun x => (x.goal, R) :: Gs) (liftS (runLC env sup (Nomm.n1 k) g region))
  | cx, R, Gs, sup, Nomm.n3 p, goal, region =>
      let post (x : Nat × Nat) : Stk := (CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R) :: Gs
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next laz th) region else do
            let a ← ckx sc "collapse" (atomCx cx) (fun _ => (goal, R) :: Gs) (collapseLazyAtomLS ⟨laz, th⟩)
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← ck sc "forl" cx (fun _ => (goal, R) :: Gs) (liftS (forl r o))
                let (r', oc) ← ck sc "tail" cx post (do
                  let r' ← liftS re
                  let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                  pure (r', oc))
                wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let (r, oc) ← ck sc "tail" cx post (do
            let r ← liftS re
            let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
            pure (r, oc))
          wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS doneBlocks)
          let (r, oc) ← ck sc "tail" cx post (do
            let r ← liftS re
            let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
            pure (r, oc))
          wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | cx, R, Gs, sup, Nomm.n4 p, goal, region =>
      let post (x : Nat × Nat) : Stk := (CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R) :: Gs
      match goal with
      | CGoalL.done => do
          let (arg, o) ← ck sc "tail" cx post (do
            let pro ← liftS re
            let arg ← liftS re
            let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
            pure (arg, o))
          wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let (arg, o') ← ck sc "tail" cx post (do
            let pro ← liftS re
            let arg ← liftS re
            let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
            pure (arg, o'))
          wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← ckx sc "collapse" (atomCx cx) (fun _ => (goal, R) :: Gs) (collapseLazyAtomLS ⟨laz, th⟩)
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS re)
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let (arg, o) ← ck sc "tail" cx post (do
            let arg ← liftS re
            let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
            pure (arg, o))
          wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | cx, R, Gs, sup, Nomm.n5 p q, goal, region => do
      let (rp, rq) ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (do
        let rp ← liftS re
        let rq ← liftS re
        pure (rp, rq))
      let R1 := ofSure (lazyReg rp) :: R
      let post (o : Nat) : Stk := (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o), R1) :: Gs
      let o ← (match goal with
        | CGoalL.pick z o => ck sc "tail" cx post (liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩))
        | CGoalL.done => do
            let (o0, o1) ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS doneBlocks)
            ck sc "tail" cx post (liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩))
        | CGoalL.next laz th => do
            let a ← ckx sc "collapse" (atomCx cx) (fun _ => (goal, R) :: Gs) (collapseLazyAtomLS ⟨laz, th⟩)
            match a with
            | Option.none =>
                if th.args = [] then ck sc "tail" cx post (liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩))
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← ck sc "forl" cx (fun _ => (goal, R) :: Gs) (liftS (forl r o))
                ck sc "tail" cx post (liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩)) : CMS TM Nat)
      let nexq ← wr cx R1 Gs (fun cx => runS sc uni hk wr env snd cx R1 Gs sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← ck sc "past" cx (fun x => (x.goal, R1) :: Gs) (liftS (pastL env.cod nexq p region))
      let R2 := nexq.laz :: R
      let nexp ← wr cx R2 Gs (fun cx => runS sc uni hk wr env snd cx R2 Gs sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexp nexq.laz))
  | cx, R, Gs, sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          sixS sc uni hk env.cod snd (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup p))
            (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup q))
            (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup r)) p q r 3 cx R Gs laz th region
      | _ => do
          let G1 : Stk := (goal, R) :: Gs
          let nex1 ← wr cx [] G1 (fun cx => runS sc uni hk wr env snd cx [] G1 sup r) goal region
          let G0 : Stk := (nex1.goal, []) :: (goal, R) :: Gs
          let nex0 ← wr cx [] G0 (fun cx => runS sc uni hk wr env snd cx [] G0 sup q) goal region
          let hj (y n : Nat) : Stk := (CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, nex0.laz), (n, nex1.laz))] [] :: R) :: Gs
          let (yes, nuh) ← ck sc "hopJoin" cx (fun x => hj x.1 x.2) (do
            let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
            let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
            pure (yes, nuh))
          ck sc "same" cx (fun _ => hj yes nuh) (liftS (setTag yes region))
          ck sc "same" cx (fun _ => hj yes nuh) (liftS (setTag nuh region))
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← ck sc "pastFork" cx (fun l => (CGoalL.pick (jmp0 yes) (jmp0 nuh), l :: R) :: Gs)
            (liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)))
          let R1 := lazy :: R
          let nexCond ← wr cx R1 Gs (fun cx => runS sc uni hk wr env snd cx R1 Gs sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          sixTail sc cx R Gs nexCond lazy
  | cx, R, Gs, sup, Nomm.n7 p q, goal, region => do
      let nex ← wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs (some p) q) goal region
      wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup p) nex.goal region
  | cx, R, Gs, sup, Nomm.n10 a v q, goal, region => do
      let next ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
      let (don, rec, o) ← ck sc "into" cx (fun x => (CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R) :: Gs) (liftS (intoL next a))
      let nexR ← ck sc "past" cx (fun x => (x.goal, don :: R) :: Gs) (liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region))
      let R1 := nexR.laz :: R
      let nexDon ← wr cx R1 Gs (fun cx => runS sc uni hk wr env snd cx R1 Gs sup v) (CGoalL.next don nexR.th) region
      let nexDon ← ck sc "past" cx (fun x => (x.goal, R1) :: Gs) (liftS (pastL env.cod nexDon q region))
      let R2 := nexDon.laz :: R
      let nexRec ← wr cx R2 Gs (fun cx => runS sc uni hk wr env snd cx R2 Gs sup q) (CGoalL.next nexR.laz nexDon.th) region
      ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexRec nexDon.laz))
  | cx, R, Gs, sup, Nomm.n2 p q info, goal, region =>
      callS sc uni env (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup p))
        (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup q)) p q info sup cx R Gs goal region
  | cx, R, Gs, sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup q) goal region else do
      let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
      let nex ← ck sc "pastIf" cx (fun x => (x.goal, R) :: Gs) (liftS (pastIfL snd nex q region))
      let epil ← ck sc "hop" cx (fun o => (CGoalL.next nex.laz (jmp0 o), R) :: Gs)
        (liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩))
      let nexFol ← wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← ck sc "lazyBound" cx (fun x => (x.goal, R) :: Gs) (liftS (lazyBound nexFol region))
      let prol ← ck sc "hop" cx (fun o => (CGoalL.next nexFol.laz (jmp0 o), R) :: Gs)
        (liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩))
      pure ⟨nexFol.laz, jmp0 prol⟩
  | cx, R, Gs, sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← wr cx R Gs (fun cx => runS sc uni hk wr env snd cx R Gs sup q) goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← ck sc "past" cx (fun x => (x.goal, R) :: Gs) (liftS (pastL env.cod nexFol h region))
        let R2 := nexFol.laz :: R
        let nexToke ← wr cx R2 Gs (fun cx => runS sc uni hk wr env snd cx R2 Gs sup h) (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexToke nexFol.laz))
      else dynS sc (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup q))
        (fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup h)) snd tag q body cx R Gs goal region
  | cx, R, Gs, sup, Nomm.mean p b q body k, goal, region =>
      let rq : RS := fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup q)
      let rp : RS := fun cx R' Gs' => wr cx R' Gs' (fun cx => runS sc uni hk wr env snd cx R' Gs' sup p)
      if uni then
        -- the unary run (`runLCH`, `mono` `&`)
        match meanKonst env b k with
        | Option.none => dynS sc rq rp snd Tag.mean q body cx R Gs goal region
        | some n => do
            let subNed ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS (needOrdAllocRegs NeedOrd.none))
            let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
            let nex ← ck sc "pastIf" cx (fun x => (x.goal, R) :: Gs) (liftS (pastIfL snd nex q region))
            let epil ← ck sc "hop" cx (fun o => (CGoalL.next nex.laz (jmp0 o), R) :: Gs)
              (liftS (emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩))
            let nexFol1 ← rq cx R Gs (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← ck sc "lazyBound" cx (fun x => (x.goal, R) :: Gs) (liftS (lazyBound nexFol1 region))
            let prol ← ck sc "hop" cx (fun o => (CGoalL.next nexFol2.laz (jmp0 o), R) :: Gs)
              (liftS (emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩))
            if !(snd p NeedOrd.none) then fun _ => Option.none else do
            let R2 := nexFol2.laz :: R
            let nexTrap ← rp cx R2 Gs (CGoalL.next (nedL subNed) (jmp0 prol)) region
            ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexTrap nexFol2.laz))
      else
      let konst := meanKonst env b k
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← ck sc "same" cx (fun _ => (goal, R) :: Gs) (liftS (needOrdAllocRegs bNed))
          let subV := flattenNeed subNed
          let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
          let nex ← ck sc "pastIf" cx (fun x => (x.goal, R) :: Gs) (liftS (pastIfL snd nex q region))
          let epil ← ck sc "hop" cx (fun o => (CGoalL.next nex.laz (jmp0 o), R) :: Gs) (liftS (emit ⟨[], [match konst with
            | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩))
          let nexFol1 ← rq cx R Gs (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← ck sc "lazyBound" cx (fun x => (x.goal, R) :: Gs) (liftS (lazyBound nexFol1 region))
          let prol ← ck sc "hop" cx (fun o => (CGoalL.next nexFol2.laz (jmp0 o), R) :: Gs) (liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩))
          let nexArg0 : NextL LS := ⟨nedL subNed, jmp0 prol⟩
          let R2 := nexFol2.laz :: R
          let nexArg ← (if snd p bNed then pure nexArg0 else
            ck sc "meanBond" cx (fun x => (x.goal, R2) :: Gs) (do
              softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
              softBond nexArg0 region) : CMS TM (NextL LS))
          let nexTrap ← rp cx R2 Gs (CGoalL.next nexArg.laz nexArg.th) region
          ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexTrap nexFol2.laz))
  | cx, R, Gs, sup, Nomm.n12 p q, goal, region => do
      let nex ← ck sc "simpleNext" cx (fun x => (x.goal, R) :: Gs) (liftS (simpleNextL goal))
      let (out, pro) ← ck sc "kerf" cx (fun x => (CGoalL.next (thisL x.2) (jmp0 x.1), R) :: Gs) (kerfS nex)
      let (rPath, rRef, oSpy) ← ck sc "tail" cx
        (fun x => (CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2.2), ofSure (lazyReg x.2.1) :: R) :: Gs) (do
        let rPath ← liftS re
        let rRef ← liftS re
        let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
        pure (rPath, rRef, oSpy))
      let R1 := ofSure (lazyReg rRef) :: R
      let nexPath ← wr cx R1 Gs (fun cx => runS sc uni hk wr env snd cx R1 Gs sup q) (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← ck sc "past" cx (fun x => (x.goal, R1) :: Gs) (liftS (pastL env.cod nexPath p region))
      let R2 := nexPath.laz :: R
      let nexRef ← wr cx R2 Gs (fun cx => runS sc uni hk wr env snd cx R2 Gs sup p) (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      ck sc "copy" cx (fun x => (x.goal, R) :: Gs) (liftS (copyL nexRef nexPath.laz))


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
def hookC0 (hm : Nat) : HookS := fun St _ _ o0end _ rb cb cw rc bo0 s =>
  if cntB hm St o0end rb cb cw bo0 s && (hm &&& 4096 == 0 || pendB St rb rc s) then some ((), s) else Option.none

/-- **The author's dominance at `+sect`** (track U12; the comment above `+$  cond`): an entry branch `b` made
(`made-b` of `+sect`: keys new since `cw`, resp. `cb`) whose tag lacks the region head `rid` (read past the join,
so `+sect` threads it) has its definition `df` available at the branch's jump into the join `oend`.  The classes:
`1` defined in a block on EVERY path from the branch's start `nex.th.there` to `oend` (a block that defines `df`,
as a parameter or an op's destination, cuts the path; `oend` itself may define it); `2` a register of the ROOT (the
sure part) of the branch's result tree (needed at its start, so defined before it); `4` a register of the root of
a tree of the stack beyond the two branches (the pending element's riders, `Gs`: defined before the `%6`); `8` a
register of any other node of the stack's trees or of a soft call.  `m` allows the classes of its bits `1 2 4 8`;
`16` fails where such an entry exists (the runs where the clause is not vacuous). -/
def domB (m : Nat) (St : Stk) (nex0 nex1 : NextL LS) (o0end o1end : Nat) (rb : List Nat)
    (cb cw : TM (Nat × List Nat)) (s : GenSf TM) : Bool :=
  match rb with
  | [] => true
  | rid :: _ =>
  if s.g.drop then true else
  let made (x y : TM (Nat × List Nat)) : List Nat :=
    (TreapMap.tap (difM x y)).filterMap fun (_, (df, tag)) => if tag.any (· == rid) then Option.none else some df
  let es := (made s.g.cond cw).map (·, true) ++ (made cw cb).map (·, false)
  if es.isEmpty then true else
  if m &&& 16 != 0 then false else
  let a := mkBlk (TreapMap.tap s.g.blocks)
  let roots (St : Stk) : List Nat := St.flatMap fun (g, R) =>
    ((match g with | CGoalL.next l _ => [l] | _ => []) ++ R).flatMap fun l => flattenNeed l.sure.ned
  let rest := roots (St.drop 2)
  let other := (stkV St).flatMap (·.2) ++ (DownParV.virtSoft (TreapMap.tap s.soft)).flatMap (·.2)
  es.all fun (df, yes) =>
    let nex := if yes then nex0 else nex1
    let oend := if yes then o0end else o1end
    let ds := DownParCondCheck.defLabs a df
    let cut : Blk := ds.foldl (fun b z => b.setIfInBounds z Option.none) a
    (m &&& 1 != 0 && (ds.contains oend || !((DownParCondCheck.reachFrom cut nex.th.there).getD oend false))) ||
    (m &&& 2 != 0 && (flattenNeed nex.laz.sure.ned).contains df) ||
    (m &&& 4 != 0 && rest.contains df) ||
    (m &&& 8 != 0 && other.contains df)

/-- The hook: fails the run where a clause of `hm` fails; `4096` the writers' clause (`pendB`); track U12: the
dominance (`domB (hm / 65536 % 32)`, where that is not `0`). -/
def hookC (hm : Nat) : HookS := fun St nex0 nex1 o0end o1end rb cb cw rc bo0 s =>
  let dm := hm / 65536 % 32
  if (hookC0 hm St nex0 nex1 o0end o1end rb cb cw rc bo0 s).isSome &&
      (dm == 0 || domB dm St nex0 nex1 o0end o1end rb cb cw s) then some ((), s) else Option.none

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

/-- The run's own stack (track U12): `St` cut to its elements above the `nG` below the run's goal, the bottom one's
riders cut to those in front of the `nR` the goal had (riders are put in front). -/
def relSt (nG nR : Nat) (St : Stk) : Stk :=
  let k := St.length - nG
  (St.take k).mapIdx fun i (g, R) => if i + 1 = k then (g, R.take (R.length - nR)) else (g, R)

/-- `famB`'s walk over the contexts, inner first, with the pending registers `pd` of the `+fork`s met so far. -/
def famGo (m : Nat) (St : Stk) (s : GenSf TM) : List Nat → List Cx → Bool
  | _, [] => true
  | pd, Cx.pend rc :: cx => famGo m St s (rc :: pd) cx
  | pd, Cx.atom r :: cx => famGo m St s (if m &&& 16 != 0 then r :: pd else pd) cx
  | pd, Cx.run g0 goal region nG nR :: cx =>
    (match (if m &&& 8 != 0 then [1000000007] else region) with
     | [] => true
     | rid :: _ =>
       let es := (TreapMap.tap s.g.cond).filterMap fun (k, (df, tag)) =>
         if HoonMap.get g0.cond k == some (df, tag) || tag.any (· == rid) then Option.none else some df
       if es.isEmpty then true else
       if m &&& 2 != 0 then false else
       let a := mkBlk (TreapMap.tap s.g.blocks)
       let rs := (RawStRunCheck.entL goal).map (DownParCondCheck.reachFrom a)
       let V := stkV (relSt nG nR St)
       let ok (o : Nat) : Bool := g0.bo ≤ o && o < s.g.bo && (m &&& 1 == 0 || rs.all fun r => !(r.getD o false))
       es.all fun df =>
         (m &&& 4 == 0 && pd.contains df) ||
         (DownParCondCheck.defLabs a df).any ok || V.any fun (z, rs) => rs.contains df && ok z) &&
    famGo m St s pd cx

/-- **`CondFam`'s clause at an intermediate state** (track U12, U11 7.2 'Not tested'): for every enclosing run
`Cx.run g0 goal (rid :: _) nG nR` of `cx`, every entry of `cond` changed since `g0` whose tag lacks `rid` has a
reason at the state `s` with the stack `St` cut to that run's own (`relSt`): its definition `df` is the test
register of a `+fork` inside that run whose branches are being compiled (pending: a `Cx.pend` in front of it), or
it sits at a label `o` in `[g0.bo, bo)`, defined there (`defLabs`) or a register of a node of the run's own stack's
trees there (`stkV`), with (`m` bit `1`) no entry of the run's goal tree reaching `o`.  `2` fails where such an
entry exists (not vacuous); `4` drops the pending case; `8` takes for every run a region head no tag holds (`1000000007`,
the family at ANY `rid`, as `CondStepOpen` asks it, and at the top run too); `16` (track U13) the atom register of a
`+collapse-lazy-atom` (a `Cx.atom` in front) pending too, until the step that defines it. -/
def famB (m : Nat) (cx : List Cx) (St : Stk) (s : GenSf TM) : Bool :=
  s.g.drop || famGo m St s [] cx

/-- The wrapper of every sub-run: `64` the run clause (`RunCond`, `DownParCondCheck.runCondB` at the
goal's targets), `128` with its entries too, `256` the body frame (`BodyKeep`, `bodyKeepB`); `2048` the
run clause with the virtual alternative (`runCondVB`); track U11: `16384` the reach clause (`mainLineB 7`), `32768`
fail where it is not vacuous (`mainLineB 8`); track U12: `CondFam`'s clause against every enclosing run, at the
sub-run's start and end (`famB (hm / 2097152 % 16)` where bit `2097152 * 16` is set). -/
def WC (hm : Nat) : WrS := fun cx R Gs f goal region s =>
  let fm := hm / 2097152 % 32
  let cx' := Cx.run s.g goal region Gs.length R.length :: cx
  if fm &&& 16 != 0 && !(famB (fm &&& 15) cx ((goal, R) :: Gs) s) then Option.none else
  match f cx' goal region s with
  | Option.none => Option.none
  | some (nex, s') =>
    if fm &&& 16 != 0 && !(famB (fm &&& 15) cx' ((nex.goal, R) :: Gs) s') then Option.none else
    if hm &&& 64 != 0 && !(DownParCondCheck.runCondB false s s' goal region) then Option.none else
    if hm &&& 128 != 0 && !(DownParCondCheck.runCondB true s s' goal region) then Option.none else
    if hm &&& 256 != 0 && !(DownParCondCheck.bodyKeepB s s' goal) then Option.none else
    if hm &&& 2048 != 0 && !(runCondVB s s' goal region nex) then Option.none else
    if hm &&& 16384 != 0 && !(mainLineB 7 s s' goal region nex) then Option.none else
    if hm &&& 32768 != 0 && !(mainLineB 8 s s' goal region nex) then Option.none else
    some (nex, s')

/-- **`CondFam`'s clause after EVERY step of the run** (track U13): at the stack the step's calculus field has after
it, against the current run and every enclosing one (`famB (hm / 67108864 % 16)` where bit `67108864 * 16` is set);
bit `67108864 * 32`: the step `collapse` (`+collapse-lazy-atom`) not checked; bit `67108864 * 64`: its atom register
pending until the step that defines it (`famB` bit `16`). -/
def stepC (hm : Nat) : StepC := fun nm cx St s =>
  let sm := hm / 67108864 % 128
  sm &&& 16 == 0 || (sm &&& 32 != 0 && nm == "collapse") || famB (sm &&& 15 + (sm &&& 64) / 4) cx St s

/-- The whole run, stack-aware, from `gen0` toward `%done`, with the step check `sc`: `uni` the unary text (`runLCH`
with `mono` `&`), else `runLCS2`. -/
def runStC (sc : StepC) (uni : Bool) (hm : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    Option (NextL LS × GenSf TM) :=
  WC hm [] [] [] (fun cx => runS sc uni (hookC hm) (WC hm) env snd cx [] [] Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)

/-- The whole run with the step check of `hm` (`stepC`). -/
def runSt (uni : Bool) (hm : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    Option (NextL LS × GenSf TM) :=
  runStC (stepC hm) uni hm env snd nm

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
