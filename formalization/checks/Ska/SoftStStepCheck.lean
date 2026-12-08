import checks.Ska.PLFreshCheck

/-! # The `SoftSt` halves of `SoftStOpen` EXECUTED step by step (track C9q, TEST ONLY)

(Track C9r: all 14 halves are now lemmas, `Ska/DownParVSoftStep.lean`, `+sect`'s `softSt_sect`; `SoftStOpen` is gone.)

`lemmas/Ska/DownParVSoftProd.lean`: `SoftStOpen`, the `SoftSt` halves of 14 steps of `kuStepsGS_of` at the product
`AndI DI SoftSt`.  Here `runH` is the text of `runLCS2` (as `RawStRunCheck.runGates`, with the text of
`sixNextLCS`, `sixNextForkCS`, `sixNextSimpleCS`, `callLS` and `keyBlockS` inlined) with a hook after each of
the 14 steps, numbered as `SoftStOpen`'s fields: `0` forl, `1` collapse, `2` past, `3` simpleNext, `4` pastIf,
`5` lazyBound, `6` leaf, `7` fork, `8` forkSure, `9` sect, `10` hopJoin, `11` lazyShut, `12` kerf, `13` mede; and
`14` (track C9q, `+sect`'s open half) before every `+sect`: the arm goal's target and the two branch ends are
`EntOK` (in `[1, bo)`, no `plain` / `last`; `sectThread` re-points the ends and the join, which hops to that target
and is a label the fork made).
The hook asks what the half concludes, given `SoftSt` before: the soft clause `SoftI` after (`softIB`), every
entry of the step's new trees `EntOK` after (`entsB`), and every `plain` / `last` after one before or at least
`bo` before (`plMonoB`: the old stack's entries, `EntOK` before, stay `EntOK`).  Modes: `0` no check (the copy
computes what `runLCS2` computes), `1` every step, `2 + k` step `k` alone, `100 + k` fail at step `k` (the
records that reach it), `200 + k` fail at step `k` from a state with a soft entry. -/

namespace Formalization.SkaModel.Raw.SoftStStepCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.Raw.PLFrameCheck (plB labsP)
open Lazy

/-! ## The soft clause as a Bool -/

/-- `SoftLab`'s labels of an entry. -/
def labsE (e : SoftCall) : List Nat :=
  [e.head, e.last, e.plain] ++ (match e.aux with | some (a, _) => [a] | Option.none => [])

def hopTo (b : Blob) (x : Nat) : Bool := match b.fin with | Termin.hop t => t.there == x | _ => false

/-- `SoftEnt` as a Bool. -/
def entB (g : Comp.Gen TM) (e : SoftCall) : Bool :=
  (e.kin != 0 || (HoonMap.get g.blocks e.plain).any fun b => b.par.isEmpty && b.fin == Termin.hop (jmp0 e.out)) &&
  (e.kin != 2 || (HoonMap.get g.blocks e.plain).any fun b => hopTo b e.out) &&
  (!(e.kin == 0 || e.kin == 2) || (HoonMap.get g.blocks e.last).any fun b => hopTo b e.plain) &&
  (e.kin != 2 || match e.aux with | some (a, _) => decide (a < g.bo) | Option.none => true)

/-- `SoftI` as a Bool. -/
def softIB (g : Comp.Gen TM) (sm : TM SoftCall) : Bool :=
  let L := Formalization.Compiler.TreapMap.tap sm
  (L.all fun (k, e) => entB g e && decide (k < g.bo) && (labsE e).all fun x => decide (x < g.bo)) &&
  L.all fun (k, e) => L.all fun (k', e') => k == k' || (labsE e).all fun x => x != e'.plain && x != e'.last

/-- The new trees' entries `EntOK` after. -/
def entsB (s' : GenSf TM) (E : List (Nat × Lazy LS)) : Bool :=
  E.all fun p => decide (1 ≤ p.1) && decide (p.1 < s'.g.bo) && !plB s'.soft p.1

/-- Every `plain` / `last` after one before or at least `bo` before. -/
def plMonoB (s s' : GenSf TM) : Bool := (labsP s'.soft).all fun x => plB s.soft x || decide (s.g.bo ≤ x)

def stepB (s s' : GenSf TM) (E : List (Nat × Lazy LS)) : Bool := softIB s'.g s'.soft && entsB s' E && plMonoB s s'

/-- O51j's `HeadHop` with `HeadNext` (track C9u): every soft key `k` has its head at `k + 1`, and there a block
that hops to `k` passing nothing. -/
def headHopB (s : GenSf TM) : Bool :=
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (k, e) =>
    e.head == k + 1 && (HoonMap.get s.g.blocks (k + 1)).any fun b => b.fin == Termin.hop (jmp0 k)

abbrev Hk := Nat → GenSf TM → GenSf TM → List (Nat × Lazy LS) → Bool

def hkM (mode : Nat) : Hk := fun k s s' E =>
  if mode == 0 then true
  else if mode == 300 then headHopB s'
  else if mode == 1 || mode == 2 + k then stepB s s' E
  else if mode == 100 + k then false
  else if mode == 200 + k then (Formalization.Compiler.TreapMap.tap s.soft).isEmpty
  else true

/-- Step `k` with the hook after it on the new trees' entries `E`. -/
def st {α : Type} (hk : Hk) (k : Nat) (E : α → List (Nat × Lazy LS)) (m : CMS TM α) : CMS TM α := fun s =>
  match m s with
  | Option.none => Option.none
  | some (x, s') => if hk k s s' (E x) then some (x, s') else Option.none

def eN (x : NextL LS) : List (Nat × Lazy LS) := entries x.laz
def e0 {α : Type} (_ : α) : List (Nat × Lazy LS) := []

/-! ## The runner -/

def sixForkH (hk : Hk) (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let rCond ← liftS re
  let (g0, g1) ← st hk 7 (fun x => entries x.1.laz ++ entries x.2.laz) (liftS (forkL ⟨laz, th⟩ rCond))
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← liftS getCond
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  st hk 14 (fun _ => [(th.there, ofSure Sure.bunt), (g0.th.there, ofSure Sure.bunt), (g1.th.there, ofSure Sure.bunt)])
    (pure () : CMS TM Unit)
  let (lazy, yes, nuh) ← st hk 9 (fun x => entries x.1)
    (liftS (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween))
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let o ← liftS (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← st hk 11 entries (lazyShutS o lazy)
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  liftS (copyL nexCond lazy)

def sixSimpleH (hk : Hk) (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let ((o0, o1), (s0, s1)) ← st hk 8 e0 (do
    let o0 ← liftS oo
    let o1 ← liftS oo
    let q ← liftS (forkSure laz.sure th.there o0 o1)
    pure ((o0, o1), q) : CMS TM ((Nat × Nat) × (Sure LS × Sure LS)))
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← liftS getCond
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  st hk 14 (fun _ => [(th.there, ofSure Sure.bunt), (o0, ofSure Sure.bunt), (o1, ofSure Sure.bunt)])
    (pure () : CMS TM Unit)
  let (lazy, yes, nuh) ← st hk 9 (fun x => entries x.1) (liftS (sect nex0 nex1 o0 o1 rb condBefore condBetween))
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← st hk 11 entries (lazyShutS o lazy)
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

def sixH (hk : Hk) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) :
    Nat → Lazy LS → Jmp → List Nat → CMS TM (NextL LS)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixH hk cod snd rp rq rr p q r fuel rest th region
      liftS (copyAll nex bys)
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        withSoft fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (unsoundQR snd q r) laz then do
          let (out, pro) ← st hk 12 e0 (kerfS ⟨laz, th⟩)
          sixH hk cod snd rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else sixForkH hk cod rp rq rr p laz th region
      else sixSimpleH hk cod rp rq rr p laz th region

def callH (hk : Hk) (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat) :
    CMS TM (NextL LS) :=
  match info with
  | Option.none => do
      let nex ← st hk 3 eN (liftS (simpleNextL goal))
      let (out, pro) ← st hk 12 e0 (kerfS nex)
      let rSub ← liftS re
      let rFol ← liftS re
      let o ← liftS (emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩)
      let nexFol ← rq (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← st hk 2 eN (liftS (pastL env.cod nexFol p region))
      let nexSub ← rp (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      liftS (copyL nexSub nexFol.laz)
  | some (b, key) =>
      let drop : Option Jmp := match goal with
        | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
        | _ => Option.none
      match drop with
      | some th => do
          let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
            else rq (CGoalL.next (ofSure Sure.bunt) th) region : CMS TM (NextL LS))
          let nexFol ← st hk 2 eN (liftS (pastL env.cod nexFol p region))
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
                  let nex ← st hk 3 eN (liftS (simpleNextL g))
                  let (out, pro) ← st hk 12 e0 (kerfS nex)
                  let o ← liftS (emit ⟨[], [callOpR b (env.ring b) Option.none Option.none subV pro],
                    Termin.hop (jmp0 out)⟩)
                  if sof then softNew o 0 b (env.ring b) subNed (env.sure b) pro out
                  pure o : CMS TM Nat)
            let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
            let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
            let nexFol ← st hk 2 eN (liftS (pastL env.cod nexFol p region))
            let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
            liftS (copyL nexSub nexFol.laz)
          | some k, need =>
            match memoNeed (some k) need with
            | some bNed => do
              let subNed ← liftS (needOrdAllocRegs bNed)
              let callBlock ← (do
                let nex ← st hk 3 eN (liftS (simpleNextL goal))
                let (out, pro) ← st hk 12 e0 (kerfS nex)
                liftS (emit ⟨[], [callOp b (some k) Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩)
                : CMS TM Nat)
              let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
              let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
              let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
                else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
              let nexFol ← st hk 2 eN (liftS (pastL env.cod nexFol p region))
              let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
              liftS (copyL nexSub nexFol.laz)
            | Option.none => fun _ => Option.none
          | Option.none, Option.none => fun _ => Option.none

/-- **The runner**: `runLCS2`'s text with the hook after each of the 14 steps. -/
def runH (hk : Hk) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS)
  | sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CMS TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← runH hk env snd sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← st hk 2 eN (liftS (pastL env.cod nex2 p region))
          let nex1 ← runH hk env snd sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← st hk 2 eN (liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region))
          let nex2 ← runH hk env snd sup q (CGoalL.next tel nexh.th) region
          let nex2 ← st hk 2 eN (liftS (pastL env.cod nex2 p region))
          let nex1 ← runH hk env snd sup p (CGoalL.next nexh.laz nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.done => fun _ => Option.none
  | sup, Nomm.n0 ax, goal, region => st hk 6 eN (liftS (runLC env sup (Nomm.n0 ax) goal region))
  | sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← st hk 13 e0 (medeLS th k laz)
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => st hk 6 eN (liftS (runLC env sup (Nomm.n1 k) g region))
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runH hk env snd sup p (CGoalL.next laz th) region else do
            let a ← st hk 1 (fun _ => entries laz) (collapseLazyAtomLS ⟨laz, th⟩)
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← st hk 0 (fun _ => entries laz) (liftS (forl r o))
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                runH hk env snd sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          runH hk env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          runH hk env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          runH hk env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          runH hk env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← st hk 1 (fun _ => entries laz) (collapseLazyAtomLS ⟨laz, th⟩)
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          runH hk env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done => do
            let (o0, o1) ← liftS doneBlocks
            liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
        | CGoalL.next laz th => do
            let a ← st hk 1 (fun _ => entries laz) (collapseLazyAtomLS ⟨laz, th⟩)
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← st hk 0 (fun _ => entries laz) (liftS (forl r o))
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS TM Nat)
      let nexq ← runH hk env snd sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← st hk 2 eN (liftS (pastL env.cod nexq p region))
      let nexp ← runH hk env snd sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      liftS (copyL nexp nexq.laz)
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          sixH hk env.cod snd (runH hk env snd sup p) (runH hk env snd sup q) (runH hk env snd sup r) p q r 3 laz th
            region
      | _ => do
          let nex1 ← runH hk env snd sup r goal region
          let nex0 ← runH hk env snd sup q goal region
          let (yes, nuh) ← st hk 10 (fun x => entries (mk Sure.bunt [((x.1, nex0.laz), (x.2, nex1.laz))] [])) (do
            let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
            let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
            pure (yes, nuh) : CMS TM (Nat × Nat))
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← runH hk env snd sup p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← st hk 11 entries (lazyShutS o lazy)
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← runH hk env snd (some p) q goal region
      runH hk env snd sup p nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← st hk 3 eN (liftS (simpleNextL goal))
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← st hk 2 eN (liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region))
      let nexDon ← runH hk env snd sup v (CGoalL.next don nexR.th) region
      let nexDon ← st hk 2 eN (liftS (pastL env.cod nexDon q region))
      let nexRec ← runH hk env snd sup q (CGoalL.next nexR.laz nexDon.th) region
      liftS (copyL nexRec nexDon.laz)
  | sup, Nomm.n2 p q info, goal, region =>
      callH hk env (runH hk env snd sup p) (runH hk env snd sup q) p q info sup goal region
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then runH hk env snd sup q goal region else do
      let nex ← st hk 3 eN (liftS (simpleNextL goal))
      let nex ← st hk 4 eN (liftS (pastIfL snd nex q region))
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← runH hk env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← st hk 5 eN (liftS (lazyBound nexFol region))
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← runH hk env snd sup q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← st hk 2 eN (liftS (pastL env.cod nexFol h region))
        let nexToke ← runH hk env snd sup h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        liftS (copyL nexToke nexFol.laz)
      else do
      let nex ← st hk 3 eN (liftS (simpleNextL goal))
      let nex ← st hk 4 eN (liftS (pastIfL snd nex q region))
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← runH hk env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← st hk 5 eN (liftS (lazyBound nexFol1 region))
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← runH hk env snd sup h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      liftS (copyL nexToke nexFol2.laz)
  | sup, Nomm.mean p b q body k, goal, region =>
      let konst := meanKonst env b k
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← st hk 3 eN (liftS (simpleNextL goal))
          let nex ← st hk 4 eN (liftS (pastIfL snd nex q region))
          let epil ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩)
          let nexFol1 ← runH hk env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← st hk 5 eN (liftS (lazyBound nexFol1 region))
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← runH hk env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← st hk 3 eN (liftS (simpleNextL goal))
      let (out, pro) ← st hk 12 e0 (kerfS nex)
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← runH hk env snd sup q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← st hk 2 eN (liftS (pastL env.cod nexPath p region))
      let nexRef ← runH hk env snd sup p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      liftS (copyL nexRef nexPath.laz)

/-! ## The tallies -/

/-- At a record: `none` when `runLCS2` does not return; else whether the hooked run returns the same jump. -/
def atRecH (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some x =>
      let y := runH (hkM mode) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0)
      some (y.isSome && (y.map (·.1.th)) == some x.1.th, RawStRunCheck.nsz d.nm.toNoun)

/-- Per set: `(records, records where runLCS2 returns, failures, the three smallest failing sizes)`. -/
def tallyH (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => atRecH mode (env g) snd g.d
  let bad := xs.filter fun x => !x.1
  (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

def allH (mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyH mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyH mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyH mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

-- the copy computes what `runLCS2` computes
#guard allH 0 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
-- every half at every step: NOTHING FAILS
#guard allH 1 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
-- not vacuous (scratch, all 14 steps, `100 + k` / `200 + k`, records per set):
--   forl 0/15/3 (with a soft entry 0/12/0), collapse 94/97/21 (14/42/7), past 257/171/55 (35/76/18),
--   simpleNext 228/167/52 (24/76/18), pastIf 66/89/29 (0/34/6), lazyBound 66/89/29 (0/43/12),
--   leaf 257/171/55 (35/76/18), fork 0/9/5 (0/0/0), forkSure 66/98/29 (0/31/7), sect 66/104/31 (0/58/12),
--   hopJoin 143/73/19 (14/15/3), lazyShut 0/9/5 (0/6/0), kerf 116/107/44 (4/31/12), mede 212/128/49 (32/76/18),
--   and `14` (`+sect`'s three re-pointed labels `EntOK`, asked by `allH 1` too) 66/104/31 (0/58/12)
#guard (allH 111).map (·.2.2.1) = [0, 9, 5]
#guard (allH 211).map (·.2.2.1) = [0, 6, 0]
-- track C9u: O51j's `HeadHop` with `HeadNext` (`headHopB`) after every hooked step: NOTHING FAILS (the records with a
-- soft entry are the non-vacuous ones, 35/76/18 at `past`, as above)
#guard allH 300 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]

end Formalization.SkaModel.Raw.SoftStStepCheck
