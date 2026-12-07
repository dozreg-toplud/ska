import checks.Ska.RawStRunCheck
import checks.Ska.MeanForkCheck

/-! # `SoftEmitAsk`'s two facts as a RUN invariant, executed at every sub-run (track W28j, TEST ONLY)

W28i left `SoftEmitAsk` as two facts of the state where `+soft-done` starts, per `%mean` entry with a
`req`: `MeanParFree` (no block parameter is the ROOT of the entry's need or a source of its `req`) and
`MeanReqFree`.  The candidate run invariant tested here reads the STATE alone (no lazy in flight): per
`%mean` entry with a `req`,
* (bit 4) its root register is in a need of its own `req` (not as the source: `reqRegsC`) or the
  destination of an op of some block (`+split`'s `con` at the bond, `+coerce-lazy`'s `mov`);
* (bit 8) every source of its `req` is the destination of an op (`+crash-need`'s `imm`), a key of
  `cond` (a proxy, `+kern` below the top), or (at the finish) a register of the final need.
With `DefUniq` and the potential `GXD keyDK (reqPot ++ flattenNeed nedFinal)` where `+soft-done`
starts (`du_coerced`), each of these is no parameter: a register is defined at most once, and a
register of `reqPot`, of the final need or a key of `cond` is not defined.  So no clause about the
lazies in flight (W28i 7.2's "no forked lazy has the root of an entry whose key is still in flight")
is needed.  Bits 1, 2 are the two halves of `MeanParFree` themselves, 16 is `MeanReqFree`.

`runC chk` is the text of `runLCS2` with every recursive call wrapped by `WC chk`, which fails
(`none`) when `chk` fails on the state before or after the sub-run: the copy `runW` of
`RawStRunCheck.lean` (`sed`-made) at a check function instead of a mode mask.  The state where
`+soft-done` starts is checked with the final need's registers (`fin`).  Each tally first asks that the
wrapped run returns the jump `runLCS2` returns (a stale copy fails the guard).

**Result**: on `MeanForkCheck`'s witnesses (396 runs, 1188 finishes, 942 `%mean` entries with a `req`
where `+soft-done` starts) and on the registered corpus (483 compiles), the five clauses and `SrcOut`
hold before and after EVERY sub-run and where `+soft-done` starts.  Each disjunct of the root clause
alone fails; the sources are in fact always proxies or final-need registers.  The TREE clause the
goal-stack proof needs (`treeB`: at every entry of the goal's / result's tree whose label is a `%mean`
entry's key, the root is a register of that lazy's sure need or an op's destination) holds too.
`lemmas/Ska/MeanSafeOf.lean` turns the state facts into `SoftEmitAsk` (`softEmitAsk_of_tie`).  About
55 s. -/

namespace Formalization.SkaModel.Raw.MeanRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Lazy

/-- The tree of a goal. -/
def treeG : CGoalL LS → Option (Lazy LS)
  | CGoalL.next laz _ => some laz
  | _ => Option.none

/-- The wrapper: `chk` on the goal's tree and the state before, on the result's tree and the state
after a sub-run. -/
def WC (chk : Option (Lazy LS) → GenSf TM → Bool) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) :
    CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    if !(chk (treeG goal) s) then Option.none else
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') => if !(chk (some nex.laz) s') then Option.none else some (nex, s')

def runC (chk : Option (Lazy LS) → GenSf TM → Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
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
          let nex2 ← WC chk (runC chk env snd sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← WC chk (runC chk env snd sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← WC chk (runC chk env snd sup q) (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← WC chk (runC chk env snd sup p) (CGoalL.next nexh.laz nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.done => fun _ => Option.none
  | sup, Nomm.n0 ax, goal, region => liftS (runLC env sup (Nomm.n0 ax) goal region)
  | sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env sup (Nomm.n1 k) g region)
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then WC chk (runC chk env snd sup p) (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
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
      let nexq ← WC chk (runC chk env snd sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      liftS (copyL nexp nexq.laz)
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLCS env.cod snd (WC chk (runC chk env snd sup p)) (WC chk (runC chk env snd sup q))
          (WC chk (runC chk env snd sup r)) p q r 3 laz th region
      | _ => do
          let nex1 ← WC chk (runC chk env snd sup r) goal region
          let nex0 ← WC chk (runC chk env snd sup q) goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← WC chk (runC chk env snd sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← lazyShutS o lazy
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← WC chk (runC chk env snd (some p) q) goal region
      WC chk (runC chk env snd sup p) nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← WC chk (runC chk env snd sup v) (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← WC chk (runC chk env snd sup q) (CGoalL.next nexR.laz nexDon.th) region
      liftS (copyL nexRec nexDon.laz)
  | sup, Nomm.n2 p q info, goal, region =>
      callLS env (WC chk (runC chk env snd sup p)) (WC chk (runC chk env snd sup q)) p q info sup goal region
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then WC chk (runC chk env snd sup q) goal region else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← WC chk (runC chk env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← WC chk (runC chk env snd sup q) goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← WC chk (runC chk env snd sup h) (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        liftS (copyL nexToke nexFol.laz)
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← WC chk (runC chk env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← WC chk (runC chk env snd sup h) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      liftS (copyL nexToke nexFol2.laz)
  | sup, Nomm.mean p b q body k, goal, region =>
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
          let nexFol1 ← WC chk (runC chk env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← WC chk (runC chk env snd sup p) (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← WC chk (runC chk env snd sup q) (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← WC chk (runC chk env snd sup p) (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      liftS (copyL nexRef nexPath.laz)

/-! ## The clauses -/

def tapT {ν : Type} (m : TM ν) : List (Nat × ν) := Formalization.Compiler.TreapMap.tap m
def parsT (g : Comp.Gen TM) : List Nat := (tapT g.blocks).flatMap fun (_, b) => b.par
def opsT (g : Comp.Gen TM) : List Nat := (tapT g.blocks).flatMap fun (_, b) => b.body.filterMap Opt.aliasDst
def keysT (g : Comp.Gen TM) : List Nat := (tapT g.cond).map (·.1)
def srcs (c : SoftCall) : List Nat := c.req.map (·.1)
/-- The registers of the needs of `req`, each but its source (`reqRegsC`). -/
def reqR (c : SoftCall) : List Nat := c.req.flatMap fun p => (flattenNeed p.2).filter (· != p.1)

/-- The clauses of `mode` at every `%mean` entry with a `req` (`fin`: the final need's registers at
the finish, `[]` in the run): `1` root no parameter, `2` sources no parameter, `4` root in its own
`req` or an op's destination, `8` sources op destinations, keys of `cond` or in `fin`, `16`
`MeanReqFree`; at every entry: `512` no source of a `req` is a register of its own need (`SrcOut`).
Diagnostics, each one disjunct alone: `32` root in its own `req`, `64` root an op's destination,
`128` sources op destinations, `256` sources keys of `cond` or in `fin`. -/
def chkB (mode : Nat) (fin : List Nat) (s : GenSf TM) : Bool :=
  (mode &&& 512 == 0 || (tapT s.soft).all fun (_, c) => c.req.all fun q => !(flattenNeed q.2).contains q.1) &&
  let es := (tapT s.soft).filter fun (_, c) => c.kin == 2 && !c.req.isEmpty
  if es.isEmpty then true else
  let ps := parsT s.g
  let os := opsT s.g
  let ks := keysT s.g
  es.all fun (_, c) =>
    let R := MeanForkCheck.rootOf c.ned
    (mode &&& 1 == 0 || R.all (!ps.contains ·)) &&
    (mode &&& 2 == 0 || (srcs c).all (!ps.contains ·)) &&
    (mode &&& 4 == 0 || R.all fun r => (reqR c).contains r || os.contains r) &&
    (mode &&& 8 == 0 || (srcs c).all fun r => os.contains r || ks.contains r || fin.contains r) &&
    (mode &&& 16 == 0 || (tapT s.soft).all fun (_, c') => c'.head == c.head ||
      c'.req.all fun p => (flattenNeed p.2).all fun y => !R.contains y && !(srcs c).contains y) &&
    (mode &&& 32 == 0 || R.all fun r => (reqR c).contains r) &&
    (mode &&& 64 == 0 || R.all fun r => os.contains r) &&
    (mode &&& 128 == 0 || (srcs c).all fun r => os.contains r) &&
    (mode &&& 256 == 0 || (srcs c).all fun r => ks.contains r || fin.contains r)

/-- The tree clauses of `mode` at every entry of the tree (a bond or a fork kid) whose label is a
`%mean` entry's key: `1024` the root of the entry's need is a register of the sure need of the entry's
lazy, or an op's destination, or in the entry's own `req`; `2048` the same without the last; `4096`
(diagnostic, to see the clauses are not vacuous) no such entry at all. -/
def treeB (mode : Nat) (t : Option (Lazy LS)) (s : GenSf TM) : Bool :=
  if mode &&& 7168 == 0 then true else
  match t with
  | Option.none => true
  | some laz =>
    let os := opsT s.g
    (entries laz).all fun (k, l) => match HoonMap.get s.soft k with
      | some c => c.kin != 2 || (mode &&& 4096 == 0 && (MeanForkCheck.rootOf c.ned).all fun r =>
          (mode &&& 1024 == 0 || (flattenNeed l.sure.ned).contains r || os.contains r || (reqR c).contains r) &&
          (mode &&& 2048 == 0 || (flattenNeed l.sure.ned).contains r || os.contains r))
      | Option.none => true

/-- The state and tree clauses. -/
def chkT (mode : Nat) (fin : List Nat) (t : Option (Lazy LS)) (s : GenSf TM) : Bool :=
  chkB mode fin s && treeB mode t s

/-- The number of `%mean` entries with a `req` (to see the test is not vacuous). -/
def nReq (s : GenSf TM) : Nat := ((tapT s.soft).filter fun (_, c) => c.kin == 2 && !c.req.isEmpty).length

/-! ## `MeanForkCheck`'s witnesses -/

/-- At a witness: `none` when the run does not return; else whether the wrapped run returns, and per
final need whether the clauses hold where `+soft-done` starts, and the entries with a `req` there. -/
def atWit (mode : Nat) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Bool × List (Bool × Nat)) :=
  match runLCS2 (S := LS) (Map := TM) MeanForkCheck.envF snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) with
  | Option.none => Option.none
  | some (nex, g1) =>
    let w := WC (chkT mode []) (runC (chkT mode []) MeanForkCheck.envF snd Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)
    let fins := MeanForkCheck.ords.map fun ord =>
      if nex.th.args ≠ [] then (true, 0) else
      match (needOrdAllocRegs ord : CM TM Need) g1.g with
      | Option.none => (true, 0)
      | some (nedFinal, g2) =>
        match coerceLazyLS nedFinal Cape.no nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf TM) with
        | Option.none => (true, 0)
        | some (_, g3) => if g3.g.drop then (true, 0) else (chkB mode (flattenNeed nedFinal) g3, nReq g3)
    some (w.isSome && (w.map (·.1.th)) == some nex.th, fins)

/-- Runs; wrapped runs that fail; finishes; finishes that fail; `%mean` entries with a `req` there. -/
def tallyWit (mode : Nat) (snd : Nomm → NeedOrd → Bool) : List Nat :=
  let xs := MeanForkCheck.enumF.filterMap (atWit mode snd)
  let fs := xs.flatMap (·.2)
  [xs.length, (xs.filter (!·.1)).length, fs.length, (fs.filter (!·.1)).length, (fs.map (·.2)).sum]

/-! ## The registered corpus -/

/-- At a record: as `atWit`, at the record's final need, cape and `pes = ~`. -/
def atRecC (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some (nex, g1) =>
      let w := WC (chkT mode []) (runC (chkT mode []) e snd Option.none d.nm) CGoalL.done [] (GenSf.ofGen gen0)
      let fin : Bool × Nat := if nex.th.args ≠ [] then (true, 0) else
        match (needOrdAllocRegs d.ord : CM TM Need) g1.g with
        | Option.none => (true, 0)
        | some (nedFinal, g2) =>
          match coerceLazyLS nedFinal d.cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf TM) with
          | Option.none => (true, 0)
          | some (_, g3) => if g3.g.drop then (true, 0) else (chkB mode (flattenNeed nedFinal) g3, nReq g3)
      some (w.isSome && (w.map (·.1.th)) == some nex.th, fin)

/-- Per set: records, runs that return, wrapped runs that fail, finishes that fail, `%mean` entries
with a `req` where `+soft-done` starts. -/
def tallyC (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    List Nat :=
  let xs := rs.filterMap fun g => atRecC mode (env g) snd g.d
  [rs.length, xs.length, (xs.filter (!·.1)).length, (xs.filter (!·.2.1)).length, (xs.map (·.2.2)).sum]

def allC (mode : Nat) : List (List Nat) :=
  [tallyC mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyC mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyC mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

-- THE CHECK (witnesses): the five clauses, `SrcOut` and the tree clause (2048, below) hold before and
-- after every sub-run and where `+soft-done` starts (396 runs, 1188 finishes, 942 `%mean` entries with a `req` there)
#guard tallyWit 2591 MeanForkCheck.sndS = [396, 0, 1188, 0, 942]
#guard tallyWit 2591 MeanForkCheck.sndN = [396, 0, 1188, 0, 942]
-- each disjunct of clause 4 alone fails (the root asked: 144 / 168 runs, 622 finishes; the root
-- defined by an op: 80 runs, 272 finishes); of clause 8, the sources as op destinations alone fail,
-- as keys of `cond` or final registers alone they hold
#guard tallyWit 32 MeanForkCheck.sndS = [396, 144, 1188, 622, 942]
#guard tallyWit 32 MeanForkCheck.sndN = [396, 168, 1188, 622, 942]
#guard tallyWit 64 MeanForkCheck.sndS = [396, 80, 1188, 272, 942]
#guard tallyWit 128 MeanForkCheck.sndS = [396, 224, 1188, 870, 942]
#guard tallyWit 256 MeanForkCheck.sndS = [396, 0, 1188, 0, 942]
-- THE TREE CLAUSE (for the goal-stack invariant, asked above with mode 2591 = 543 + 2048): at every
-- entry of the goal's tree before and of the result's tree after every sub-run whose label is a `%mean`
-- entry's key, the root of the entry's need is a register of that lazy's sure need or an op's
-- destination; such entries are met (4096 fails at some runs)
#guard (tallyWit 4096 MeanForkCheck.sndS).getD 1 0 > 0
-- THE CHECK (the registered corpus, state and tree clauses): nothing fails (8 `%mean` entries with a
-- `req` where `+soft-done` starts)
#guard allC 2591 = [[257, 257, 0, 0, 5], [171, 171, 0, 0, 0], [55, 55, 0, 0, 3]]

end Formalization.SkaModel.Raw.MeanRunCheck
