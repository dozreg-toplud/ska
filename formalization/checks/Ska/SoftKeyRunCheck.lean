import checks.Ska.CoerceSoftVCheck

/-! # The key clause of the soft map, EXECUTED at every sub-run of `runLCS2` (track C9d, TEST ONLY)

`DI` (`lemmas/Ska/DownParVRun.lean`) carries the key clause `SoftKey`: the head of every soft entry
reaches its key (`RFrom`).  Here it is asked of every sub-run of the run, before and after, on the
registered corpus of `RawStGenCheck.lean` (the three sets: 257, 171, 55).  `runK` is the text of
`runW` (`RawStRunCheck.lean`, the text of `runLCS2` with every recursive call wrapped) with the
wrapper `WK`; its clauses (a bit mask):
* `1`: the key clause (`RFrom` from the head to the key), before and after every sub-run;
* `2`: the weaker form "the head is the key or its block hops to the key", before and after;
* `4`: at `%6` on a `%next` goal (where `+fork` may fork the goal's tree), no soft head is an entry
  label of the goal's tree.
`allK 0` is the guard that the copy computes what `runLCS2` computes. -/

namespace Formalization.SkaModel.Raw.SoftKeyRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB)
open Formalization.SkaModel.Raw.CoerceSoftVCheck (reachL)
open Lazy

/-- The key clause: every soft entry's head reaches its key. -/
def keyB (s : GenSf TM) : Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap s.g.blocks)
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (k, c) => (reachL a c.head).contains k

/-- The weaker form: the head is the key, or its block hops to the key. -/
def weakB (s : GenSf TM) : Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap s.g.blocks)
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (k, c) => c.head == k ||
    match getB a c.head with
    | some b => match b.fin with
      | Termin.hop t => t.there == k
      | _ => false
    | Option.none => false

/-- No soft head is an entry label of `laz`. -/
def headEntB (s : GenSf TM) (laz : Lazy LS) : Bool :=
  let E := (entries laz).map (·.1)
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (_, c) => !(E.contains c.head)

def nsz : Noun → Nat
  | Noun.atom _ => 1
  | Noun.cell a b => nsz a + nsz b + 1

def WK (mode : Nat) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) : CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    if mode &&& 1 != 0 && !(keyB s) then Option.none else
    if mode &&& 2 != 0 && !(weakB s) then Option.none else
    if mode &&& 16 != 0 && !(Formalization.Compiler.TreapMap.tap s.soft).isEmpty then Option.none else
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') =>
      if mode &&& 1 != 0 && !(keyB s') then Option.none else
      if mode &&& 2 != 0 && !(weakB s') then Option.none else
      some (nex, s')

def runK (mode : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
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
          let nex2 ← WK mode (runK mode env snd sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← WK mode (runK mode env snd sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← WK mode (runK mode env snd sup q) (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← WK mode (runK mode env snd sup p) (CGoalL.next nexh.laz nex2.th) region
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
          if noneEquivalentL laz then WK mode (runK mode env snd sup p) (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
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
      let nexq ← WK mode (runK mode env snd sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      liftS (copyL nexp nexq.laz)
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => fun s => if mode &&& 4 != 0 && !(headEntB s laz) then Option.none else
          if mode &&& 8 != 0 && !(Formalization.Compiler.TreapMap.tap s.soft).isEmpty && !(entries laz).isEmpty then
            Option.none else
          sixNextLCS env.cod snd (WK mode (runK mode env snd sup p)) (WK mode (runK mode env snd sup q))
          (WK mode (runK mode env snd sup r)) p q r 3 laz th region s
      | _ => do
          let nex1 ← WK mode (runK mode env snd sup r) goal region
          let nex0 ← WK mode (runK mode env snd sup q) goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← WK mode (runK mode env snd sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← lazyShutS o lazy
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← WK mode (runK mode env snd (some p) q) goal region
      WK mode (runK mode env snd sup p) nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← WK mode (runK mode env snd sup v) (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← WK mode (runK mode env snd sup q) (CGoalL.next nexR.laz nexDon.th) region
      liftS (copyL nexRec nexDon.laz)
  | sup, Nomm.n2 p q info, goal, region =>
      callLS env (WK mode (runK mode env snd sup p)) (WK mode (runK mode env snd sup q)) p q info sup goal region
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then WK mode (runK mode env snd sup q) goal region else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← WK mode (runK mode env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← WK mode (runK mode env snd sup q) goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← WK mode (runK mode env snd sup h) (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        liftS (copyL nexToke nexFol.laz)
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← WK mode (runK mode env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← WK mode (runK mode env snd sup h) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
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
          let nexFol1 ← WK mode (runK mode env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← WK mode (runK mode env snd sup p) (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← WK mode (runK mode env snd sup q) (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← WK mode (runK mode env snd sup p) (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      liftS (copyL nexRef nexPath.laz)


/-- At a record: `none` when the run does not return; else whether the wrapped run returns. -/
def atRecK (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some x =>
      let y := WK mode (runK mode e snd Option.none d.nm) CGoalL.done [] (GenSf.ofGen gen0)
      some (y.isSome && (y.map (·.1.th)) == some x.1.th, nsz d.nm.toNoun)

/-- Per set: records, runs that return, runs whose wrapped run fails, the smallest failing sizes. -/
def tallyK (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => atRecK mode (env g) snd g.d
  let bad := xs.filter fun x => !x.1
  (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

def allK (mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyK mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyK mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyK mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

#guard allK 0 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allK 1 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allK 2 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
#guard allK 4 = [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]
-- not vacuous: the records with a sub-run that starts with a soft entry (`16`), and with a `%6` on a
-- `%next` goal whose tree has entries while the soft map has one (`8`)
#guard allK 16 = [(257, 257, 35, [153, 153, 153]), (171, 171, 76, [425, 425, 425]), (55, 55, 18, [877, 893, 913])]
#guard allK 8 = [(257, 257, 0, []), (171, 171, 28, [1247, 1247, 1279]), (55, 55, 7, [1319, 1319, 1335])]
-- the clauses can fail: a soft entry whose head neither is nor reaches its key
def scAt (h : Nat) : SoftCall := ⟨0, ⟨Sock.void, Noun.atom 0⟩, Option.none, Need.none, NeedOrd.none, h, h, h, 0, 0, Option.none, []⟩
def gBad : Comp.Gen TM := { (gen0 : Comp.Gen TM) with bo := 4, blocks := tmOf [(1, ⟨[], [], Termin.don 5⟩), (2, ⟨[], [], Termin.hop (jmp0 1)⟩)] }
def sBad : GenSf TM := ⟨gBad, HoonMap.put HoonMap.empty 2 (scAt 1)⟩
def sGood : GenSf TM := ⟨sBad.g, HoonMap.put HoonMap.empty 1 (scAt 2)⟩
#guard (keyB sBad, weakB sBad, keyB sGood, weakB sGood) = (false, false, true, true)

end Formalization.SkaModel.Raw.SoftKeyRunCheck
