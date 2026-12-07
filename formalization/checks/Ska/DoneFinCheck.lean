import checks.Sweep
import checks.Ska.SccLoopHintSoftCheck
import checks.Ska.SureNormCheck

/-! # What the fields `run` (M2.2) and `ans` (M2.4) still ask, executed (track W8, TEST ONLY)

`Compiler.MemFinS2` (the field `LoopLeft.run`) and `Glue.OneAnsT` (the field `TableLeaves.ans`) ask
of the model's `%done` compile of a member: the run `runLCS2` from `gen0` answers, its jump passes
no argument (`nex.th.args = []`), and at the `ord` that the collapse (`shapeColT`, to its fixed
point) returns, `+need-ord-alloc-regs` answers and the finisher `finishLFCS2` answers, plainly
(`pes := ~`) and (`run` only) at the pessimized need `msgOrdKept new prev cape` where it differs
from `new` (the need of the bake of the allocated need).

Executed here at the 501 `%done` runs of `SureNormCheck.lean` (the registered corpus of
`SccLoopHintRegCheck.lean`, 257, and `SccLoopHintSoftCheck.lean`, 171 + 55 + 18), at their
environments (the dump's rings, `sof` per call), over the treaps (`TreapMap mugF`, `TreapMap.tap`,
as the statements are): `doneFin` = [the run answers, no argument, `shapeColT` answers,
`needOrdAllocRegs` answers, `finishLFCS2` at `~` answers, `finishLFCS2` at every pessimized need
tried answers].  The previous entries tried: the dumped one (`prev` of the record, where the
compiler had one), `[%none ~]` and `[%this ~]`.  The bell of the pessimized finish is the record's
sock with the formula `0` (no ring: a ring changes the op of the jump of `+coerce-soft`, not
whether it answers).

Result: NOTHING FAILS.  All six facts hold at all 501 `%done` runs, and the pessimized finish
answers at all 909 (record, previous entry) pairs where the kept join differs from the new need
(434, 338, 102, 35 in the four sets). -/

namespace Formalization.SkaModel.SccLoop.DoneFinCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- the previous entries the pessimized finish is tried at -/
def prevs (d : Dec) : List NeedOrd :=
  (match d.prev with | some p => [p] | Option.none => []) ++ [NeedOrd.none, NeedOrd.this]

/-- `finishLFCS2` over the treaps answers -/
def finAt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (d : Dec) (ord : NeedOrd)
    (pes : Option (Bell × NeedOrd)) : Bool :=
  (finishLFCS2 (S := LS) (Map := TreapMap mugF) env snd TreapMap.tap d.nm ord d.cape
    (fun n => bakeNeed n (Sock.mk d.cape d.data)) pes).isSome

/-- the facts `run` and `ans` ask at the `%done` run of a record -/
def doneFin (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TreapMap mugF) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [false]
    | some (nex, g1) =>
      match shapeColT nex.laz d.cape with
      | Option.none => [true, nex.th.args.isEmpty, false]
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | Option.none => [true, nex.th.args.isEmpty, true, false]
        | some (nedF, _) =>
          let new := needToOrd (bakeNeed nedF (Sock.mk d.cape d.data)).1
          let b : Bell := ⟨Sock.mk d.cape d.data, Noun.atom 0⟩
          [true, nex.th.args.isEmpty, true, true, finAt e snd d ord Option.none,
           (prevs d).all fun p =>
             let np := msgOrdKept new p d.cape
             np == new || finAt e snd d ord (some (b, np))]

def all6 : List Bool := [true, true, true, true, true, true]

/-- how many pessimized finishes a record runs (the kept join differs from the new need) -/
def pesN (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Nat :=
  match decode r with
  | Option.none => 0
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => 0
    | some (nex, g1) =>
      match (shapeColT nex.laz d.cape).bind fun ord => needOrdAllocRegs ord g1.g with
      | Option.none => 0
      | some (nedF, _) =>
        let new := needToOrd (bakeNeed nedF (Sock.mk d.cape d.data)).1
        ((prevs d).filter fun p => msgOrdKept new p d.cape != new).length

-- The full sweeps of the first three sets (21 s), and of `entSummary`, `emitSummary`, `reqSummary` below
-- (45 s), are in `tools/sweeps/DoneFinCheck.lean` (track T5, 2026-12-07; last run: all same).  Kept here:
-- every 8th record of each set (`Sweep.stride 8`).
#guard (Sweep.stride 8 HintRegCheck.regs).all fun g => doneFin (HintRegCheck.envG g) HintRegCheck.snd g.d == all6
#guard (Sweep.stride 8 HintSoftCheck.regs).all fun g => doneFin (HintSoftCheck.envG g) HintSoftCheck.snd g.d == all6
#guard (Sweep.stride 8 HintSoftCheck.regsM).all fun g => doneFin (HintSoftCheck.envM g) HintSoftCheck.sndM g.d == all6
#guard HintSoftCheck.regsO.all fun g => doneFin (HintSoftCheck.envO g) HintSoftCheck.sndO g.d == all6

-- the records counted (257, 171, 55, 18) and the pessimized finishes run
#guard (HintRegCheck.regs.length, HintSoftCheck.regs.length, HintSoftCheck.regsM.length,
  HintSoftCheck.regsO.length) = (257, 171, 55, 18)
#guard ((HintRegCheck.regs.map fun g => pesN (HintRegCheck.envG g) HintRegCheck.snd g.d).sum,
  (HintSoftCheck.regs.map fun g => pesN (HintSoftCheck.envG g) HintSoftCheck.snd g.d).sum,
  (HintSoftCheck.regsM.map fun g => pesN (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).sum,
  (HintSoftCheck.regsO.map fun g => pesN (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).sum) = (434, 338, 102, 35)

/-! ## What `+need-ord-alloc-regs` asks of the collapse's `ord` (track W8, aim 3)

`needOrdAllocRegs` crashes on a `%pair` AND on a `%both` of two `[%none ~]` halves (`OrdAlloc`,
`Ska/RunTotalRun.lean`), while `Canon` / `ordNormal` exclude only the `%pair`.  Executed: every sure
need of the `%done` run's lazy need has neither (`ordAllocB`, on `needToOrd` of it), and so does the
collapse's `ord`; and how many runs have a sure need with a `%both` at all (9 of the 501: the
check is not vacuous, but thin).  Result: no run fails. -/

/-- `OrdAlloc` as a `Bool` -/
def ordAllocB : NeedOrd → Bool
  | NeedOrd.pair p q => !(p == NeedOrd.none && q == NeedOrd.none) && ordAllocB p && ordAllocB q
  | NeedOrd.both p q => !(p == NeedOrd.none && q == NeedOrd.none) && ordAllocB p && ordAllocB q
  | _ => true

def hasBothB : NeedOrd → Bool
  | NeedOrd.pair p q => hasBothB p || hasBothB q
  | NeedOrd.both _ _ => true
  | _ => false

/-- [every sure need `ordAllocB`, the collapse's `ord` `ordAllocB`, some sure need has a `%both`] -/
def allocFacts (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [false]
    | some (nex, _) =>
      [SureNormCheck.lzAll (fun s => ordAllocB (needToOrd s.ned)) nex.laz,
       ((shapeColT nex.laz d.cape).map ordAllocB).getD false,
       !(SureNormCheck.lzAll (fun s => !hasBothB (needToOrd s.ned)) nex.laz)]

#guard ((HintRegCheck.regs.map fun g => allocFacts (HintRegCheck.envG g) HintRegCheck.snd g.d).filter (fun l => l.take 2 != [true, true])).length +
  ((HintSoftCheck.regs.map fun g => allocFacts (HintSoftCheck.envG g) HintSoftCheck.snd g.d).filter (fun l => l.take 2 != [true, true])).length +
  ((HintSoftCheck.regsM.map fun g => allocFacts (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).filter (fun l => l.take 2 != [true, true])).length +
  ((HintSoftCheck.regsO.map fun g => allocFacts (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).filter (fun l => l.take 2 != [true, true])).length = 0
#guard ((HintRegCheck.regs.map fun g => allocFacts (HintRegCheck.envG g) HintRegCheck.snd g.d).filter (fun l => l.getD 2 false)).length +
  ((HintSoftCheck.regs.map fun g => allocFacts (HintSoftCheck.envG g) HintSoftCheck.snd g.d).filter (fun l => l.getD 2 false)).length +
  ((HintSoftCheck.regsM.map fun g => allocFacts (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).filter (fun l => l.getD 2 false)).length +
  ((HintSoftCheck.regsO.map fun g => allocFacts (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).filter (fun l => l.getD 2 false)).length = 9

/-! ## `SoftHeads` after the run (track L1)

`runLCS2_ret` (`Ska/RunTotalSoft.lean`) asks and keeps `SoftHeads`: the head block of every entry of
`soft.gen` is there (the soft `%&` branch of `+crash-need` adds its `%imm` to it since the patch
`b5b14a3f`).  Executed on the state after the `%done` run of the 501 records: it holds at all of them,
over 163 entries at 139 records (not vacuous). -/

/-- [the run answers and every entry's head block is there after it], the number of entries -/
def headsAt (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Bool × Nat :=
  match decode r with
  | Option.none => (false, 0)
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => (false, 0)
    | some (_, g1) =>
      let es := TreapMap.rap g1.soft
      (es.all fun e => (HoonMap.get g1.g.blocks e.2.head).isSome, es.length)

/-- per set (257, 171, 55, 18 records): records, those where `SoftHeads` holds, entries, records with
an entry -/
def heads : List (Nat × Nat × Nat × Nat) :=
  [HintRegCheck.regs.map (fun g => headsAt (HintRegCheck.envG g) HintRegCheck.snd g.d),
   HintSoftCheck.regs.map (fun g => headsAt (HintSoftCheck.envG g) HintSoftCheck.snd g.d),
   HintSoftCheck.regsM.map (fun g => headsAt (HintSoftCheck.envM g) HintSoftCheck.sndM g.d),
   HintSoftCheck.regsO.map (fun g => headsAt (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)].map fun l =>
    (l.length, (l.filter (·.1)).length, (l.map (·.2)).sum, (l.filter (·.2 != 0)).length)

#guard heads == [(257, 257, 35, 35), (171, 171, 76, 76), (55, 55, 36, 18), (18, 18, 16, 10)]

/-! ## The asserts of `+soft-emit` at each soft entry (track W17, aim 1)

`+soft-done` answers where `softEmit` answers at every entry of the soft map in turn.  Its asserts,
read as facts of ONE entry `(o, s)` at a state `g` (`entFacts`, in this order): [0] the head block is
`[~ * %hop ~ *]` (`hopOf s.head true`), [1] the block `last` is `[~ ~ %hop ~ *]` (`hopOf s.last
false`, read only when there are tries), [2] `kin ≤ 2`, [3] at `%mean` `aux ≠ ~`, [4] at `%mean`
the block `plain` is `[~ * %hop ~ *]`, [5] at `%mean` the epilogue is `[~ * %hop *]`, [6] the cuts of
`req` answer (`softCutsM`: `?<  =(src r)`, the sock at an axis), [7] then `+soft-cons` answers,
[8] `softEmit` itself answers at `g` (alone, at that state).  Executed at the soft map and blocks
after the `%done` run (`g1`, `at1`) and where `+soft-done` starts (`g3`, after
`+need-ord-alloc-regs` and `+coerce-lazy`, `at3`), at every entry, with `req = ~` or not, and
whether the entry has tries.  Result: NOTHING FAILS, at both states, at all 163 entries of the 139
records with an entry (also at the entries with `req = ~` or no tries, where `softEmit` reads less). -/

/-- the asserts of `+soft-emit` at the entry `(o, s)` at `g`, then [`req ≠ ~`, tries ≠ ~, kin 0, 1, 2] -/
def entFacts (g : Comp.Gen (TreapMap mugF)) (o : Nat) (s : SoftCall) : List Bool :=
  let blk := fun x => HoonMap.get g.blocks x
  let hopNoArg := fun (b : Blob) => match b.fin with | Termin.hop t => t.args.isEmpty | _ => false
  let isHop := fun (b : Blob) => match b.fin with | Termin.hop _ => true | _ => false
  let cuts := softCutsM (Map := TreapMap mugF) (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) g
  let tries := match cuts with
    | some ((_, topsC), _) => !(softTriesP topsC).isEmpty
    | Option.none => false
  [(blk s.head).any (fun b => b.par.isEmpty && hopNoArg b),
   (blk s.last).any (fun b => b.par.isEmpty && b.body.isEmpty && hopNoArg b),
   decide (s.kin ≤ 2),
   s.kin != 2 || s.aux.isSome,
   s.kin != 2 || (blk s.plain).any (fun b => b.par.isEmpty && hopNoArg b),
   s.kin != 2 || (match s.aux with
     | some (a, _) => (blk a).any (fun b => b.par.isEmpty && isHop b)
     | Option.none => false),
   cuts.isSome,
   match cuts with
   | some ((_, topsC), g') =>
     ((softConsM (Map := TreapMap mugF) (topsC.map fun (q, r, _) => (q, r)).reverse s.ned 1 s.b.less) g').isSome
   | Option.none => false,
   (softEmit (Map := TreapMap mugF) o s g).isSome,
   !s.req.isEmpty, tries, s.kin == 0, s.kin == 1, s.kin == 2]

/-- the entry facts of every entry of the soft map of `st` -/
def entsAt (st : GenSf (TreapMap mugF)) : List (List Bool) :=
  (TreapMap.rap st.soft).map fun e => entFacts st.g e.1 e.2

/-- the facts `F` of the soft state after the `%done` run (`at3 = false`) or where `+soft-done` starts
(`true`) -/
def entsRec (F : GenSf (TreapMap mugF) → List (List Bool)) (at3 : Bool) (env : DoneRec → Dec → CallEnv)
    (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List (List Bool) :=
  match decode r with
  | Option.none => []
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => []
    | some (nex, g1) =>
      if !at3 then F g1 else
      match (shapeColT nex.laz d.cape).bind fun ord => needOrdAllocRegs ord g1.g with
      | Option.none => []
      | some (nedF, g2) =>
        match coerceLazyLS (S := LS) (Map := TreapMap mugF) nedF d.cape nex.th.there nex.laz ⟨g2, g1.soft⟩ with
        | Option.none => []
        | some (_, g3) => F g3

/-- the facts `F` at the 501 runs (`sl`: the records of each set taken, all by default; the guards below
keep `Sweep.stride 8`) -/
def entsAll (F : GenSf (TreapMap mugF) → List (List Bool)) (at3 : Bool)
    (sl : List HintRegData.RegRec → List HintRegData.RegRec := id) : List (List Bool) :=
  ((sl HintRegCheck.regs).map fun g => entsRec F at3 (HintRegCheck.envG g) HintRegCheck.snd g.d).flatten ++
  ((sl HintSoftCheck.regs).map fun g => entsRec F at3 (HintSoftCheck.envG g) HintSoftCheck.snd g.d).flatten ++
  ((sl HintSoftCheck.regsM).map fun g => entsRec F at3 (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).flatten ++
  ((sl HintSoftCheck.regsO).map fun g => entsRec F at3 (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).flatten

/-- [entries, with `req ≠ ~`, with tries, of kin 0, 1, 2], then per fact [0..8]: the entries where it FAILS, among all
entries, and among those with `req ≠ ~` (and, for [1], with tries) -/
def entSummary (at3 : Bool) (sl : List HintRegData.RegRec → List HintRegData.RegRec := id) : List Nat × List (Nat × Nat) :=
  let es := entsAll entsAt at3 sl
  let rq := es.filter (·.getD 9 false)
  let tr := es.filter (·.getD 10 false)
  ([es.length, rq.length, tr.length, (es.filter (·.getD 11 false)).length, (es.filter (·.getD 12 false)).length,
    (es.filter (·.getD 13 false)).length],
   (List.range 9).map fun i =>
     ((es.filter fun l => !(l.getD i false)).length,
      ((if i = 1 then tr else rq).filter fun l => !(l.getD i false)).length))

-- after the run: 163 entries (127 with `req ≠ ~`, 74 with tries; kin 0, 1, 2: 65, 89, 9); nothing fails
#guard entSummary false (Sweep.stride 8) == ([28, 22, 19, 14, 13, 1], (List.range 9).map fun _ => (0, 0))
-- where `+soft-done` starts: 163 entries (161 with `req ≠ ~`: `+coerce-lazy` asks more); nothing fails
#guard entSummary true (Sweep.stride 8) == ([28, 27, 19, 14, 13, 1], (List.range 9).map fun _ => (0, 0))

/-! ## The fields of `Comp.SoftEmitOK` and `Comp.SoftDisj` (track W17, aim 3)

`Comp.softDone_some` (`Ska/RunTotalEmit.lean`) proves that `+soft-done` answers from `SoftEmitOK` at every
entry and `SoftDisj` between the entries.  Executed field by field (`emitB`, in the order of the
structure: drop, key, head, last, kin, out, plain, epil with `a ∉ {plain, head, last}`, less, req,
and of `cut` its tries at the state itself), and `SoftDisj` at every pair of different entries of a
record (`disjB`).  Result: nothing fails, after the run and where `+soft-done` starts. -/

/-- the registers of a need -/
def regsB : Need → List Nat
  | Need.none => []
  | Need.this r => [r]
  | Need.pair h t => regsB h ++ regsB t
  | Need.both r h t => r :: (regsB h ++ regsB t)

/-- the labels `+soft-emit` writes for an entry (`SoftLab`) -/
def labsB (s : SoftCall) : List Nat :=
  [s.head, s.last, s.plain] ++ (match s.aux with | some (a, _) => [a] | Option.none => [])

/-- the fields of `SoftEmitOK` at the entry `(o, s)` at `g` -/
def emitB (g : Comp.Gen (TreapMap mugF)) (o : Nat) (s : SoftCall) : List Bool :=
  let blk := fun x => HoonMap.get g.blocks x
  let hopNoArg := fun (b : Blob) => match b.fin with | Termin.hop t => t.args.isEmpty | _ => false
  let isHop := fun (b : Blob) => match b.fin with | Termin.hop _ => true | _ => false
  [!g.drop,
   (blk o).isSome,
   decide (s.head < g.bo) && (blk s.head).any (fun b => b.par.isEmpty && hopNoArg b),
   decide (s.last < g.bo) && (blk s.last).any (fun b => b.par.isEmpty && b.body.isEmpty && hopNoArg b),
   decide (s.kin ≤ 2),
   s.kin != 0 || (blk s.out).isSome,
   s.kin != 2 || (decide (s.plain < g.bo) && (blk s.plain).any (fun b => b.par.isEmpty && hopNoArg b)),
   s.kin != 2 || (match s.aux with
     | some (a, _) => decide (a < g.bo) && a != s.plain && a != s.head && a != s.last &&
         (blk a).any (fun b => b.par.isEmpty && isHop b)
     | Option.none => false),
   (match s.b.less with | Sock.void => false | _ => true),
   s.req.all (fun p => decide (p.1 < g.re) && (regsB p.2).all (· < g.re)),
   match softCutsM (Map := TreapMap mugF) (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) g with
   | some ((_, topsC), g') => (softTriesP topsC).all fun t =>
       ordAllocB (needToOrd t.2.2) && decide (t.2.1 < g'.re) && (regsB t.2.2).all (· < g'.re)
   | Option.none => false]

/-- `SoftDisj` at every pair of different entries -/
def disjB (st : GenSf (TreapMap mugF)) : Bool :=
  let es := TreapMap.rap st.soft
  es.all fun p => es.all fun q => p.1 == q.1 || (labsB p.2).all fun x => !(labsB q.2).contains x

/-- per field of `SoftEmitOK`, the entries where it fails; then the records where `SoftDisj` fails -/
def emitSummary (at3 : Bool) (sl : List HintRegData.RegRec → List HintRegData.RegRec := id) : List Nat × Nat :=
  let es := entsAll (fun st => (TreapMap.rap st.soft).map fun e => emitB st.g e.1 e.2) at3 sl
  ((List.range 11).map fun i => (es.filter fun l => !(l.getD i false)).length,
   ((entsAll (fun st => [[disjB st]]) at3 sl).filter fun l => !(l.getD 0 false)).length)

#guard emitSummary false (Sweep.stride 8) == ((List.range 11).map fun _ => 0, 0)
#guard emitSummary true (Sweep.stride 8) == ((List.range 11).map fun _ => 0, 0)

/-! ## The facts of `req` that `CutOK` reads (track W22, `Comp.ReqCut`)

`Comp.cutOK_of` (`Ska/RunTotalEmit.lean`) proves `CutOK` of an entry from its sock (not void) and
`ReqCut`: at every requirement `(src, ned)`, `src` is not the top register of `ned` (`TopNe`) and
`+need-ord-alloc-regs` takes `ned` (`OrdAlloc (needToOrd ned)`).  Executed at every requirement of
every entry, with the stronger fact that `src` is no register of `ned` at all.  Result: nothing fails,
at the 138 requirements after the run and at the 443 where `+soft-done` starts. -/

/-- `TopNe src ned` -/
def topNeB (src : Nat) : Need → Bool
  | Need.this r => src != r
  | Need.both r _ _ => src != r
  | _ => true

/-- per requirement of the entry: [`TopNe`, `OrdAlloc`, `src` no register of `ned`] -/
def reqB (s : SoftCall) : List (List Bool) :=
  s.req.map fun p => [topNeB p.1 p.2, ordAllocB (needToOrd p.2), !(regsB p.2).contains p.1]

/-- the requirements, and per fact the requirements where it fails -/
def reqSummary (at3 : Bool) (sl : List HintRegData.RegRec → List HintRegData.RegRec := id) : Nat × List Nat :=
  let es := entsAll (fun st => ((TreapMap.rap st.soft).map fun e => reqB e.2).flatten) at3 sl
  (es.length, (List.range 3).map fun i => (es.filter fun l => !(l.getD i false)).length)

#guard reqSummary false (Sweep.stride 8) == (23, [0, 0, 0])
#guard reqSummary true (Sweep.stride 8) == (73, [0, 0, 0])

end Formalization.SkaModel.SccLoop.DoneFinCheck
