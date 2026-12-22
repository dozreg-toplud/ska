import checks.Mod.Decode
import lemmas.Run.Model.Ska.MemberSweep
import lemmas.Ska.SccLoopShapeData

/-! # Track MOD: the sweep compile (`+run-shape`, the collapses, `member` at `%must` and `%may`) against the dumps

The records `ShapeRec` of the sweeps (one per call of `member` in a sweep) are read into the model's types and the
model `sweepRes` / `memberSweep` of `lemmas/Run/Model/Ska/MemberSweep.lean` is compared with what the compiler
printed.  The decoder's text was `lemmas/Ska/SccLoopShapeCheck.lean` (behind the old chain). -/

namespace Formalization.SkaModel.Mod

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)

/-- A `laze` as the dumps print it, each set as the list `nrm (toList lok)`: `norm` for a dump with sorted sets,
`id` for a dump that lists a set in the order of `+rep:in`, which then compares the ORDER of every set too. -/
def lazeN (nrm : List Nat → List Nat) (l : Laze LS) : Noun :=
  C (C l.sure.ned.toNoun (listNat (nrm (HoonSet.toList l.sure.lok)))) (entsN l.ents)
where
  entsN : List (LazeEnt LS) → Noun
    | [] => A 0
    | e :: rest =>
      C (C (A e.o) (C (wayN e.way) (C e.sure.ned.toNoun (listNat (nrm (HoonSet.toList e.sure.lok)))))) (entsN rest)

/-- The code table of a case of the tables `cds`: `[bell nomm pure]`. -/
def codeOf (cds : List (String × List String)) (cs : String) : List (Noun × Nomm × Bool) :=
  tabOf (((cds.find? (·.1 == cs)).map (·.2)).getD [])

/-- A decoded sweep compile. -/
structure DecS where
  bell : Bell
  cape : Cape
  data : Noun
  nm : Nomm
  col : NeedOrd
  shape : NeedOrd
  sur : NeedOrd
  mem : List Ent
  out : List Ent
  was : Option NeedOrd
  fsur : NeedOrd
  prev : Option NeedOrd
  np : NeedOrd

def unitOrd (n : Noun) : Option (Option NeedOrd) :=
  match n with
  | Noun.cell (Noun.atom 0) p => (ordOf p).map some
  | Noun.atom 0 => some none
  | _ => none

def decodeS (r : ShapeRec) : Option DecS :=
  match nounOfStr r.less with
  | Noun.cell c d =>
    (bellOf (nounOfStr r.bell)).bind fun b =>
    (nommOf (nounOfStr r.nomm)).bind fun nm =>
    (ordOf (nounOfStr r.col)).bind fun col =>
    (ordOf (nounOfStr r.shape)).bind fun sh =>
    (ordOf (nounOfStr r.sur)).bind fun sur =>
    (r.mem.mapM entOf).bind fun mem =>
    (r.out.mapM entOf).bind fun out =>
    (unitOrd (nounOfStr r.was)).bind fun was =>
    (ordOf (nounOfStr r.fsur)).bind fun fsur =>
    (unitOrd (nounOfStr r.prev)).bind fun prev =>
    (ordOf (nounOfStr r.np)).map fun np =>
    ⟨b, capeOf c, d, nm, col, sh, sur, mem, out, was, fsur, prev, np⟩
  | _ => none

/-- The environment of a dumped sweep compile.  `need` and `sure`: the view of a member, the entry of an outside
callee (`+callee-need`, `+callee-sure`).  `jet`: the flag of the entry.  `pure`: the flag of the code table (what
`(~(got by code.long-ska) b)` gives), then of the entry.  `cod`: the nomm of the code table. -/
def senvOf (tab : List (Noun × Nomm × Bool)) (d : DecS) : ShapeEnv :=
  let all := d.mem ++ d.out
  { need := fun b => (look all b.toNoun).map (·.need)
    sure := fun b => ((look all b.toNoun).map (·.sure)).getD NeedOrd.none
    jet := fun b => ((look all b.toNoun).map (·.jet)).getD false
    pure := fun b => match tab.find? (·.1 == b.toNoun) with
      | some x => some x.2.2
      | none => (look all b.toNoun).map (·.pure)
    cod := fun b => (tab.find? (·.1 == b.toNoun)).map (·.2.1)
    konst := fun b => (konstTab tab b).map Option.isSome }

/-- **The compile of one function in a sweep against its record.**  `0`: every item agrees.  `1` the record does not
decode; `2` the bell's sock is not the record's `less`; `3` `sweepRes` is `none`; `4` the `laze` of `+run-shape`
(its sets through `nrm`); `5` `id-gen`; `6` `sofs`; `7` the collapsed shape (`+laze-collapse` at `%must`,
`+laze-may` at `%may`); `8` the shape (`+bake-need-ord`); `9` the raw `sur` (`+sure-of`); `10` `memberSweep` is
`none`; `11` `.sur` as put into `sure.cache`; `12` `moved`; `13` the need of the straight put into `map-local`;
`14` `chg`. -/
def sweepOk (nrm : List Nat → List Nat) (cds : List (String × List String)) (r : ShapeRec) : Nat :=
  match decodeS r with
  | none => 1
  | some d =>
    if d.bell.less != Sock.mk d.cape d.data then 2 else
    let senv := senvOf (codeOf cds r.cs) d
    match sweepRes senv r.must d.nm d.bell.less with
    | none => 3
    | some s =>
      if lazeN nrm s.l != nounOfStr r.l then 4 else
      if s.st.idg != r.idg then 5 else
      if norm (HoonSet.toList s.st.sofs) != r.sofs then 6 else
      if s.col != d.col then 7 else
      if s.shape != d.shape then 8 else
      if s.sur != d.sur then 9 else
      let topB := ((look d.mem d.bell.toNoun).map (·.need)).getD NeedOrd.none
      match memberSweep senv d.bell d.nm r.must r.keep d.was d.prev topB with
      | none => 10
      | some o =>
        if o.sur != d.fsur then 11 else
        if (o.sur != d.was.getD NeedOrd.none) != r.moved then 12 else
        if o.need != d.np then 13 else
        if o.chg != r.chg then 14 else 0

/-- The records that differ: `(index, case, code)`. -/
def diffsS (nrm : List Nat → List Nat) (cds : List (String × List String)) (recs : List ShapeRec) :
    List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, sweepOk nrm cds r)).filter fun x => x.2.2 != 0

end Formalization.SkaModel.Mod
