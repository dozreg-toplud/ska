import lemmas.Ska.RawInvCheckX
import lemmas.Ska.OptAliasPlain
import lemmas.Compiler.OptLinkTotalInv
import checks.Ska.OptRingCheck
import checks.Ska.RawInvRegData

/-!
# The raw invariant of the optimizer's totality, EXECUTED on real straights (track O3, TEST ONLY)

`Compiler.optTotal_of_inv` gives `OptTotal s` (the pill's `+optimize` returns on `s`, as the
model's) from the raw invariant `StInv ρ L s.blocks ∧ Opt.DInvR s.blocks ∧ ReadsIn s.nargs s.blocks`.
Here each clause of it is evaluated on EVERY raw straight (before `+optimize`) the compiler holds
at the end of the registered corpus: the entries of `mono.cache` and `nary.cache` after the last
poke (`tools/hoon/rawinvdump.hoon`, data `RawInvRegData.lean`, MANIFEST row `rawinvregdata`).
`+optimize` runs on the way out of `+poke`, so the caches hold the raw forms.

The clauses, in the order of the lists below:

| # | clause | of | the twin |
|---|---|---|---|
| 0 | `RkDown ρ` for some `ρ` (`StInv.rank`), which is `Opt.Acyclic` (in `DInv`) | all blocks | `acyclicB` (Kahn) |
| 1 | `Closed` | all blocks | `closedB` |
| 2 | `ArityOK` | all blocks | `arityB` |
| 3 | a block `0` (`StInv.zero`) | | `zeroB` |
| 4 | `TwoNA` | all blocks | `twoNAB` |
| 5 | `ParNodup` (`BlkInv`) | all blocks | `parNodupB` |
| 6 | `PassOK` (`BlkInv`) | all blocks | `passOKB` |
| 7 | `DownPar` | all blocks | `downParB` (a search from every jump with arguments) |
| 8 | `∃ K, TrimBr bl K` | reachable blocks | `trimBrB` (the stacks, propagated from block `0`) |
| 9 | `DefFirst` | paths from `0` | `defFirstB` (the registers defined on EVERY path to a block) |
| 10 | `NoLti` | all blocks | `noLtiB` |
| 11 | `DefOnceR` | reachable blocks | `defOnceRB` |
| 12 | `ReadsIn nargs` | reachable blocks | `readsInB` |

`StInv.keys` (a list of the keys) holds of every finite map.  The twins here are new (the twins
of `Ska/RawInvCheck.lean`, `RawInvCheckX.lean` enumerate paths and do not end on a straight of
300 blocks); `agree` compares them with those on every straight of at most 8 blocks.

The classes: `mono` (whole-subject), `nary`, `hint` (a hint op or a `%spy`), `ring` (a ring op),
`soft` (the compile has a soft call, with a request or not: `soft.gen` is not empty at the head of
`finish`; the field `softreq` counts the requests there, before `+soft-done`, and is not used),
`pess` (a pessimized finish, which ends in `+coerce-soft`), `opt` (the pill's `+optimize` RETURNS on the straight, under `mule`: all).

**Result** (the guards at the end; report `track-O3.md` of 2026-12-05): eleven clauses hold on all
1,076 straights.  `∃ K, TrimBr` FAILS on 12 (the bracket of a soft `%mean`: `%hmp` / `%hme` on one side
of a run-time flag, `%hdp %mean r` / `%hde %mean r'` on the other, `r'` the parameter of the join) and
`ReadsIn` FAILS on 20 (a block with no op, behind the re-test of a `%6` whose crashing side is a
`%bom`, passes a register that nothing defines).  The pill's `+optimize` returns on all 31, and the
model's on the 13 of them executed here: the invariant of `optTotal_of_inv` is too strong for real
code, at these two clauses.
-/

namespace Formalization
namespace SkaModel
namespace RawInvRegCheck

open Nock Compiler Compiler.OptDec Opt Comp

/-! ## The blocks as an array by label -/

abbrev Blk := Array (Option Blob)

/-- The array of the blocks, long enough for every label and every jump target. -/
def mkBlk (l : List (Nat × Blob)) : Blk :=
  let n := l.foldl (fun m p => (getJmps p.2.fin).foldl (fun m j => max m (j.there + 1)) (max m (p.1 + 1))) 1
  l.foldl (fun a p => a.setIfInBounds p.1 (some p.2)) (Array.replicate n none)

def getB (a : Blk) (o : Nat) : Option Blob := (a[o]?).getD none

def blocks (a : Blk) : List (Nat × Blob) := (List.range a.size).filterMap fun o => (getB a o).map fun b => (o, b)

/-- One step of a search: the targets of `b` not seen yet are pushed and marked. -/
def pushNew (b : Blob) (todo : List Nat) (seen : Array Bool) : List Nat × Array Bool :=
  (getJmps b.fin).foldl (fun (r : List Nat × Array Bool) j =>
    if r.2.getD j.there true then r else (j.there :: r.1, r.2.setIfInBounds j.there true)) (todo, seen)

def reachGo (a : Blk) : Nat → List Nat → Array Bool → Array Bool
  | _, [], seen => seen
  | 0, _, seen => seen
  | fuel + 1, o :: todo, seen =>
    match getB a o with
    | none => reachGo a fuel todo seen
    | some b => let r := pushNew b todo seen; reachGo a fuel r.1 r.2

/-- `Opt.Reach`: the labels reachable from `0` (each label is pushed once). -/
def reach (a : Blk) : Array Bool :=
  reachGo a (a.size + 2) [0] ((Array.replicate a.size false).setIfInBounds 0 true)

/-! ## `StInv` -/

def indeg (a : Blk) : Array Nat :=
  (blocks a).foldl (fun d p => (getJmps p.2.fin).foldl (fun d j => d.modify j.there (· + 1)) d)
    (Array.replicate a.size 0)

def kahnGo (a : Blk) : Nat → List Nat → Array Nat → Nat → Nat
  | _, [], _, c => c
  | 0, _, _, c => c
  | fuel + 1, o :: todo, d, c =>
    match getB a o with
    | none => kahnGo a fuel todo d c
    | some b =>
      let r := (getJmps b.fin).foldl (fun (r : List Nat × Array Nat) j =>
        let k := r.2.getD j.there 0 - 1
        (if k = 0 then j.there :: r.1 else r.1, r.2.setIfInBounds j.there k)) (todo, d)
      kahnGo a fuel r.1 r.2 (c + 1)

/-- Some rank falls along every jump: every block is taken off in Kahn's order. -/
def acyclicB (a : Blk) : Bool :=
  let d := indeg a
  kahnGo a (a.size + 2) ((List.range a.size).filter fun o => d.getD o 0 == 0) d 0 == (blocks a).length

def closedB (a : Blk) : Bool :=
  (blocks a).all fun (_, b) => (getJmps b.fin).all fun j => (getB a j.there).isSome

def arityB (a : Blk) : Bool :=
  (blocks a).all fun (_, b) => (getJmps b.fin).all fun j =>
    match getB a j.there with
    | some b2 => j.args.length == b2.par.length
    | none => true

def zeroB (a : Blk) : Bool := (getB a 0).isSome

def twoNAB (a : Blk) : Bool :=
  (blocks a).all fun (_, b) => !twoWay b.fin || (getJmps b.fin).all fun j => j.args.isEmpty

/-! ## `DInvR` -/

def nodupL (l : List Nat) : Bool := l.eraseDups.length == l.length

def parNodupB (a : Blk) : Bool := (blocks a).all fun (_, b) => nodupL b.par

def passOKB (a : Blk) : Bool :=
  (blocks a).all fun (_, b) => (getJmps b.fin).all fun j =>
    match getB a j.there with
    | some b2 => (jmpRegs j).all fun r => !b2.par.contains r
    | none => true

/-- No block reachable from the worklist has a parameter in `bad`. -/
def safeGo (a : Blk) (bad : Nat → Bool) : Nat → List Nat → Array Bool → Bool
  | _, [], _ => true
  | 0, _, _ => false
  | fuel + 1, z :: todo, seen =>
    match getB a z with
    | none => safeGo a bad fuel todo seen
    | some bz => if bz.par.any bad then false else
      let r := pushNew bz todo seen; safeGo a bad fuel r.1 r.2

def downParB (a : Blk) : Bool :=
  (blocks a).all fun (_, b) => (getJmps b.fin).all fun j =>
    let rs := jmpRegs j
    rs.isEmpty || safeGo a (fun r => rs.contains r) (a.size + 2) [j.there]
      ((Array.replicate a.size false).setIfInBounds j.there true)

abbrev Stk := List (Option TKey)

def trimGo (a : Blk) : Nat → List Nat → Array (Option Stk) → Bool
  | _, [], _ => true
  | 0, _, _ => false
  | fuel + 1, o :: todo, K =>
    match getB a o with
    | none => trimGo a fuel todo K
    | some b =>
      match brBody ((K.getD o none).getD []) b.body with
      | none => false
      | some g =>
        let r := (getJmps b.fin).foldl (fun (r : Option (List Nat × Array (Option Stk))) j =>
          r.bind fun (t, K) =>
            match K.getD j.there none with
            | none => some (j.there :: t, K.setIfInBounds j.there (some g))
            | some g' => if g' = g then some (t, K) else none) (some (todo, K))
        match r with
        | none => false
        | some (t, K) => trimGo a fuel t K

/-- `∃ K, TrimBr bl K`: the stack of every reachable label is forced from `K 0 = []`. -/
def trimBrB (a : Blk) : Bool :=
  trimGo a (a.size + 2) [0] ((Array.replicate a.size none).setIfInBounds 0 (some []))

def bit (r : Nat) : Nat := 1 <<< r
def maskOf (l : List Nat) : Nat := l.foldl (fun m r => m ||| bit r) 0
def allDefsM (a : Blk) : Nat := (blocks a).foldl (fun m p => m ||| maskOf (blockDefs p.2)) 0

/-- The registers defined by the blocks before `o` on EVERY path from `0` to `o` (a set as the bits
of a number): the greatest solution of `IN 0 = ∅`, `IN t ⊆ IN o ∪ defs o` along every jump. -/
def inGo (a : Blk) : Nat → List Nat → Array Nat → Array Bool → Option (Array Nat)
  | _, [], I, _ => some I
  | 0, _, _, _ => none
  | fuel + 1, o :: todo, I, vis =>
    match getB a o with
    | none => inGo a fuel todo I vis
    | some b =>
      let out := I.getD o 0 ||| maskOf (blockDefs b)
      let r := (getJmps b.fin).foldl (fun (r : List Nat × Array Nat × Array Bool) j =>
        let t := j.there
        if t = 0 then r else
        let seen := r.2.2.getD t false
        let old := r.2.1.getD t 0
        let new := if seen then old &&& out else out
        if seen && new == old then r
        else (t :: r.1, r.2.1.setIfInBounds t new, r.2.2.setIfInBounds t true)) (todo, I, vis)
      inGo a fuel r.1 r.2.1 r.2.2

/-- `DefFirst` (`none`: the fuel of `inGo` ran out). -/
def defFirstB (a : Blk) (R : Array Bool) : Option Bool :=
  let D := allDefsM a
  (inGo a ((a.size + 2) * (a.size + 2)) [0] (Array.replicate a.size 0)
    ((Array.replicate a.size false).setIfInBounds 0 true)).map fun I =>
    (blocks a).all fun (o, b) => !R.getD o false ||
      let ok (cur r : Nat) : Bool := !D.testBit r || cur.testBit r
      let c := b.body.foldl (fun (c : Nat × Bool) op =>
        (match aliasDst op with | some d => c.1 ||| bit d | none => c.1, c.2 && (aliasReads op).all (ok c.1)))
        (I.getD o 0 ||| maskOf b.par, true)
      c.2 && (finRegs b.fin).all (ok c.1)

def noLtiB (a : Blk) : Bool := (blocks a).all fun (_, b) => finPlain b.fin

def defOnceRB (a : Blk) (R : Array Bool) : Bool :=
  ((blocks a).foldl (fun (c : Nat × Bool) p =>
    if !R.getD p.1 false then c else
    (p.2.par.eraseDups ++ p.2.body.filterMap aliasDst).foldl
      (fun c r => (c.1 ||| bit r, c.2 && !c.1.testBit r)) c) (0, true)).2

/-! ## `ReadsIn` -/

def readsInB (n : Nat) (a : Blk) (R : Array Bool) : Bool :=
  let D := allDefsM a
  (blocks a).all fun (o, b) => !R.getD o false ||
    ((b.body.flatMap aliasReads) ++ finRegs b.fin).all fun r => D.testBit r || decide (r < n)

/-- The thirteen clauses (the header's order). -/
def clauses (n : Nat) (l : List (Nat × Blob)) : List Bool :=
  let a := mkBlk l
  let R := reach a
  [acyclicB a, closedB a, arityB a, zeroB a, twoNAB a, parNodupB a, passOKB a, downParB a, trimBrB a,
    (defFirstB a R).getD false, noLtiB a, defOnceRB a R, readsInB n a R]

def names : List String :=
  ["rank", "closed", "arity", "zero", "twoNA", "parNodup", "passOK", "downPar", "trimBr", "defFirst", "noLti",
    "defOnceR", "readsIn"]

/-! ## The straights -/

structure Case where
  idx : Nat
  mono : Bool
  nargs : Nat
  opt : Bool
  pess : Bool
  soft : Nat
  softreq : Nat
  blks : List (Nat × Blob)

def hintOp : Pole → Bool
  | Pole.hsp .. | Pole.hse .. | Pole.hdp .. | Pole.hde .. | Pole.hmp .. | Pole.hme .. | Pole.hcp .. | Pole.hce ..
  | Pole.spy .. => true
  | _ => false

def Case.hint (c : Case) : Bool := c.blks.any fun p => p.2.body.any hintOp
def Case.ring (c : Case) : Bool := OptRingCheck.hasRing c.blks

def data : List Case :=
  (RawInvRegData.cases.zipIdx).map fun (c, i) =>
    ⟨i, c.1 == 1, c.2.1, c.2.2.1 == 1, c.2.2.2.1 == 1, c.2.2.2.2.1, c.2.2.2.2.2.1, OptRingCheck.blocksOf c.2.2.2.2.2.2⟩

def classes : List (String × (Case → Bool)) :=
  [("all", fun _ => true), ("mono", fun c => c.mono), ("nary", fun c => !c.mono), ("hint", Case.hint),
    ("ring", Case.ring), ("soft", fun c => c.soft != 0), ("pess", fun c => c.pess),
    ("opt", fun c => c.opt), ("mono-hint", fun c => c.mono && c.hint), ("nary-hint", fun c => !c.mono && c.hint),
    ("nary-plain", fun c => !c.mono && c.soft == 0 && !c.pess && !c.hint)]

/-- Per class: its name, the straights tested, and the failing ones per clause. -/
def table : List (String × Nat × List Nat) :=
  let rs := data.map fun c => (c, clauses c.nargs c.blks)
  classes.map fun (nm, p) =>
    let cs := rs.filter fun r => p r.1
    (nm, cs.length, (List.range names.length).map fun i => (cs.filter fun r => r.2.getD i true == false).length)

/-- Per clause that fails somewhere: the failing straight with the fewest blocks, as
`(clause, index, blocks, mono, opt, pess, soft calls)`. -/
def smallest : List (String × Nat × Nat × Bool × Bool × Bool × Nat) :=
  let rs := data.map fun c => (c, clauses c.nargs c.blks)
  (names.zipIdx).filterMap fun (nm, i) =>
    let bad := (rs.filter fun r => r.2.getD i true == false).map (·.1)
    match bad.mergeSort (fun x y => x.blks.length ≤ y.blks.length) with
    | c :: _ => some (nm, c.idx, c.blks.length, c.mono, c.opt, c.pess, c.soft)
    | [] => none

/-! ## The twins here against the twins of `Ska/RawInvCheck.lean`, `RawInvCheckX.lean` -/

def toFM (l : List (Nat × Blob)) : FM Blob := l.foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty

/-- On a small straight: `acyclic`, `closed ∧ arity ∧ twoNA` (with `noLti`: the old twin counts
`%lti` a two-way end), `parNodup`, `passOK`, `downPar`, `defFirst`, `noLti`, `readsIn`. -/
def agree (c : Case) : Bool :=
  let a := mkBlk c.blks
  let R := reach a
  let m := toFM c.blks
  [acyclicB a, closedB a && arityB a && twoNAB a && noLtiB a, parNodupB a, passOKB a, downParB a,
      (defFirstB a R).getD false, noLtiB a, readsInB c.nargs a R] ==
    [Raw.acyclicB m, Raw.stB m && Raw.noLtiB m, Raw.parNodupB m, Raw.passOKB m, Raw.downParB m, Raw.defFirstB m,
      Raw.noLtiB m, Raw.readsInB (⟨NeedOrd.this, c.nargs, m⟩ : Straight FM)]

/-! ## The findings, in the form the report states them -/

/-- The straights failing clause `i`. -/
def fails (i : Nat) : List Case := data.filter fun c => (clauses c.nargs c.blks).getD i true == false

/-- The reads that break `ReadsIn`: `(block, register, the block has no op, an op reads it)`. -/
def readsBad (c : Case) : List (Nat × Nat × Bool × Bool) :=
  let a := mkBlk c.blks
  let R := reach a
  let D := allDefsM a
  (blocks a).flatMap fun (o, b) => if !R.getD o false then [] else
    (((b.body.flatMap aliasReads) ++ finRegs b.fin).filter fun r => !(D.testBit r || decide (r < c.nargs))).map
      fun r => (o, r, b.body.isEmpty, (b.body.flatMap aliasReads).contains r)

/-- A `%bom` with a label (`+bomb` of `[%0 0]` under a `%next` goal: "would have gone to"). -/
def bomMiss (c : Case) : Nat :=
  (c.blks.filter fun p => match p.2.fin with | Termin.bom (some _) => true | _ => false).length

/-- The straight has a deferred `%mean` (`%hmp`, made by a soft call's request only). -/
def hasHmp (c : Case) : Bool := c.blks.any fun p => p.2.body.any fun | Pole.hmp .. => true | _ => false


/-! ## Track O4 (2026-12-05): the two clauses weakened as O3 proposed

`TotInv` is `DInvR` without `TrimBr` (`Opt.TotInv`, `Ska/OptAliasPlain.lean`): the clauses 0, 5, 6, 7,
9, 10, 11 of the table.  `ReadsInT` is `ReadsIn` where a JUMP ARGUMENT may be a register with no
definition: only the reads of the ops and the end's own registers (its condition, the arguments of a
call, the result) are asked.  Both hold on all 1,076.  `ReadsInT` is NOT enough for `+alias` to
return (`undef` below, and `tools/hoon/aliasundef.hoon` on the real `+optimize`): `+alias` reads the
fact of every jump argument on an edge it has not folded away (Hoon 8513, `+got:by`). -/

/-- The registers an end reads itself: `finRegs` without the jump arguments. -/
def finOwn : Termin → List Nat
  | Termin.clq s _ _ => [s]
  | Termin.eqq l r _ _ => [l, r]
  | Termin.brn s _ _ => [s]
  | Termin.brz s _ _ => [s]
  | Termin.lti _ s _ _ => [s]
  | Termin.hop _ => []
  | Termin.jmp _ v => v
  | Termin.jmf _ v _ => v
  | Termin.jsp _ s => [s]
  | Termin.jsf _ s _ => [s]
  | Termin.don s => [s]
  | Termin.bom _ => []

def readsInTB (n : Nat) (a : Blk) (R : Array Bool) : Bool :=
  let D := allDefsM a
  (blocks a).all fun (o, b) => !R.getD o false ||
    ((b.body.flatMap aliasReads) ++ finOwn b.fin).all fun r => D.testBit r || decide (r < n)

/-- `StInv` (clauses 0 to 4), `TotInv` (0, 5, 6, 7, 9, 10, 11), `ReadsInT`, `ReadsIn` (12). -/
def o4 (n : Nat) (l : List (Nat × Blob)) : Bool × Bool × Bool × Bool :=
  let cl := clauses n l
  let a := mkBlk l
  ([0, 1, 2, 3, 4].all (cl.getD · false), [0, 5, 6, 7, 9, 10, 11].all (cl.getD · false),
    readsInTB n a (reach a), cl.getD 12 false)

/-- The witness: block 1 passes `r5`, which nothing defines, to the parameter of block 3 (two
predecessors, so `+remove-hops` does not merge it); one argument. -/
def undef : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brz 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.hop ⟨[some 5], 3⟩⟩),
    (2, ⟨[], [Pole.imm (A 0) 7], Termin.hop ⟨[some 7], 3⟩⟩), (3, ⟨[6], [], Termin.don 6⟩)]

/-- The same with `r5` filled in block 1. -/
def defd : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brz 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [Pole.imm (A 1) 5], Termin.hop ⟨[some 5], 3⟩⟩),
    (2, ⟨[], [Pole.imm (A 0) 7], Termin.hop ⟨[some 7], 3⟩⟩), (3, ⟨[6], [], Termin.don 6⟩)]

/-- The undefined argument behind a second test of a register a `%brn` already tested (the shape of
`+bomb` under a `%next` goal): `+alias` folds the `%brz` and never walks block 1. -/
def fold : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 4⟩ ⟨[], 5⟩⟩), (4, ⟨[], [], Termin.bom none⟩),
    (5, ⟨[], [], Termin.brz 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.hop ⟨[some 5], 3⟩⟩),
    (2, ⟨[], [Pole.imm (A 0) 7], Termin.hop ⟨[some 7], 3⟩⟩), (3, ⟨[6], [], Termin.don 6⟩)]

end RawInvRegCheck
end SkaModel
end Formalization

open Formalization SkaModel RawInvRegCheck

/-! ## The guards (25 s) -/

-- the data is read whole: every label once, the largest straight, no fuel of `defFirstB` runs out
#guard (data.length, (data.filter fun c => (mkBlk c.blks |> blocks).length == c.blks.length).length,
  (data.map fun c => c.blks.length).foldl max 0, (data.map fun c => (mkBlk c.blks).size).foldl max 0,
  (data.filter fun c => (defFirstB (mkBlk c.blks) (reach (mkBlk c.blks))).isNone).length) == (1076, 1076, 2762, 6029, 0)

-- the twins here agree with the twins of `Ska/RawInvCheck.lean`, `RawInvCheckX.lean` on the small straights
#guard (let small := data.filter fun c => c.blks.length ≤ 8; (small.length, (small.filter agree).length)) == (203, 203)

/-- **The table**: per class, the straights tested and the failing ones per clause (order of `names`).
`trimBr` FAILS on 12 real straights and `readsIn` on 20, and the pill's `+optimize` returns on all
1,076 (class `opt`). -/
def tableExpected : List (String × Nat × List Nat) :=
  [("all", 1076, [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 20]), ("mono", 26, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    ("nary", 1050, [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 20]), ("hint", 163, [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 19]),
    ("ring", 463, [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 2]), ("soft", 174, [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 2]),
    ("pess", 56, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("opt", 1076, [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 20]),
    ("mono-hint", 1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    ("nary-hint", 162, [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 19]),
    ("nary-plain", 746, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

#guard table == tableExpected

-- the smallest failing straight per failing clause: (clause, index, blocks, mono, opt, pess, soft calls)
#guard smallest == [("trimBr", 550, 25, false, true, false, 1), ("readsIn", 608, 22, false, true, false, 0)]

-- FINDING 1 (`TrimBr`): the 12 straights; each is the code of a compile with a soft call and has a
-- deferred `%mean` (`%hmp`), none is pessimized
#guard (fails 8).map (·.idx) == [96, 116, 165, 268, 328, 477, 550, 557, 591, 800, 867, 984]
#guard (fails 8).all fun c => hasHmp c && c.soft != 0 && !c.pess && !c.mono
-- of the 20 straights with a `%hmp` (all 20 from the 174 compiles with a soft call)
#guard ((data.filter hasHmp).length, (data.filter fun c => c.soft != 0).length,
  (data.filter fun c => hasHmp c && c.soft != 0).length) == (20, 174, 20)

-- FINDING 2 (`ReadsIn`): the 20 straights (of the 115 with a `%bom` that has a label); every bad read
-- is a jump argument of a block with no op, of a register with no definition anywhere
#guard (data.filter fun c => bomMiss c != 0).length == 115
#guard (fails 12).map (·.idx) ==
  [107, 129, 220, 332, 340, 362, 381, 387, 531, 591, 608, 647, 707, 890, 902, 914, 955, 992, 1017, 1043]
#guard (fails 12).all fun c => bomMiss c != 0 && (readsBad c).all fun r => r.2.2.1 && !r.2.2.2

-- the two smallest failing straights against the old twins (which have no twin of `TrimBr`)
#guard (data.filter fun c => c.idx == 550 || c.idx == 608).all agree

/-- The MODEL's `+optimize` (`Opt.optimizeF`, the passes of `OptRingCheck.run`) on a straight. -/
def mrun (c : Case) : Bool := (OptRingCheck.run c.nargs c.blks).isSome

-- the model's optimizer RETURNS on the failing straights of at most 130 blocks (13 of the 31) and on
-- every straight of at most 60 blocks: it is the invariant that is too strong, on these
#guard (((fails 8) ++ (fails 12)).filter fun c => c.blks.length ≤ 130).map (fun c => (c.idx, mrun c)) ==
  [(268, true), (328, true), (550, true), (800, true), (984, true), (332, true), (531, true), (608, true),
    (647, true), (890, true), (914, true), (955, true), (992, true)]
#guard (let small := data.filter fun c => c.blks.length ≤ 60; (small.length, (small.filter mrun).length)) == (901, 901)


/-! ## Track O4: the weakened clauses (table of `reports-2026-12-05/track-O4.md`) -/

-- `StInv`, `TotInv` (`DInvR` without `TrimBr`) and `ReadsInT` (a jump argument may be undefined)
-- hold on all 1,076; with `ReadsIn` as it is, the premises of `optTotal_of_inv` (`StInv`, `TotInv`,
-- `ReadsIn`) hold on 1,056: all but the 20 of FINDING 2
#guard (let rs := data.map fun c => o4 c.nargs c.blks
  ((rs.filter (·.1)).length, (rs.filter (·.2.1)).length, (rs.filter (·.2.2.1)).length,
    (rs.filter fun r => r.1 && r.2.1 && r.2.2.2).length)) == (1076, 1076, 1076, 1056)

-- FINDING 3 (O4): `ReadsInT` does not make `+alias` return.  `undef` has `StInv`, `TotInv`, `ReadsInT`
-- (not `ReadsIn`) and the model's `+optimize` does not return on it; it returns on `defd` and on `fold`
-- (where `+alias` folds the second test), and `fold` keeps no block with an undefined argument.
-- The same three on the real `+optimize`: `tools/hoon/aliasundef.hoon` (`%.n`, `%.y`, `%.y`).
#guard (o4 1 undef, o4 1 defd, o4 1 fold) ==
  ((true, true, true, false), (true, true, true, true), (true, true, true, false))
#guard ((OptRingCheck.run 1 undef).isSome, (OptRingCheck.run 1 defd).isSome,
  (OptRingCheck.run 1 fold).map fun l => l.map (·.1)) == (false, true, some [0, 4, 5])
