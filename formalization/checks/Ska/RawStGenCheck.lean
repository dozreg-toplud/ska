import checks.Ska.SccLoopHintSoftCheck
import lemmas.Ska.StInvStraight

/-! # `RawSt` EXECUTED on the generator states of the registered corpus (track O5, TEST ONLY)

`Raw.toStraightF_stInv` (`lemmas/Ska/StInvStraight.lean`) turns `RawSt` of the blocks handed to
`+to-straight` into `StInv` of the straight: a rank `DownRk` (labels and jump targets at least
`1`, the rank falling along jumps), `ArityOK`, `TwoNA`.  `Raw.finishLFCS2_stInv` asks it of the
state the n-ary soft finish hands to `finPes` (`RunLFSt`).  Here the Bool twin of each clause is
asked of the model's states at every registered compile: after the run (`runLCS2` from `%done`,
what the run-level induction has to give) and at the state handed to `finPes` (`pes = ~`, the
records are not pessimized), over the compiler's treaps (`TreapMap mugF`, `TreapMap.tap`), at the
three sets of `SccLoopHintRegCheck` (`regsmall`, 257), `SccLoopHintSoftCheck` (`soft`, 171) and
its `%mean` set (55).

The twins: `posB` (labels and targets at least `1`), `arityB` (a jump to an existing block passes
as many arguments as it has parameters), `twoB` (two-way ends pass no argument), `acycB` (Kahn
over the jumps between existing blocks; with it a rank exists: `1 +` the longest path, `0` at a
missing label).  ALL BLOCKS of the state are asked, also the ones `+to-straight` drops. -/

namespace Formalization.SkaModel.Raw.RawStGenCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)

abbrev TM := Formalization.Compiler.TreapMap Formalization.Hoon.mugF

def jmpsOf (b : Blob) : List Jmp := Opt.getJmps b.fin

def posB (l : List (Nat × Blob)) : Bool :=
  l.all fun (k, b) => 1 ≤ k && (jmpsOf b).all fun j => 1 ≤ j.there

def arityB (bl : TM Blob) (l : List (Nat × Blob)) : Bool :=
  l.all fun (_, b) => (jmpsOf b).all fun j => match HoonMap.get bl j.there with
    | some b2 => j.args.length == b2.par.length
    | Option.none => true

def twoB (l : List (Nat × Blob)) : Bool :=
  l.all fun (_, b) => !Compiler.twoWay b.fin || (jmpsOf b).all fun j => j.args.isEmpty

def kahnGo (succ : Array (List Nat)) : Nat → List Nat → Array Nat → Nat → Nat
  | 0, _, _, cnt => cnt
  | _, [], _, cnt => cnt
  | f + 1, k :: rest, ind, cnt =>
    let (td, ind) := (succ[k]?.getD []).foldl (fun (td, ind) t =>
      let ind := ind.modify t (· - 1)
      if ind[t]?.getD 0 == 0 then (t :: td, ind) else (td, ind)) (rest, ind)
    kahnGo succ f td ind (cnt + 1)

def acycB (l : List (Nat × Blob)) : Bool :=
  let n := (l.map (·.1)).foldl max 0 + 1
  let has : Array Bool := l.foldl (fun a p => a.set! p.1 true) (Array.replicate n false)
  let succ : Array (List Nat) := l.foldl (fun a p => a.set! p.1 ((jmpsOf p.2).filterMap fun j =>
    if j.there < n && has[j.there]! then some j.there else Option.none)) (Array.replicate n [])
  let ind : Array Nat := l.foldl (fun a p => (succ[p.1]!).foldl (fun a t => a.modify t (· + 1)) a)
    (Array.replicate n 0)
  let start := l.filterMap fun p => if ind[p.1]! == 0 then some p.1 else Option.none
  kahnGo succ (l.length + 1) start ind 0 == l.length

/-- The four clauses of `RawSt` on a state's blocks. -/
def rawStB (bl : TM Blob) : List Bool :=
  let l := Formalization.Compiler.TreapMap.tap bl
  [posB l, arityB bl l, twoB l, acycB l]

/-- The state after the run and the state `finishLFCS2` hands to `finPes` (its text, at
`pes = ~`). -/
def states (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (Comp.Gen TM × Comp.Gen TM) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit Formalization.Compiler.TreapMap.tap g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          some (g1.g, g4)

/-- At a record: `none` when the finish does not return, else the clauses after the run and at
the end. -/
def atRec (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (List Bool × List Bool) :=
  match decode r with
  | Option.none => Option.none
  | some d => (states (env r d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))).map
      fun (g1, g4) => (rawStB g1.blocks, rawStB g4.blocks)

/-- Per set: records, finishes that return, and per clause the records failing it after the run
and at the end. -/
def tally (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × List Nat × List Nat :=
  let xs := rs.filterMap fun g => atRec (env g) snd g.d
  let fails := fun (f : List Bool × List Bool → List Bool) => (List.range 4).map fun i =>
    (xs.filter fun x => (f x).getD i true == false).length
  (rs.length, xs.length, fails (·.1), fails (·.2))

def reg : Nat × Nat × List Nat × List Nat :=
  tally Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG Formalization.SkaModel.SccLoop.HintRegCheck.snd
def soft : Nat × Nat × List Nat × List Nat :=
  tally Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG Formalization.SkaModel.SccLoop.HintSoftCheck.snd
def mean : Nat × Nat × List Nat × List Nat :=
  tally Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM Formalization.SkaModel.SccLoop.HintSoftCheck.sndM

-- the twins see a failure of each clause (a jump to `0`, an arity, a two-way end with an
-- argument, a cycle), and pass the fixed form
def hb (t : Nat) (a : List (Option Nat)) : Blob := ⟨[], [], Termin.hop ⟨a, t⟩⟩
def tmOf (l : List (Nat × Blob)) : TM Blob := l.foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty
def bad1 : List (Nat × Blob) := [(1, hb 0 [])]
def bad2 : List (Nat × Blob) := [(1, hb 2 [some 5]), (2, ⟨[], [], Termin.don 5⟩)]
def bad3 : List (Nat × Blob) := [(1, ⟨[], [], Termin.brz 3 ⟨[some 3], 2⟩ ⟨[some 3], 2⟩⟩), (2, ⟨[7], [], Termin.don 7⟩)]
def bad4 : List (Nat × Blob) := [(1, hb 2 []), (2, hb 1 [])]
def good : List (Nat × Blob) := [(1, hb 2 [some 5]), (2, ⟨[7], [], Termin.don 7⟩), (3, hb 1 [])]
#guard (rawStB (tmOf bad1), rawStB (tmOf bad2), rawStB (tmOf bad3), rawStB (tmOf bad4), rawStB (tmOf good)) =
  ([false, true, true, true], [true, false, true, true], [true, true, false, true], [true, true, true, false],
   [true, true, true, true])

-- THE CHECK: records, finishes that return, failures per clause (pos, arity, two, acyclic) after
-- the run and at the state handed to `finPes`: nothing fails at any of the 483 compiles
#guard reg = (257, 257, [0, 0, 0, 0], [0, 0, 0, 0])
#guard soft = (171, 171, [0, 0, 0, 0], [0, 0, 0, 0])
#guard mean = (55, 55, [0, 0, 0, 0], [0, 0, 0, 0])

/-- the sizes: the states asked, and the most blocks in one -/
def sizes : Nat × Nat :=
  let one : List RegRec → (RegRec → DoneRec → Dec → CallEnv) → (Nomm → NeedOrd → Bool) → List Nat :=
    fun rs env snd => rs.filterMap fun g => match decode g.d with
      | Option.none => Option.none
      | some d => (states (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))).map
          fun (_, g4) => (Formalization.Compiler.TreapMap.tap g4.blocks).length
  let all := one Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
      Formalization.SkaModel.SccLoop.HintRegCheck.snd ++
    one Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
      Formalization.SkaModel.SccLoop.HintSoftCheck.snd ++
    one Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
      Formalization.SkaModel.SccLoop.HintSoftCheck.sndM
  (all.foldl (· + ·) 0, all.foldl max 0)
-- 17,634 blocks in the 483 states handed to `finPes`, the largest 1,025
#guard sizes = (17634, 1025)

end Formalization.SkaModel.Raw.RawStGenCheck
