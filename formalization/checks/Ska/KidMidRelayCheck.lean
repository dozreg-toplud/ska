import checks.Ska.KidUndTwinWitness

/-! # `+remove-empty-middle` keeps the robust kids: executed on relay shapes (track O50c, TEST ONLY)

`Compiler.MidKeeps (RobustKids N)` (OPEN as a theorem): a map with `TotInv` (its twelve clauses) and the robust form
with twins (`levelsR 3 4 n l false`) keeps the robust form through ONE `+remove-empty-middle`, applied directly
(`midStepB`; `midKeepsB` of `checks/Ska/KidUndTwinWitness.lean` checks the middle steps of a trace only).
Track O50c's search for a witness found none (`scratch-2026-12-07/track-o50c/S1.lean`): the hand witnesses with
relays inserted on up to two edges (5,351 variants and the middle steps of their traces), random maps with empty
blocks, joins and `~` / `99` arguments (250,000), relays on random robust maps (7,130), the corpus at every middle
step (`C2.lean`: 55 inputs with a bad block, 13 changed, all kept).  A relay (`insert`) is one empty block on an
edge (mode `1`), two (`2`), one with its own parameters (`3`, a hop with arguments), or one to the OTHER side's
target of a test (`4`: after the pass both sides of the test reach one block).  Below: two hand shapes and the
one-relay variants of the three twin witnesses.

**FALSE (track O50d): `witCopyRelay`** (8 blocks, and `witCopyRelayLoop`, the same shape as a raw straight whose
first middle step loses the form).  Two tests decide by COPY (a join parameter fed a known register), which `ExN`'s
decided clause does not record (it reads `Src` at `pz = false`).  Raw, the relay `5` on the side `30 = 1` of `3` is
a COPY kid, so its hop `5 → 7` is excluded and the bad `7` has one kept predecessor `8`, whose COPY decides away
from `7`.  The pass makes `3`'s side jump to `7` itself: `3 → 7` is a kept edge at every level (`3` has no `Src` of
`30`, no block is dead, no edge is excluded), so `7` has two kept predecessors and only `0` dominates it: no kid at
any level, at the world `∅`.  The model's `+alias` drops `7` before and after (`aliasReads`).  Controls: without the
relay the premise fails; when `3` decides by a `Src` (its own test), the decided edge is excluded and the form is
kept. -/

namespace Formalization
namespace SkaModel
namespace KidMidRelayCheck

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck KidParCheck KidParRobust KidHopTwinWitness
  KidUndTwinWitness

/-- One `+remove-empty-middle`, normalized. -/
def midOut (l : List (Nat × Blob)) : Option (List (Nat × Blob)) :=
  let bl : LM Blob := ⟨l⟩
  (removeEmptyMiddle (l.length + 10) bl).map fun r => OptRingCheck.norm r.2

/-- `0` the premise fails (no `TotInv`, or the robust form fails raw), `1` the pass fails, `2` it changes nothing,
`3` the robust form after, `4` LOST, `5` no bad block before, `6` none after.  `cp` (track O50e): the levels with
COPY decisions.  `ge` (track O50k): and the COPY guard as an edge (`Opt.GuardEdge`). -/
def midCls (n : Nat) (l : List (Nat × Blob)) (cp : Bool := false) (ge : Bool := false) : Nat :=
  if !((clauses n l).take 12).all id then 0 else
  let r := levelsR 3 4 n l false cp ge
  if r.isEmpty then 5 else if !r.all (·.2.2) then 0 else
  match midOut l with
  | none => 1
  | some l' => if l' == OptRingCheck.norm ⟨l⟩ then 2 else
    let r' := levelsR 3 4 n l' false cp ge
    if r'.isEmpty then 6 else if r'.all (·.2.2) then 3 else 4

/-- `MidKeeps (RobustKids n)` at `l`, executed. -/
def midStepB (n : Nat) (l : List (Nat × Blob)) : Bool := midCls n l != 4

def setJ (f : Termin) (i : Nat) (j' : Jmp) : Termin :=
  match f with
  | Termin.brn s z o => if i == 0 then Termin.brn s j' o else Termin.brn s z j'
  | Termin.brz s z o => if i == 0 then Termin.brz s j' o else Termin.brz s z j'
  | Termin.hop _ => Termin.hop j'
  | f => f

/-- A relay on the jump `i` of `P`, in mode `m` (header), with the fresh label `100 + c` (and `150 + c`). -/
def insert (l : List (Nat × Blob)) (P i m c : Nat) : List (Nat × Blob) :=
  match l.lookup P with
  | none => l
  | some b =>
    match (getJmps b.fin)[i]? with
    | none => l
    | some j =>
      let E := 100 + c
      let rest := l.filter (·.1 != P)
      if m == 4 then
        match b.fin with
        | Termin.brn _ z o | Termin.brz _ z o =>
          rest ++ [(P, { b with fin := setJ b.fin i ⟨[], E⟩ }), (E, ⟨[], [], hop [] (if i == 0 then o.there else z.there)⟩)]
        | _ => l
      else if m == 3 then
        if j.args.isEmpty then l else
        let ps := (List.range j.args.length).map fun k => 300 + 10 * c + k
        rest ++ [(P, { b with fin := setJ b.fin i ⟨j.args, E⟩ }), (E, ⟨ps, [], hop (ps.map some) j.there⟩)]
      else if m == 2 then
        rest ++ [(P, { b with fin := setJ b.fin i ⟨[], E⟩ }), (E, ⟨[], [], hop [] (150 + c)⟩),
          (150 + c, ⟨[], [], hop j.args j.there⟩)]
      else
        rest ++ [(P, { b with fin := setJ b.fin i ⟨[], E⟩ }), (E, ⟨[], [], hop j.args j.there⟩)]

/-- Every map with one relay. -/
def relays1 (l : List (Nat × Blob)) : List (List (Nat × Blob)) :=
  (l.flatMap fun (P, b) => (List.range (getJmps b.fin).length).flatMap fun i =>
    [1, 2, 3, 4].filterMap fun m => let v := insert l P i m 0; if v == l then none else some v).map
    fun v => v.mergeSort fun a b => a.1 ≤ b.1

/-- A relay with a parameter (`6`) fed by a `~` edge (`3`, behind `0 = 0`) and a value edge (`5`, behind `0 = 1`),
into the join `7` whose parameter `7` tests.  At the world `∅` the bad `11` lies under a COPY kid (`8`: `6`'s
parameter rule gives `60 = 1` from `5`, skipping `3`'s `~`); at the world `{(6, 0)}` (`5 → 6` excluded) the meets at
`6` and `7` give `0 = 0` from `3` and `11` is DIRECT.  After the pass `3 → 7` passes `~` itself, and COPY's guard
covers it by `3`'s own fact `0 = 0` (`11` lies behind `0 = 1`). -/
def witRelayPar : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 3 5⟩), (3, ⟨[], [], hop [none] 6⟩), (5, ⟨[], [], hop [some 0] 6⟩),
   (6, ⟨[60], [], hop [some 60] 7⟩), (7, ⟨[70], [], brn 70 8 9⟩), (8, ⟨[], [], brn 0 10 11⟩),
   (9, ⟨[], [], Termin.don 0⟩), (10, ⟨[], [], Termin.don 0⟩), (11, ⟨[], [], Termin.don 99⟩)]

/-- The bad read moves up (`Compiler.mid_bad`'s second case): `5` passes `99` and `+remove-empty-middle` bypasses
it on `3`'s hop, so `3` reads `99` after; `3` is a DIRECT kid (`2` knows `0 = 1`). -/
def witReadUp : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], Termin.don 0⟩), (2, ⟨[], [], brn 0 3 4⟩),
   (3, ⟨[], [Pole.mov 0 40], hop [] 5⟩), (4, ⟨[], [], Termin.don 0⟩), (5, ⟨[], [], hop [some 99] 6⟩),
   (6, ⟨[60], [], Termin.don 60⟩)]

-- both: `TotInv`, the robust form raw, the pass changes the map and keeps the form; `+alias` drops the bad blocks
#guard [witRelayPar, witReadUp].map (midCls 2) == [3, 3]
#guard [witRelayPar, witReadUp].all (aliasReads 2)
-- `witRelayPar` after: `3` passes `~` to `7` directly; `witReadUp` after: `3` reads `99`, and is the bad block
#guard (midOut witRelayPar).map (fun l => l.lookup 3) == some (some ⟨[], [], hop [none] 7⟩)
#guard (midOut witReadUp).map (fun l => (levelsR 3 4 2 l false).map (·.1)) == some [3]
-- every one-relay variant of the twin witnesses keeps the robust form through one pass
#guard ([witUnd, witHopTwin, witMeetTwin].flatMap relays1).all (midStepB 2)
-- 112 variants: 14 fail the premise, 97 are changed by the pass and keep the form, 1 has no bad block reachable
#guard (let c := ([witUnd, witHopTwin, witMeetTwin].flatMap relays1).map (midCls 2); (List.range 7).map fun k => c.count k) ==
  [14, 0, 0, 97, 0, 1, 0]

/-- **The witness against `MidKeeps (RobustKids 2)`** (track O50d, header).  `3` and `8` are joins whose parameters
`30`, `80` are fed register `0` by `1` (behind `0 = 0`) and `2` (behind `0 = 1`); `3` tests `30` with the relay `5`
on its side `30 = 1`, `8` tests `80` with the bad `7` on its side `80 = 0`; `5` hops to `7`. -/
def witCopyRelay : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], hop [some 0] 3⟩), (2, ⟨[], [], hop [some 0] 8⟩),
   (3, ⟨[30], [], brn 30 4 5⟩), (4, ⟨[], [], Termin.don 0⟩), (5, ⟨[], [], hop [] 7⟩),
   (7, ⟨[], [], Termin.don 99⟩), (8, ⟨[80], [], brn 80 7 4⟩)]

/-- Control: `witCopyRelay` without the relay (`3`'s side goes to `7` before the pass): the premise fails. -/
def witCopyNoRelay : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], hop [some 0] 3⟩), (2, ⟨[], [], hop [some 0] 8⟩),
   (3, ⟨[30], [], brn 30 4 7⟩), (4, ⟨[], [], Termin.don 0⟩),
   (7, ⟨[], [], Termin.don 99⟩), (8, ⟨[80], [], brn 80 7 4⟩)]

/-- Control: the relay's tester `1` decides by its own test of `0` (a `Src`): the decided edge `1 → 5` is excluded,
and after the pass so is `1 → 7`. -/
def witSrcRelay : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], brn 0 4 5⟩), (2, ⟨[], [], hop [some 0] 8⟩),
   (4, ⟨[], [], Termin.don 0⟩), (5, ⟨[], [], hop [] 7⟩),
   (7, ⟨[], [], Termin.don 99⟩), (8, ⟨[80], [], brn 80 7 4⟩)]

/-- **`witCopyRelay` as a raw straight of the loop**: each join gets two value edges from different blocks behind
`0`'s side (so `+remove-hops` keeps the joins, and `+remove-useless-branching` the tests). -/
def witCopyRelayLoop : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩),
   (1, ⟨[], [], brn 1 10 11⟩), (10, ⟨[], [], hop [some 0] 3⟩), (11, ⟨[], [Pole.mov 0 40], hop [some 0] 3⟩),
   (2, ⟨[], [], brn 1 20 21⟩), (20, ⟨[], [], hop [some 0] 8⟩), (21, ⟨[], [Pole.mov 0 41], hop [some 0] 8⟩),
   (3, ⟨[30], [], brn 30 4 5⟩), (4, ⟨[], [], Termin.don 0⟩), (5, ⟨[], [], hop [] 7⟩),
   (7, ⟨[], [], Termin.don 99⟩), (8, ⟨[80], [], brn 80 7 4⟩)]

-- LOST: `TotInv` and the robust form raw, not after one pass; `+alias` drops `7` before and after
#guard [witCopyRelay, witCopyRelayLoop].map (midCls 2) == [4, 4]
#guard [witCopyRelay, witCopyRelayLoop].all (aliasReads 2)
#guard (midOut witCopyRelay).map (aliasReads 2) == some true
-- after: `3` jumps to `7` on its side `30 = 1`
#guard (midOut witCopyRelay).map (fun l => (l.lookup 3).map (·.fin)) == some (some (brn 30 4 7))
-- controls: no relay, the premise fails; a `Src` decision, kept
#guard [witCopyNoRelay, witSrcRelay].map (midCls 2) == [0, 3]
-- the loop: `RubLoop` holds, the form holds raw, after `+remove-hops` and `+remove-useless-branching`, and is lost at
-- the first `+remove-empty-middle`
#guard rubLoopB witCopyRelayLoop && !midKeepsB 2 witCopyRelayLoop
#guard (trace witCopyRelayLoop).map (fun (p, l) => (p, (levelsR 3 4 2 l false).all (·.2.2))) ==
  [("raw", true), ("hops", true), ("rub", true), ("mid", false), ("hops", false), ("rub", false), ("mid", false)]

/-! ## Track O50e: the levels with COPY decisions (`Opt.Src.copy`, `levelsR 3 4 n l false true`)

`Src.copy`: `s` is the parameter `k` of a join `J ≠ 0` that dominates `q`, every edge into `J` passing `~` there is
excluded, SOME edge into `J` (kept or not) passes a register its source knows `= v`, and every kept one does.  With
it the levels exclude a test edge decided by COPY: in `witCopyRelay` the edge `3 → 7` after the pass (`3` knows
`30 = 0`), so `7` keeps the one kept predecessor `8` and is a COPY kid.  Executed on `wits10`, O50c's relay search
and the corpus (`scratch-2026-12-07/track-o50e/CP.lean`, report O50e). -/

-- O50d's witnesses and the controls: kept (`3`); `witCopyNoRelay` now meets the premise (the pass changes nothing)
#guard [witCopyRelay, witCopyRelayLoop, witCopyNoRelay, witSrcRelay, witRelayPar, witReadUp].map (midCls 2 · true) ==
  [3, 3, 2, 3, 3, 3]
-- the loop of `witCopyRelayLoop`: the form at every map of the trace
#guard (trace witCopyRelayLoop).all fun (p : String × List (Nat × Blob)) => (levelsR 3 4 2 p.2 false true).all (·.2.2)
-- after the pass: `7` is covered
#guard (midOut witCopyRelay).map (fun l => levelsR 3 4 2 l false true) == some [(7, true, true)]
-- the hand witnesses: the same verdicts as without COPY decisions (raw, twin-free and with twins at every map)
#guard (wits10 ++ [(witHopTwin, 2), (witUnd, 2)]).all fun (p : List (Nat × Blob) × Nat) =>
  (levelsR 3 4 p.2 p.1 true true).all (·.2.2) == (levelsR 3 4 p.2 p.1).all (·.2.2) &&
  ((trace p.1).all fun (q : String × List (Nat × Blob)) => (levelsR 3 4 p.2 q.2 false true).all (·.2.2)) ==
    ((trace p.1).all fun (q : String × List (Nat × Blob)) => (levelsR 3 4 p.2 q.2 false).all (·.2.2))
-- every middle step of every hand witness keeps the refined form
#guard (wits10 ++ [(witHopTwin, 2), (witUnd, 2)]).all fun (p : List (Nat × Blob) × Nat) => midKeepsB p.2 p.1 true
-- the one-relay variants of seven witnesses: none LOST (without COPY decisions: 55 LOST)
#guard (let c := ([witUnd, witHopTwin, witMeetTwin, witCopyRelay, witCopyRelayLoop, witRelayPar, witReadUp].flatMap
    relays1).map (midCls 2 · true); (List.range 7).map fun k => c.count k) == [29, 0, 0, 192, 0, 5, 0]

end KidMidRelayCheck
end SkaModel
end Formalization
