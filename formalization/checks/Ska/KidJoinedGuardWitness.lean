import checks.Ska.KidMidRelayCheck

/-! # `MidKeeps (RobustKids N)` is FALSE with COPY decisions too: the JOINED shape (track O50j, TEST ONLY)

Track O50i found the one shape where the plain `Src` transport through `+remove-empty-middle` loses a fact: JOINED
(`Opt.mid_behind`'s third case).  A test `X` of `s` has `L` on its side `v` and a relay on its side `1 - v`; the
relay is dead (a COPY kid guarded there), so `L` knows `s = v` (`Behind`); the pass joins both sides of `X` at `L`,
and after it `L` knows nothing of `s`.  Track O50j asked whether every block that needed the lost fact is dead after
(the moved guard, O50i 7.1): a test of `s` at or below the block, side `1 - v`.

**No.**  `witJG2` (13 blocks): ONE COPY kid `32` (the join `30` tests its parameter `5`; the value source `21` passes
`0`, known `= 1`, so `30`'s side `5 = 0` is the kid; the `~` source `20` knows `0 = 0` and `2 = 0`).  Its guard at
the relay `100` (on `32`'s side `0 = 1`) makes `33` know `0 = 0` (JOINED, `X = 32`, `L = 33`), so `33`'s side
`0 = 1` into the bad `45` is excluded; then `45` has ONE kept predecessor `34`, and the kid `32` is guarded at `45`
through `34`'s test of `2` (side `2 = 1`, the `~` source knows `2 = 0`).  The robust form holds raw, after
`+remove-hops` and after `+remove-useless-branching` (`RubLoop` holds), and `TotInv`'s twelve clauses hold.  The pass
bypasses `100`: `32` jumps to `33` on both sides, `33` loses `0 = 0`, its edge into `45` is kept, `45` has TWO kept
predecessors `33` and `34`, and a `Guard` names ONE side that every kept path passes: no kid at `45` at any level,
at any world.  The model's `+alias` drops `45` before and after (`aliasReads`): `ReadsLoop` is not at stake, the
invariant is.  Both kept edges into `45` are guarded sides of the same COPY kid (`33`'s test of `0`, `34`'s of `2`):
the guard is a CUT of sides, not one side.  `witJoinedGuard` (18 blocks) has the two kept edges under two different
COPY kids.  Control: without the relay the pass changes nothing.

The executed proposal (`scratch-2026-12-08/track-o50j/J.lean`, `midClsG`, `goneG`): the COPY guard as an EDGE
exclusion of the levels keeps both witnesses; see the report `track-O50j.md`.  Track O50k: it is `Opt.ExN`'s third
clause (`Opt.GuardEdge`, the levels' flag `ge`; `+alias` drops such an edge, `Opt.exN_gone`), executed here as
`midCls`'s `ge` (`KidKeptCheck.guardEdge`): both witnesses are KEPT, the earlier witnesses keep their verdicts. -/

namespace Formalization
namespace SkaModel
namespace KidJoinedGuardWitness

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck KidParCheck KidParRobust KidHopTwinWitness
  KidUndTwinWitness KidMidRelayCheck

/-- **The witness against `MidKeeps (RobustKids N)` with COPY decisions** (13 blocks, header; `3 ≤ N ≤ 99`). -/
def witJG2 : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 19 21⟩), (19, ⟨[], [], brn 2 20 26⟩), (20, ⟨[], [], hop [none] 30⟩),
   (26, ⟨[], [], Termin.don 0⟩), (21, ⟨[], [], hop [some 0] 30⟩),
   (30, ⟨[5], [], brn 5 32 31⟩), (31, ⟨[], [], Termin.don 5⟩), (32, ⟨[], [], brn 0 33 100⟩),
   (100, ⟨[], [], hop [] 33⟩), (33, ⟨[], [], brn 0 34 45⟩), (34, ⟨[], [], brn 2 36 45⟩),
   (36, ⟨[], [], Termin.don 1⟩), (45, ⟨[], [], Termin.don 99⟩)]

/-- Control: `witJG2` without the relay (`32`'s side `0 = 1` goes to `36`): nothing to bypass. -/
def witJG2NoRelay : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 19 21⟩), (19, ⟨[], [], brn 2 20 26⟩), (20, ⟨[], [], hop [none] 30⟩),
   (26, ⟨[], [], Termin.don 0⟩), (21, ⟨[], [], hop [some 0] 30⟩),
   (30, ⟨[5], [], brn 5 32 31⟩), (31, ⟨[], [], Termin.don 5⟩), (32, ⟨[], [], brn 0 33 36⟩),
   (33, ⟨[], [], brn 0 34 45⟩), (34, ⟨[], [], brn 2 36 45⟩),
   (36, ⟨[], [], Termin.don 1⟩), (45, ⟨[], [], Termin.don 99⟩)]

/-- **Two COPY kids** (18 blocks): `33` (under the kid `32`, as in `witJG2`) and `42` (the kid of the join `40`,
parameter `6`; its `~` source `25` knows `2 = 1`, its value source `24` knows `2 = 0`) both jump to the bad `45`,
`42` on its side `2 = 0` (the guard of `42` at `45`). -/
def witJoinedGuard : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 20 21⟩), (20, ⟨[], [], hop [none] 30⟩), (21, ⟨[], [], brn 1 22 23⟩),
   (22, ⟨[], [], hop [some 1] 30⟩), (23, ⟨[], [], brn 2 24 25⟩), (24, ⟨[], [], hop [some 1] 40⟩),
   (25, ⟨[], [], hop [none] 40⟩),
   (30, ⟨[5], [], brn 5 31 32⟩), (31, ⟨[], [], Termin.don 5⟩), (32, ⟨[], [], brn 0 33 100⟩),
   (100, ⟨[], [], hop [] 33⟩), (33, ⟨[], [], brn 0 34 45⟩), (34, ⟨[], [], Termin.don 1⟩),
   (40, ⟨[6], [], brn 6 42 41⟩), (41, ⟨[], [], Termin.don 6⟩), (42, ⟨[], [], brn 2 45 43⟩),
   (43, ⟨[], [], Termin.don 0⟩), (45, ⟨[], [], Termin.don 99⟩)]

-- `TotInv` (its twelve clauses), `RubLoop`, and the model's `+alias` reads only defined registers before and after
#guard [witJG2, witJoinedGuard, witJG2NoRelay].all fun l => ((clauses 3 l).take 12).all id
#guard [witJG2, witJoinedGuard].all fun l => rubLoopB l && aliasReads 3 l && (midOut l).map (aliasReads 3) == some true
-- LOST with COPY decisions (and without), for every `N` from `3` to `99`; `N = 2`: the premise fails (`23` / `19`
-- read `2`), `N = 100`: no bad block; the control changes nothing
#guard [2, 3, 4, 99, 100].map (fun n => midCls n witJG2 (cp := true)) == [0, 4, 4, 4, 5]
#guard (midCls 3 witJoinedGuard (cp := true), midCls 3 witJG2, midCls 3 witJG2NoRelay (cp := true)) == (4, 4, 2)
-- the robust form at every map of the trace: kept by `+remove-hops` and `+remove-useless-branching`, lost at the
-- first `+remove-empty-middle`
#guard ((trace witJG2).map fun (p, l) => (p, (levelsR 3 4 3 l false true).all (·.2.2))).take 5 ==
  [("raw", true), ("hops", true), ("rub", true), ("mid", false), ("hops", false)]
-- after the pass: `32` jumps to `33` on both sides (JOINED), so `33 → 45` and `34 → 45` are both kept
#guard (midOut witJG2).map (fun l => (l.lookup 32).map (·.fin)) == some (some (brn 0 33 33))
-- track O50k: with the COPY guard as an edge (`ge`) both are KEPT for every `N` from `3` to `99`; O50d's witnesses
-- and the controls keep their verdicts
#guard [2, 3, 4, 99, 100].map (fun n => midCls n witJG2 (cp := true) (ge := true)) == [0, 3, 3, 3, 5]
#guard (midCls 3 witJoinedGuard (cp := true) (ge := true), midCls 3 witJG2NoRelay (cp := true) (ge := true)) == (3, 2)
#guard [witCopyRelay, witCopyRelayLoop, witCopyNoRelay, witSrcRelay, witRelayPar, witReadUp].map
  (midCls 2 · true true) == [3, 3, 2, 3, 3, 3]
-- the robust form at every map of `witJG2`'s trace
#guard (trace witJG2).all fun (p : String × List (Nat × Blob)) => (levelsR 3 4 3 p.2 false true true).all (·.2.2)

end KidJoinedGuardWitness
end SkaModel
end Formalization
