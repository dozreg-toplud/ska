import checks.Ska.KidKeptCheck

/-! # `+remove-useless-branching` breaks the kept-edge pass form, and `+alias` keeps the bad block:
`witMeetTwin` (track O43, TEST ONLY)

Track O40 made `KidAt`'s kids dominate over the KEPT edges (`Opt.KeptDom`, executed as `levelsK` in
`checks/Ska/KidKeptCheck.lean`), and `Compiler.PassKeepsKid` was left open for that form.  It is FALSE:
`witMeetTwin` has every clause of `TotInv` (`clauses`, `readsIn` false at `99` by design), the pass form
holds raw (level `2`) and after `+remove-hops`, and FAILS right after `+remove-useless-branching`, and after
every later pass.  Unlike `witCopyTwin` (track O38) the form does not come back: the model's `+alias`
keeps the bad block `11` on the loop's output (`aliasReads` false), so `ReadsLoop` is false on this map
although `TotInv` and the raw `KidPass` hold.  No pass form that the raw `KidPass` gives can repair it.

The map (registers `0`, `1` are arguments, `99` defined nowhere):
* `0` tests `0`: `1` (side `0 = 0`) tests `1`, its side `8` (`1 = 1`) hops into `9`; `2` (side `0 = 1`) tests
  `1`, its side `6` (`1 = 1`) tests `0` AGAIN, with the equal blobs `9` (side `0 = 0`) and `10` (side `0 = 1`),
  both `brn 1 11 12`; `11` is `%don 99`.
* Raw: `6` knows `0 = 1`, so its edge into `9` is excluded at level `1` (a decided test); `9` then knows
  `1 = 1` by the meet over its one kept edge (from `8`, which knows `1 = 1`), so `11` (side `1 = 0` of `9` and
  `10`, which both decide against it) is a DIRECT kid at level `2`.  No level-`1` kid covers `11` (its two
  predecessors `9`, `10` are both kept at level `1`).
* `+remove-useless-branching` makes `6` a `%hop ~ 9` (epilogue `%lob 0`); `10` is unreachable.  Now `9` has
  two kept edges (`6` and `8`, neither below a kid, both ending in hops), so the meet of mode `one` fails,
  nothing dominating `9` knows `1`, no edge of the map is excluded at any level, and no block is a kid.
* `+remove-empty-middle` then removes `8` (`1` jumps to `9` on its side `1 = 1`): `1` itself knows nothing of
  `1`, so even the meet over every edge fails, and the model's `+alias` keeps `9`'s test and `11`.

Over all ten hand witnesses (`wits8`, `witCopyTwin`, `witMeetTwin`): every one whose RAW map has a kid of
level `1` at each bad block (`witHop`, `witRub`, `witGuard`, `witOpen`, `witOne`) has `aliasReads` true;
`witMeetTwin` and `witCopyTwin` need level `2` raw.  Level `1` is not kept pass by pass (`witOpen`, `witOne`
need level `2` from the first `+remove-useless-branching` on), so a level-`1` raw hypothesis has to be
carried through the loop, not as a per-pass form.
-/

namespace Formalization
namespace SkaModel
namespace KidMeetTwinWitness

open Nock Compiler Opt RawInvRegCheck KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck KidRubWitness
  KidKeptCheck

def witMeetTwin : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], brn 1 7 8⟩), (2, ⟨[], [], brn 1 5 6⟩), (5, ⟨[], [], Termin.don 0⟩),
   (6, ⟨[], [], brn 0 9 10⟩), (7, ⟨[], [], Termin.don 0⟩), (8, ⟨[], [], hop [] 9⟩),
   (9, ⟨[], [], brn 1 11 12⟩), (10, ⟨[], [], brn 1 11 12⟩), (11, ⟨[], [], Termin.don 99⟩),
   (12, ⟨[], [], Termin.don 0⟩)]

-- the raw invariant: every clause but `readsIn` (`99`)
#guard clauses 2 witMeetTwin == List.replicate 12 true ++ [false]
#guard (trace witMeetTwin).map (·.1) == ["raw", "hops", "rub", "mid", "hops", "rub", "mid"]
-- the kept-edge pass form per pass (O40's `perPassK`): it holds raw and after `+remove-hops` (level `2`), and
-- FAILS from the first `+remove-useless-branching` on
#guard perPassK false mkOne 2 2 witMeetTwin == [(true, 2, true), (true, 2, true)] ++ List.replicate 5 (false, 0, true)
-- the kids of `11` per level (`0`, `1`, `2`): raw and after `+remove-hops` `11` itself (DIRECT) at level `2`;
-- after `+remove-useless-branching` and `+remove-empty-middle` none
#guard ((trace witMeetTwin).take 4).map (fun (p : String × List (Nat × Blob)) =>
    (ctxsK false mkOne 2 3 p.2).map fun (ck, kn) => kidsOf 2 ck kn 11) ==
  [[[], [(11, 1)], []], [[], [(11, 1)], []], [[], [], []], [[], [], []]]
-- **the model's `+alias` keeps the bad block** on the loop's output (`ReadsLoop` false)
#guard aliasReads 2 witMeetTwin == false

def aliasOut : Option (List (Nat × Blob)) := match loopOut witMeetTwin with
  | none => none
  | some r => (aliasM (Map := LM) (fun l => l.headD 0) 2 r.2.2 r.2.1 r.1).map fun x => x.2.l

#guard (aliasOut.map fun l => l.map (·.1)) == some [7, 11, 12, 9, 1, 5, 6, 2, 0]
#guard (aliasOut.map fun l => (l.find? (·.1 == 11)).map (·.2.fin)) == some (some (Termin.don 99))
#guard (aliasOut.map fun l => (l.find? (·.1 == 9)).map (·.2.fin)) == some (some (brn 1 11 12))

/-- The ten hand witnesses. -/
def wits10 : List (List (Nat × Blob) × Nat) := wits8 ++ [(witCopyTwin, 2), (witMeetTwin, 2)]

-- all ten have `TotInv` (the twelve clauses)
#guard wits10.all fun (l, n) => (clauses n l).take 12 |>.all id
-- per witness: (a level-`1` kid at every raw bad block, the kept-edge pass form raw, `aliasReads`):
-- every raw level-`1` witness keeps `ReadsIn`; `witMeetTwin` is the one with the raw pass form and without it
#guard wits10.map (fun (l, n) => ((levelsK false mkOne 2 1 n l).all (·.2.2.1 != 0),
    (levelsK false mkOne 2 3 n l).all (·.2.2.1 != 0), aliasReads n l)) ==
  [(true, true, true), (true, true, true), (true, true, true), (true, true, true), (false, false, false),
   (false, false, false), (true, true, true), (false, false, false), (false, true, true), (false, true, false)]
-- level `1` is not kept pass by pass: `witOpen`, `witOne`
#guard [(witOpen, 2), (witOne, 2)].map (fun (l, n) =>
    (trace l).map fun (p : String × List (Nat × Blob)) => (levelsK false mkOne 2 1 n p.2).all (·.2.2.1 != 0)) ==
  [[true, true, false, false, false, false, false], [true, true] ++ List.replicate 8 false]

end KidMeetTwinWitness
end SkaModel
end Formalization
