import checks.Ska.KidParRobust

/-! # `RawLevelOneReads` is false, in both forms: `witMeetTwin` and `witHopTwin` (track O50, TEST ONLY)

`Compiler.RawLevelOneReads` (track O48b's restatement) asks `ReadsLoop` of every map with `TotInv` whose
bad blocks have a robust kid at level `3`, `Opt.KidAtR bl (ExN bl true 2) true`.  Two hand maps refute it:

* `witMeetTwin` (track O43, `checks/Ska/KidMeetTwinWitness.lean`) has `TotInv` and a DIRECT kid of level
  `2` at its bad block `11` raw (`perPassK` there), so `DeadN bl true 2 11`, and `Opt.kidAtR_of_deadN` gives
  the hypothesis; the model's `+alias` keeps `11` on the loop's output (`aliasReads` false).  The levels of
  `ExN` exclude the edge `6 → 9` out of the decided TWIN test `6`, which `+remove-useless-branching` then
  turns into a hop to `9`, the side it decided against.
* The execution of O48 / O48b used the TWIN-FREE levels (`ctxsK true`, `lastCtx` in
  `checks/Ska/KidParRobust.lean`: a decided test whose two sides are equal blobs excludes nothing), which
  `witMeetTwin` fails raw.  `witHopTwin` below is `witMeetTwin` with each twin one hop further down
  (`9 → 13`, `10 → 14`): raw, the test `6` is no twin test, so the twin-free robust form HOLDS raw;
  `+remove-hops` merges `13` into `9` and `14` into `10` and gives exactly `witMeetTwin`, and the model's
  `+alias` keeps `11` on the loop's output.  So the twin-free form is no raw hypothesis of `ReadsLoop`
  either, and it is not kept by `+remove-hops` (twins appear when chains merge).
* The form WITH twins (`ExN`, what the Prop says) goes over `+remove-hops` (`Opt.kidAtR_hops`, proved) and
  holds after it here; `+remove-useless-branching` breaks it (`witMeetTwin`, track O43).

What both maps have in common: a test that a level decides, whose two sides are (or become) equal blobs,
and that `+remove-useless-branching` turns into a hop to its FIRST side, which is the side it decided
against (`rubTwo`, `lemmas/Ska/OptBranch.lean`).
-/

namespace Formalization
namespace SkaModel
namespace KidHopTwinWitness

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck KidParCheck KidParRobust

/-- `witMeetTwin` with its twins one hop further down: not twins raw, twins after `+remove-hops`. -/
def witHopTwin : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], brn 1 7 8⟩), (2, ⟨[], [], brn 1 5 6⟩), (5, ⟨[], [], Termin.don 0⟩),
   (6, ⟨[], [], brn 0 9 10⟩), (7, ⟨[], [], Termin.don 0⟩), (8, ⟨[], [], hop [] 9⟩),
   (9, ⟨[], [], hop [] 13⟩), (10, ⟨[], [], hop [] 14⟩), (11, ⟨[], [], Termin.don 99⟩),
   (12, ⟨[], [], Termin.don 0⟩), (13, ⟨[], [], brn 1 11 12⟩), (14, ⟨[], [], brn 1 11 12⟩)]

-- `TotInv`'s twelve clauses (`readsIn` false at `99` by design)
#guard clauses 2 witHopTwin == List.replicate 12 true ++ [false]
#guard (trace witHopTwin).map (·.1) == ["raw", "hops", "rub", "mid", "hops", "rub", "mid"]
-- `+remove-hops` gives exactly `witMeetTwin`
#guard ((trace witHopTwin).drop 1).head?.map (·.2) == some witMeetTwin
-- the twin-free robust form (O48b's execution) HOLDS raw, and fails from `+remove-hops` on
#guard levelsR 3 4 2 witHopTwin == [(11, true, true)]
#guard (trace witHopTwin).map (fun (p : String × List (Nat × Blob)) => (levelsR 3 4 2 p.2).all (·.2.2)) ==
  [true] ++ List.replicate 6 false
-- the form with twins (the Prop's `ExN`): a kid raw and after `+remove-hops`, none from
-- `+remove-useless-branching` on
#guard (trace witHopTwin).map (fun (p : String × List (Nat × Blob)) =>
    (levelsK false mkOne 2 3 2 p.2).all (·.2.2.1 != 0)) == [true, true] ++ List.replicate 5 false
-- **the model's `+alias` keeps the bad block** on the loop's output of both maps (`ReadsLoop` false)
#guard aliasReads 2 witHopTwin == false
#guard aliasReads 2 witMeetTwin == false
-- `witMeetTwin` raw: a kid with twins (level `2`), none twin-free
#guard (levelsK false mkOne 2 3 2 witMeetTwin).map (·.2.1) == [2]
#guard levelsR 3 4 2 witMeetTwin == [(11, false, false)]

end KidHopTwinWitness
end SkaModel
end Formalization
