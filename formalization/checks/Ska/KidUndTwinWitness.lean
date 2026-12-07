import checks.Ska.KidHopTwinWitness

/-! # `RawLevelOneReads` with O50's `RubLoop` is false: `witUnd`, an UNDECIDED twin test (track O50b, TEST ONLY)

Track O50 restated `Compiler.RawLevelOneReads` with `RubLoop`: at every map the structural loop hands to
`+remove-useless-branching`, no twin test that the pass turns into a hop to its first side has that edge excluded
at a level without all its edges (`rubSafeB`, `checks/Ska/KidHopTwinWitness.lean`).  `witUnd` refutes that form.
The map (registers `0`, `1` are arguments, `99` is defined nowhere):
* `0` tests `1`: `1` (side `1 = 0`) tests `0` with the TWINS `3` (side `0 = 0`) and `4` (side `0 = 1`); `2` (side
  `1 = 1`) hops into `4`.  `3` and `4` both test `0` with `5` (side `0 = 0`) and the join `6` (side `0 = 1`); `6`
  tests `0` with `7` (side `0 = 0`, `%don 99`) and `8`.
* Raw: `3`'s one predecessor is `1`, so `3` knows `0 = 0` and its edge into `6` is excluded at level `1`; `4` has
  two kept edges in and knows nothing.  So `6` has one kept edge (from `4`), knows `0 = 1` behind `4`'s test, and
  `7` is a DIRECT kid at level `2`.  The twin test `1` is decided at no level, so `rubSafeB` holds everywhere.
* `+remove-useless-branching` makes `1` a `%hop ~ 3` (epilogue `%lob 0`).  `3` knows nothing now, `6` has two kept
  edges (`3` and `4`), and no kid covers `7`; the model's `+alias` keeps `7` on the loop's output.

So the twins merge knowledge that the levels kept apart, decided or not.  `Compiler.RubSafe` now asks that the
pass drop no jump of a reachable block (`rubJumpsB` below): no reachable test has two argument-free sides that
are DIFFERENT blocks with equal blobs.  It holds on the corpus (`track-o50/R50.lean`; the 151 tests the pass
changes there have one target, `track-o50b/R50b.lean`), it fails on `witUnd`, `witMeetTwin`, `witHopTwin`, and
on most hand witnesses where `aliasReads` holds (it is a premise about real code, not about them).
-/

namespace Formalization
namespace SkaModel
namespace KidUndTwinWitness

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck KidParCheck KidParRobust KidHopTwinWitness

def witUnd : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 1 1 2⟩), (1, ⟨[], [], brn 0 3 4⟩), (2, ⟨[], [], hop [] 4⟩),
   (3, ⟨[], [], brn 0 5 6⟩), (4, ⟨[], [], brn 0 5 6⟩), (5, ⟨[], [], Termin.don 0⟩),
   (6, ⟨[], [], brn 0 7 8⟩), (7, ⟨[], [], Termin.don 99⟩), (8, ⟨[], [], Termin.don 0⟩)]

-- `TotInv`'s twelve clauses (`readsIn` false at `99` by design)
#guard clauses 2 witUnd == List.replicate 12 true ++ [false]
#guard (trace witUnd).map (·.1) == ["raw", "hops", "rub", "mid", "hops", "rub", "mid", "hops", "rub", "mid"]
-- raw: a DIRECT kid of level `2` at `7` (so `RawLevelOneReads`'s hypothesis, `Opt.kidAtR_of_deadN`)
#guard levelsK false mkOne 2 3 2 witUnd == [(7, 2, 1, true)]
-- the robust form with twins (the Prop's levels) raw and after `+remove-hops`, none from `+remove-useless-branching` on
#guard (trace witUnd).map (fun (p : String × List (Nat × Blob)) => (levelsR 3 4 2 p.2 false).all (·.2.2)) ==
  [true, true] ++ List.replicate 8 false
-- O50's `RubLoop` holds, and **the model's `+alias` keeps the bad block** on the loop's output (`ReadsLoop` false)
#guard rubLoopB witUnd
#guard aliasReads 2 witUnd == false

/-- **`Compiler.RubSafe`, executed** (track O50b): no reachable two-sided test whose sides pass nothing and are
different blocks with equal blobs (so `+remove-useless-branching` drops no jump of a reachable block). -/
def rubJumpsB (l : List (Nat × Blob)) : Bool :=
  let c := mkCtx l
  let R := reach c.a
  (blocks c.a).all fun (P, b) =>
    !R.getD P false ||
    match b.fin with
    | Termin.brn _ z o | Termin.brz _ z o | Termin.clq _ z o | Termin.eqq _ _ z o =>
      !(z.args.isEmpty && o.args.isEmpty && z.there != o.there && (getB c.a z.there).isSome &&
        getB c.a z.there == getB c.a o.there)
    | _ => true

/-- `Compiler.RubLoop`, executed: `rubJumpsB` at every map of the trace that `+remove-useless-branching` gets. -/
def rubJumpsLoopB (l : List (Nat × Blob)) : Bool :=
  (trace l).all fun (p : String × List (Nat × Blob)) => p.1 != "hops" || rubJumpsB p.2

-- `RubLoop` (this form) and `aliasReads` on `wits10`, `witHopTwin`, `witUnd`: it holds on `witHop` and `witMid`
#guard (wits10 ++ [(witHopTwin, 2), (witUnd, 2)]).map (fun (p : List (Nat × Blob) × Nat) =>
    (rubJumpsLoopB p.1, aliasReads p.2 p.1)) ==
  [(true, true), (false, true), (false, true), (false, true), (true, false), (false, false), (false, true),
   (false, false), (false, true), (false, false), (false, false), (false, false)]
-- (`RubLoop`, the robust form raw, the robust form at every map of the trace): wherever `RubLoop` and the raw
-- form hold, the robust form holds at every map (`PassKeeps (RobustKids N) RubSafe`, proved for
-- `+remove-useless-branching`: `Compiler.rubKeeps_robust`)
#guard (wits10 ++ [(witHopTwin, 2), (witUnd, 2)]).map (fun (p : List (Nat × Blob) × Nat) =>
    (rubJumpsLoopB p.1, (levelsR 3 4 p.2 p.1 false).all (·.2.2),
     (trace p.1).all fun (q : String × List (Nat × Blob)) => (levelsR 3 4 p.2 q.2 false).all (·.2.2))) ==
  [(true, true, true), (false, true, true), (false, true, true), (false, true, true), (true, false, false),
   (false, false, false), (false, true, true), (false, false, false), (false, true, true), (false, true, false),
   (false, true, false), (false, true, false)]

/-- **`Compiler.MidKeeps` for `RobustKids`, executed** on a trace: every `+remove-empty-middle` step from a map with
`TotInv` (its twelve clauses) and the robust form with twins gives the robust form. -/
def midKeepsB (n : Nat) (l : List (Nat × Blob)) (cp : Bool := false) : Bool :=
  let t := trace l
  (List.range (t.length - 1)).all fun i =>
    match t[i]?, t[i+1]? with
    | some (_, a), some (p, b) =>
      p != "mid" || !((clauses n a).take 12).all id || !(levelsR 3 4 n a false cp).all (·.2.2) ||
        (levelsR 3 4 n b false cp).all (·.2.2)
    | _, _ => true

-- every middle step of every hand witness keeps the robust form (`MidKeeps`, OPEN as a theorem)
#guard (wits10 ++ [(witHopTwin, 2), (witUnd, 2)]).all fun (p : List (Nat × Blob) × Nat) => midKeepsB p.2 p.1

end KidUndTwinWitness
end SkaModel
end Formalization
