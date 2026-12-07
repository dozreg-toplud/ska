import checks.Ska.KidMeetTwinWitness

/-! # Kids whose levels exclude no edge out of a twin test (track O44, TEST ONLY)

Track O43 found that no per-pass form that the raw `KidPass` implies can work (`witMeetTwin`,
`checks/Ska/KidMeetTwinWitness.lean`): its bad block `11` is a kid only at level `2` raw, and that level
rests on the exclusion of the edge `6 → 9`, out of a re-test `6` whose two sides `9`, `10` are EQUAL blobs.
`+remove-useless-branching` collapses such a test into a `%hop` to one side (here the side it had decided
against), so the exclusion does not survive the pass, and the model's `+alias` keeps `11`.

The form executed here (O44, aim 2): O40's kept-edge levels (`levelsK`) with the flag `tw` on, so that a
DECIDED test whose two sides are equal blobs (`twinAt`) excludes no edge at any level (the edges out of a
block dominated by a kid of the level are still excluded).  Level `1` excludes nothing, so a raw level-`1`
kid at every bad block (O43's `Compiler.RawLevelOneReads` hypothesis) gives the form raw.

Results (all `#guard`):
* on the ten hand witnesses the form holds at EVERY pass exactly where the model's `+alias` keeps
  `ReadsIn` on the loop's output (`aliasReads`): `witHop`, `witRub`, `witGuard`, `witOpen`, `witOne`,
  `witCopyTwin` (level `2` at every pass: it needs no twin exclusion), and fails at every pass, raw
  included, on `witMid`, `witSkip`, `witTwoSig` and `witMeetTwin`;
* on the corpus (O3's 1,076 raw straights, every pass of every round) it holds, at level `1`
  (`corpusK true`, the same tuple as `corpusK false`). -/

namespace Formalization
namespace SkaModel
namespace KidTwinFreeCheck

open Nock Compiler Opt RawInvRegCheck KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck KidRubWitness
  KidKeptCheck KidMeetTwinWitness

-- the ten witnesses: (the form holds at every pass, `aliasReads`)
#guard wits10.map (fun (l, n) => ((perPassK true mkOne 2 n l).all (·.1), aliasReads n l)) ==
  [(true, true), (true, true), (true, true), (true, true), (false, false), (false, false), (true, true),
   (false, false), (true, true), (false, false)]
-- `witCopyTwin` at level `2` at every pass; `witOpen` and `witOne` go from level `1` to `2` at the first
-- `+remove-useless-branching`
#guard perPassK true mkOne 2 2 witCopyTwin == List.replicate 10 (true, 2, true)
#guard [(witOpen, 2), (witOne, 2)].map (fun (l, n) => (perPassK true mkOne 2 n l).map (·.2.1)) ==
  [[1, 1, 2, 2, 2, 2, 2], [1, 1] ++ List.replicate 8 2]
-- `witMeetTwin`: no kid at any level, raw included (its level-`2` kid rests on the twin test `6`)
#guard (levelsK true mkOne 2 3 2 witMeetTwin).map (·.2.2.1) == [0]
#guard (levelsK false mkOne 2 3 2 witMeetTwin).map (·.2.2.1) == [1]
-- the corpus, every pass of every round
-- (on all 1,076: `(1076, 7628, 535, 1, [], [])`, the full sweep: `tools/sweeps/KidTwinFreeCheck.lean`, re-run
-- 2026-12-07: same); here the slice `data20`
#guard corpusK true 2 (data20.map (·.idx)) == (54, 384, 60, 1, [], [])

end KidTwinFreeCheck
end SkaModel
end Formalization
