import checks.Ska.KidSearchCheck

/-! # The parameter rule: a `~` argument agrees with every fact (track O48, TEST ONLY)

Track O44's four real straights (`checks/Ska/KidSearchCheck.lean`) have a bad block that no kid form covers.
Traced by hand on the smallest (formula 1 there, `realNoKid[0]`): the bad block `48: hop 53(29)` (`29`
defined nowhere) is the side `37 ≠ 0` of `55: brz 37 47 48`.  `37` is the parameter `1` of the join
`19 [38 37 8]`, whose edges come from `67: hop 19(~ ~ 10)` (`~`) and `32: hop 19(16 34 11)` (`34`); `34` is
the parameter `0` of the join `32 [34 11]`, whose edges come from `46: hop 32(25 17)` (`25`) and
`43: hop 32(~ 18)` (`~`); `46`'s one reachable predecessor `58` lies behind the side `25 = 0` of
`61: brn 25 58 57` (R1).  `+param-info` skips an edge that passes `~` and keeps the `has-imm` that the
other arguments agree on, so `+alias` knows `34 = 0` at `32`, then `37 = 0` at `19`, and `19 → 15 → 28 → 41
→ 55` is a chain of single predecessors: `55`'s test is decided, `48` is cut.  `Opt.Src` has no rule for a
join parameter (`behind`, `mov`, `meet` only), and `KidCopy`'s parameter clause asks `Src 32 34 0`.

The form executed here (`levelsK _ _ _ _ _ _ true`, `checks/Ska/KidKeptCheck.lean`): `knowM` gains the
PARAMETER rule (`pv`): `s` is the parameter `k` of a join `J ≠ 0` that dominates `q`, some kept edge into `J`
passes a register there, and every one that does leaves a block that knows it `= v`; `~` edges are skipped.
The verdict is taken at the LAST level (`kmax = 3`), whose excluded edges come from the old knowledge.  At
the FIRST level (`kmax = 1`) the rule is wrong: on `witTwoSig` it holds through the value edge `16 → 30`,
whose source `+alias` drops (`3` knows `1 = 0`), while `+alias` after the loop keeps a bad read.

Results (all `#guard`):
* the four real straights: covered raw, at every bad block;
* `wits10`: the form holds raw exactly where `aliasReads` holds, and so at every pass;
* soundness per map (the claim that `deadN_dropped` would make for the form): on every map of the trace
  of `wits10` and of the first three straights, no bad block the form covers is kept by the model's
  `+alias` run on that map (`soundK`; the model's `+alias` is too slow on bigger maps, so not on the
  fourth straight nor on the corpus);
* the corpus (1,076 raw straights, 7,628 maps, 535 (bad block, map) pairs): the form holds at every pass
  (`corpusK true 2 [] true`). -/

namespace Formalization
namespace SkaModel
namespace KidParCheck

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck

/-- The maps of the trace: raw, then after every pass. -/
def maps (l : List (Nat × Blob)) : List (List (Nat × Blob)) := (trace l).map (·.2)

/-- The blocks the model's `+alias` keeps when it runs on the map itself (`pick` the head). -/
def aliasKept (n : Nat) (l : List (Nat × Blob)) : Option (List Nat) :=
  let bl : LM Blob := ⟨l⟩
  (bbTopo (l.length + 10) bl).bind fun t0 =>
    (aliasM (fun l => l.headD 0) n bl (revCfg bl t0) t0).map fun r => r.2.l.map (·.1)

/-- Per map (`maps`: the trace's, raw and after every pass): `(the form holds, the bad blocks it covers
that the model's `+alias` on that map keeps)` (all it covers if that `+alias` fails). -/
def soundK (n : Nat) (maps : List (List (Nat × Blob))) : List (Bool × List Nat) :=
  maps.map fun l' =>
    let r := levelsK true mkOne 2 3 n l' true
    let cov := (r.filter (·.2.2.1 != 0)).map (·.1)
    (r.all (·.2.2.1 != 0), if cov.isEmpty then [] else match aliasKept n l' with
      | some ks => cov.filter ks.contains
      | none => cov)

-- the four real straights, raw: every bad block covered (O44: no kid at levels `1 .. 3` without the rule)
#guard realNoKid.all fun p => (levelsK true mkOne 2 3 p.1 (blks p) true).all fun (x : Nat × Nat × Nat × Bool) =>
  x.2.2.1 != 0
-- `wits10`, raw: the form holds exactly where `aliasReads` holds
#guard wits10.map (fun (l, n) => (levelsK true mkOne 2 3 n l true).all (·.2.2.1 != 0)) ==
  wits10.map fun (l, n) => aliasReads n l
#guard wits10.map (fun (l, n) => aliasReads n l) ==
  [true, true, true, true, false, false, true, false, true, false]
-- at the first level the rule covers `witTwoSig` (through the edge `16 → 30`), where `aliasReads` fails
#guard (levelsK true mkOne 2 1 2 witTwoSig true).all (·.2.2.1 != 0) && !aliasReads 2 witTwoSig
-- `wits10`, every map: the form holds at every pass exactly where `aliasReads` holds, and every block it
-- covers is dropped by `+alias` on that map
#guard wits10.map (fun (l, n) => (soundK n (maps l)).all (·.1)) == wits10.map fun (l, n) => aliasReads n l
#guard wits10.all fun (l, n) => (soundK n (maps l)).all (·.2.isEmpty)
-- the first three straights, every map (on the fourth, the model's `+alias` of the raw map does not end
-- in 15 minutes: `AInfo` is a function, and a lookup after nested `join-info`s calls both sides); the third takes
-- 78 s: the three in the full sweep `tools/sweeps/KidParCheck.lean` (re-run 2026-12-07: same), the first two here
#guard (realNoKid.take 2).all fun p => (soundK p.1 (maps (blks p))).all fun (x : Bool × List Nat) => x.1 && x.2.isEmpty
-- THE CORPUS (1,076 raw straights, every pass of every round: 7,628 maps, 535 (bad block, map) pairs): the
-- form holds at every one (about 7 minutes: the full sweep `tools/sweeps/KidParCheck.lean`, re-run 2026-12-07:
-- same); here the slice `data20`
#guard let r := corpusK true 2 (data20.map (·.idx)) true; (r.1, r.2.1, r.2.2.1, r.2.2.2.2.1) == (54, 384, 60, [])

end KidParCheck
end SkaModel
end Formalization
