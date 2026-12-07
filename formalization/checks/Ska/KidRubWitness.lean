import checks.Ska.KidSigCheck

/-! # `+remove-useless-branching` breaks the pass form: `witCopyTwin` (track O38, TEST ONLY)

O36's open `Compiler.PassKeepsKid` asks that `+remove-useless-branching` and `+remove-empty-middle`
keep O33's pass form `Opt.KidPass` on every block map with `TotInv`.  It is FALSE for
`+remove-useless-branching`: `witCopyTwin` has the raw invariant (`clauses`: every clause of `TotInv`
true, `readsIn` false at `99` by design), the pass form holds raw and after `+remove-hops`, and it fails
right after `+remove-useless-branching` (`perPassG mkOne 2`, O33's executed `KidPass`); the next
`+remove-empty-middle` restores it, and `+alias` drops the bad blocks after the loop.

The map (registers `0`, `1` are arguments, `5` the join parameter, `99` defined nowhere):
* `0` tests `0`: `1` (side `0 = 0`) passes `~` into the join `5`; `2` tests `1`, and `3` (side `1 = 0`)
  passes `1` into `5`.
* `5` (parameter `5`) tests `5`: `6` (side `5 = 0`) tests `5` again, so its side `9` is a DIRECT kid and
  `9`'s hop into `8` is excluded at level `1`; `7` (side `5 = 1`) hops into `8`.
* `8` tests `0`; its side `12` (`0 = 1`) tests `5`, with the equal blobs `13`, `14` (`%don 99`).
  `12` knows `5 = 1` (the meet at `8`, whose one kept edge leaves `7`), so `13` (side `5 = 0`) is a DIRECT
  kid (level `2`); `14` (side `5 = 1`) is a COPY kid: the value edge from `3` knows `1 = 0`, the `~`
  edge from `1` is guarded at `14` by the side `12` of `8`'s test of `0` (`1` knows `0 = 0`).
* `+remove-useless-branching` makes `12` a `%hop ~ 13`.  No block dominating `13` is a kid then:
  `12`, `8`, `5`, `0` know nothing that decides a test, and `7`, the side of `5`'s test that the value
  edge decides against, does not dominate `13`: the path through `9 → 8` avoids it, although that
  edge is excluded.

This is the case `Opt.kr_twin_kid` leaves open (the twin `14` is a COPY kid through the collapsed test).
A form whose kids dominate over the KEPT edges only (paths that avoid the excluded edges) would have
`7` as a COPY kid of `13` here.
-/

namespace Formalization
namespace SkaModel
namespace KidRubWitness

open Nock Compiler Opt RawInvRegCheck KidGateCheck KidLoopWitness KidPassCheck KidSigCheck

def witCopyTwin : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], hop [none] 5⟩), (2, ⟨[], [], brn 1 3 4⟩),
   (3, ⟨[], [], hop [some 1] 5⟩), (4, ⟨[], [], Termin.don 0⟩),
   (5, ⟨[5], [], brn 5 6 7⟩), (6, ⟨[], [], brn 5 10 9⟩), (9, ⟨[], [], hop [] 8⟩), (10, ⟨[], [], Termin.don 0⟩),
   (7, ⟨[], [], hop [] 8⟩), (8, ⟨[], [], brn 0 11 12⟩), (11, ⟨[], [], Termin.don 0⟩),
   (12, ⟨[], [], brn 5 13 14⟩), (13, ⟨[], [], Termin.don 99⟩), (14, ⟨[], [], Termin.don 99⟩)]

-- the raw invariant: every clause but `readsIn` (`99`)
#guard clauses 2 witCopyTwin == List.replicate 12 true ++ [false]
-- the pass form raw: `13` DIRECT at level `2`, `14` COPY at level `1`
#guard levelsG mkOne 2 3 2 witCopyTwin == [(13, 2, 1), (14, 1, 2)]
-- per pass: it holds raw and after `+remove-hops`, FAILS after `+remove-useless-branching` (`13` has no
-- kid), and holds again after `+remove-empty-middle`
#guard (trace witCopyTwin).map (·.1) == ["raw", "hops", "rub", "mid", "hops", "rub", "mid", "hops", "rub", "mid"]
#guard perPassG mkOne 2 2 witCopyTwin == [(true, 2), (true, 2), (false, 0)] ++ List.replicate 7 (true, 2)
#guard ((trace witCopyTwin).map fun (_, l') => levelsG mkOne 2 3 2 l').take 3 ==
  [[(13, 2, 1), (14, 1, 2)], [(13, 2, 1), (14, 1, 2)], [(13, 0, 0)]]
-- the model's `+alias` still drops every block that reads `99` after the loop
#guard aliasReads 2 witCopyTwin

end KidRubWitness
end SkaModel
end Formalization
