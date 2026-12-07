import checks.Sweep
import checks.Ska.RawInvRegFold
import lemmas.Ska.OptGated
import lemmas.Hoon.Mug

/-! # `Gated` EXECUTED on the 1,076 raw straights (track O17, TEST ONLY)

`Opt.Gated n bl` (`lemmas/Ska/OptGated.lean`) is the author's gating rule over the facts of the fold
of `+alias` (`Opt.foldRun false`): every register a fold-live block reads for real is not
may-undefined, or each of its cases (the literals at a feasible jump that passes `~`, copied through
the join's parameters) is contradicted by the block's facts on a register that is itself defined
there; and no read of a fold-live block names a register defined nowhere (O8's clause).

The dump replaces noun payloads by their mugs, `%imm` included; the straights the compiler makes
hold the atoms.  The guards run on the data with `%imm (mug 0)` / `%imm (mug 1)` put back to
`%imm 0` / `%imm 1` (`unmug`; the two mugs are pinned by `mugF`), and once on the data as it is,
which shows what the facts of `%imm 0` / `%imm 1` do.

**Result.**  `Gated` holds on ALL 1,076 raw straights (with the immediates), and on the output of the
model's structural loop on all 1,076.  265 registers in 25 straights are may-undefined.  Without the
immediates 7 straights fail (96, 116, 165, 550, 591, 867, 984: a `%hde` reading a parameter whose `~`
side is the first side of a `%brz`; the gate is the second side, which refines only a loobean).  It
is false on O10's witnesses `wit`, `witRun`, `witWalk`, and true on their gated versions `witRunG`,
`witWalkG`, where `ReadsLoop` holds and the model's `+optimize` returns.  With `ReadsKept` (O12's guards in
`RawInvRegFold.lean`: on the 1,056 straights with no bad read after the loop trivially, on 19 of the
20 by the walk; 591 not run) this executes "`Gated` ⇒ `ReadsKept`" on 1,075 straights; the walk is rerun here on the 19 with the
real immediates (O12 ran it on the mugs, where `+alias` has fewer facts): same result. -/

namespace Formalization
namespace SkaModel
namespace RawInvRegGated

open Nock Opt RawInvRegCheck RawInvRegFold

/-- `%imm` of the mug of `0` / `1` back to the atom. -/
def unmugP : Pole → Pole
  | Pole.imm (Noun.atom a) d =>
    if a == Hoon.mugF (Noun.atom 0) then Pole.imm (Noun.atom 0) d
    else if a == Hoon.mugF (Noun.atom 1) then Pole.imm (Noun.atom 1) d
    else Pole.imm (Noun.atom a) d
  | p => p

def unmug (l : List (Nat × Blob)) : List (Nat × Blob) :=
  l.map fun (o, b) => (o, { b with body := b.body.map unmugP })

/-- `Gated` on a block list. -/
def gatedL (n : Nat) (l : List (Nat × Blob)) : Bool := gatedB n (⟨l⟩ : LM Blob)

/-- The may-undefined registers of a block list. -/
def muL (l : List (Nat × Blob)) : Nat := (muOf (⟨l⟩ : LM Blob)).length

/-- **`witRun` with a gate** (two arguments): the join `6` of `4` (`~`, after `r1 = 0`) and `5` (`r1`)
re-tests `r1` before it reads `r2`, so the read sits on the side `r1 = 1`, which contradicts the case
of the `~` edge.  `Gated` holds, and `+remove-useless-branching`'s refinement (as in `witRun`) now
decides the re-test first. -/
def witRunG : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.brn 1 ⟨[], 3⟩ ⟨[], 9⟩⟩),
    (2, ⟨[], [], Termin.brn 1 ⟨[], 3⟩ ⟨[], 9⟩⟩), (3, ⟨[], [], Termin.brn 1 ⟨[], 4⟩ ⟨[], 5⟩⟩),
    (4, ⟨[], [], Termin.hop ⟨[none], 6⟩⟩), (5, ⟨[], [], Termin.hop ⟨[some 1], 6⟩⟩),
    (6, ⟨[2], [], Termin.brn 1 ⟨[], 11⟩ ⟨[], 12⟩⟩), (11, ⟨[], [], Termin.don 0⟩),
    (12, ⟨[], [], Termin.brn 2 ⟨[], 7⟩ ⟨[], 8⟩⟩), (7, ⟨[], [], Termin.hop ⟨[some 50], 10⟩⟩),
    (8, ⟨[], [], Termin.hop ⟨[some 0], 10⟩⟩), (9, ⟨[], [], Termin.don 1⟩), (10, ⟨[3], [], Termin.don 3⟩)]

/-- **`witWalk` with a gate** (two arguments, `r1` the outer condition): the `~` edge `11` is the side
`r1 = 1` of `8`, the value edge `1` lies below the `%clq` of the side `r1 = 0`, and the join `3`
re-tests `r1` before `13` reads `r2`.  `+alias` folds the `%clq` (`r4` is the atom `5`), so `r2` takes
nothing, as in `witWalk`; but then `3` has the one predecessor `11`, `r1` is `1` there and the re-test
is folded first. -/
def witWalkG : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 8⟩ ⟨[], 9⟩⟩), (9, ⟨[], [], Termin.bom none⟩),
    (8, ⟨[], [Pole.imm (A 5) 4], Termin.brn 1 ⟨[], 10⟩ ⟨[], 11⟩⟩), (10, ⟨[], [], Termin.clq 4 ⟨[], 1⟩ ⟨[], 12⟩⟩),
    (1, ⟨[], [], Termin.hop ⟨[some 0], 3⟩⟩), (12, ⟨[], [], Termin.don 0⟩), (11, ⟨[], [], Termin.hop ⟨[none], 3⟩⟩),
    (3, ⟨[2], [], Termin.brn 1 ⟨[], 13⟩ ⟨[], 14⟩⟩), (13, ⟨[], [], Termin.brn 2 ⟨[], 15⟩ ⟨[], 16⟩⟩),
    (15, ⟨[], [], Termin.don 0⟩), (16, ⟨[], [], Termin.hop ⟨[some 50], 7⟩⟩), (14, ⟨[], [], Termin.hop ⟨[some 0], 7⟩⟩),
    (7, ⟨[3], [], Termin.don 3⟩)]

end RawInvRegGated
end SkaModel
end Formalization

open Formalization SkaModel RawInvRegCheck RawInvRegFold RawInvRegGated

-- the mugs the dump holds for the atoms `0` and `1`
#guard (Hoon.mugF (Nock.Noun.atom 0), Hoon.mugF (Nock.Noun.atom 1)) == (2046756072, 1901865568)

-- THE CHECK on the raw straights (immediates put back): `Gated` holds on all 1,076; 265 may-undefined
-- registers in 25 straights (none of them the product of a `%mov`: every `%mov` of a may-undefined
-- register sits where it is defined; with `%mov` a move whatever its block shows, 9 straights fail)
-- (The three sweeps below on all 1,076 with `data`, 107 s: `(1076, [], 265, 25)`, the 7, `[]`, are in
-- `tools/sweeps/RawInvRegGated.lean`, track T5, 2026-12-07, last run: all same; kept here: `dataG`, every 20th
-- straight and the 7 that fail as they are.)
def Formalization.SkaModel.RawInvRegGated.dataG : List Case :=
  (data.zipIdx.filter fun (c, i) => i % 20 == 0 || [96, 116, 165, 550, 591, 867, 984].contains c.idx).map (·.1)
#guard (let rs := dataG.map fun c => (c.idx, gatedL c.nargs (unmug c.blks), muL (unmug c.blks))
  (rs.length, (rs.filter fun r => !r.2.1).map (·.1), (rs.map (·.2.2)).sum, (rs.filter fun r => r.2.2 != 0).length)) ==
  (61, [], 26, 9)

-- the same on the data as it is (no fact from an `%imm`): 7 straights fail
#guard ((dataG.filter fun c => !gatedL c.nargs c.blks).map (·.idx)) == [96, 116, 165, 550, 591, 867, 984]

-- after the model's structural loop (the input of the first `+alias`): `Gated` holds on all 1,076
#guard ((dataG.filter fun c => match structOut (unmug c.blks) with
    | some l' => !gatedL c.nargs l'
    | none => true).map (·.idx)) == []

-- O10's witnesses: `Gated` is false on all three (the read of the parameter whose `~` edge X10's rule
-- skips is not gated); on `witRun` and `witWalk` the model's and the pill's `+optimize` crash; `witMov`
-- (`+remove-hops`'s `%mov`, no `~`) is gated
#guard [gatedL 2 wit, gatedL 2 witRun, gatedL 1 witWalk, gatedL 1 witMov] == [false, false, false, true]

-- `Gated` ⇒ `ReadsKept` on the REAL immediates (O12's walk ran on the mugs, where `+alias` has fewer
-- facts): on the 19 straights with a bad read after the structural loop (591 left out: the walk takes
-- over 15 minutes), the walk of the model's `+alias` returns, `ReadsKept` holds, and it drops exactly
-- the bad blocks, for the first and the last member as the pick, and every fold-dead block of the
-- loop's output (`Compiler.GatedWalkLive` executed there); the other 1,056 have no bad read
-- after the loop (O12's guard in `RawInvRegFold.lean`; the loop does not read immediates)
#guard (let rs := (data.filter fun c => kept19.contains c.idx).map fun c =>
    (c.idx, keptInfo (fun l => l.headD 0) c.nargs (unmug c.blks), (keptInfo (fun l => l.getLastD 0) c.nargs (unmug c.blks)).2.2.2.2.1)
  (rs.length, (rs.filter fun (_, k, d') => !(k.1 && k.2.1 && k.2.2.2.1.isEmpty && k.2.2.1 == k.2.2.2.2.1 &&
    d' == k.2.2.2.2.1 && k.2.2.2.2.2.all k.2.2.2.2.1.contains)).map (·.1))) == (19, [])

-- O10's witnesses made GATED: the raw invariant but `ReadsIn` (clause 12 of `RawInvRegCheck.clauses`),
-- `Gated`, the walk returns with `ReadsKept`, the model's `+optimize` returns (3 blocks): the gate is
-- what `witRun` and `witWalk` lack
#guard (([(witRunG, 2), (witWalkG, 2)] : List (List (Nat × Blob) × Nat)).map fun p =>
  (clauses p.2 p.1, gatedL p.2 p.1, (keptInfo (fun l => l.headD 0) p.2 p.1).1,
    (keptInfo (fun l => l.headD 0) p.2 p.1).2.1,
    ((Formalization.SkaModel.OptRingCheck.run p.2 p.1 : Option (List (Nat × Blob)))).map List.length)) ==
  [(List.replicate 12 true ++ [false], true, true, true, some 3), (List.replicate 12 true ++ [false], true, true, true, some 3)]
