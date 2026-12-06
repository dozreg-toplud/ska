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
is false on O10's witnesses `wit`, `witRun`, `witWalk`.  With `ReadsKept` (O12's guards in
`RawInvRegFold.lean`: on the 1,056 straights with no bad read after the loop trivially, on 19 of the
20 by the walk; 591 not run) this executes "`Gated` ⇒ `ReadsKept`" on 1,075 straights. -/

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

end RawInvRegGated
end SkaModel
end Formalization

open Formalization SkaModel RawInvRegCheck RawInvRegFold RawInvRegGated

-- the mugs the dump holds for the atoms `0` and `1`
#guard (Hoon.mugF (Nock.Noun.atom 0), Hoon.mugF (Nock.Noun.atom 1)) == (2046756072, 1901865568)

-- THE CHECK on the raw straights (immediates put back): `Gated` holds on all 1,076; 265 may-undefined
-- registers in 25 straights
#guard (let rs := data.map fun c => (c.idx, gatedL c.nargs (unmug c.blks), muL (unmug c.blks))
  (rs.length, (rs.filter fun r => !r.2.1).map (·.1), (rs.map (·.2.2)).sum, (rs.filter fun r => r.2.2 != 0).length)) ==
  (1076, [], 265, 25)

-- the same on the data as it is (no fact from an `%imm`): 7 straights fail
#guard ((data.filter fun c => !gatedL c.nargs c.blks).map (·.idx)) == [96, 116, 165, 550, 591, 867, 984]

-- after the model's structural loop (the input of the first `+alias`): `Gated` holds on all 1,076
#guard ((data.filter fun c => match structOut (unmug c.blks) with
    | some l' => !gatedL c.nargs l'
    | none => true).map (·.idx)) == []

-- O10's witnesses: `Gated` is false on all three (the read of the parameter whose `~` edge X10's rule
-- skips is not gated); on `witRun` and `witWalk` the model's and the pill's `+optimize` crash; `witMov`
-- (`+remove-hops`'s `%mov`, no `~`) is gated
#guard [gatedL 2 wit, gatedL 2 witRun, gatedL 1 witWalk, gatedL 1 witMov] == [false, false, false, true]
