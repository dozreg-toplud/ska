import lemmas.Total.OptPasses
import lemmas.Total.OptPickRoot

/-!
# Audit of the choice of `+alias` (track TOT, run thirty): the block on which the head of the list is not the Hoon's

THE BLOCK (hand-built; NOT single assignment: the register `b` is assigned twice).  `n-args` 3, one block `0`:

    [%con 0 2 a]  [%con 0 1 b]  [%con 1 2 b]  [%con 0 2 7]   [%don 7]

After the first three ops `hed-of` of register `0` is `{a b}` (put in that order) and `tel-of` of register `2` is
`{a b}`, so the fourth `%con` finds the intersection `{a b}` and renames `7` to the choice from it.

EXECUTED on the real `+alias` (the library of this head run from source, `T/t30/hoon/drv.hoon`, output
`out.txt`): the pass keeps the first three ops and ends in

    (a, b) = (4, 5): [%don 5]     (a, b) = (5, 4): [%don 5]     (a, b) = (8, 9): [%don 8]     (a, b) = (9, 8): [%don 8]

and `(mor 4 5)` is false, `(mor 8 9)` is true: the root of the treap of the set, whatever the order of the puts.
The head of the model's list is the LAST register put in, `b`: `4` at `(5, 4)` and `9` at `(8, 9)`, NOT the
Hoon's.  `pickH` gives the Hoon's four.  The real `+optimize` on the straight `[[%this ~] 3 blocks]` at `(4, 5)`
and `(5, 4)` returns the block `[~ [[%con 0 1 5] [%con 1 2 5] ~] [%don 5]]` and `[~ [[%con 0 2 5] ~] [%don 5]]`;
`optimizeH` gives the same two.

On a single-assignment straight no such set arises (BY READING, not proved, not needed): every `%con` puts a
fresh register into one `hed-of` and one `tel-of` only when their intersection is empty, the joins intersect, so
`hed-of` of a register and `tel-of` of a register never share two members; the set of an immediate has one member
on any input (`%imm` puts only into an empty set).  That is why the rows on real code never showed the difference.
-/

namespace Formalization.SkaModel.Total.AuditOptPick

open Nock Formalization.SkaModel Formalization.SkaModel.Total Formalization.SkaModel.Opt
open Formalization.SkaModel.Raw.RawStGenCheck

/-- The block. -/
def twoBl (a b : Nat) : TM Blob :=
  HoonMap.put HoonMap.empty 0
    ⟨[], [Pole.con 0 2 a, Pole.con 0 1 b, Pole.con 1 2 b, Pole.con 0 2 7], Termin.don 7⟩

/-- The model of `+alias` at a choice, on the block: the folded flag and block `0` of the result. -/
def run (pick : List Nat → Nat) (a b : Nat) : Option (Bool × Option Blob) :=
  (aliasM pick 3 (twoBl a b) (revCfg (twoBl a b) [0]) [0]).map fun r => (r.1, HoonMap.get r.2 0)

/-- What the real `+alias` returned: not folded, the first three ops, `[%don k]`. -/
def real (a b k : Nat) : Option (Bool × Option Blob) :=
  some (false, some ⟨[], [Pole.con 0 2 a, Pole.con 0 1 b, Pole.con 1 2 b], Termin.don k⟩)

-- the model at the Hoon's choice is the real `+alias` on the four
#guard run pickH 4 5 == real 4 5 5
#guard run pickH 5 4 == real 5 4 5
#guard run pickH 8 9 == real 8 9 8
#guard run pickH 9 8 == real 9 8 8
-- the model at the head of the list is NOT, on two of the four (it names the last register put in)
#guard run (fun l => l.headD 0) 4 5 == real 4 5 5
#guard run (fun l => l.headD 0) 5 4 == real 5 4 4
#guard run (fun l => l.headD 0) 5 4 != real 5 4 5
#guard run (fun l => l.headD 0) 8 9 == real 8 9 9
#guard run (fun l => l.headD 0) 8 9 != real 8 9 8
#guard run (fun l => l.headD 0) 9 8 == real 9 8 8
-- `(mor 4 5)` is false and `(mor 8 9)` is true, as the real `+mor` printed
#guard morN 4 5 == false
#guard morN 8 9 == true

/-- The model of `+optimize` on the straight of the block: block `0` of the result. -/
def opt (a b : Nat) : Option (Option Blob) :=
  (optimizeH 100 100 ⟨NeedOrd.this, 3, twoBl a b⟩).map fun s => HoonMap.get s.blocks 0

-- the real `+optimize` on the two
#guard opt 4 5 == some (some ⟨[], [Pole.con 0 1 5, Pole.con 1 2 5], Termin.don 5⟩)
#guard opt 5 4 == some (some ⟨[], [Pole.con 0 2 5], Termin.don 5⟩)

end Formalization.SkaModel.Total.AuditOptPick

open Formalization.SkaModel.Total in
#check @pickH_mem
open Formalization.SkaModel.Total in
#check @pickH_root
open Formalization.SkaModel.Total in
#check @pickH_eq_pickR
#print axioms Formalization.SkaModel.Total.pickH_mem
#print axioms Formalization.SkaModel.Total.pickH_root
#print axioms Formalization.SkaModel.Total.pickH_eq_pickR
