import lemmas.Ska.Sock
import lemmas.Run.Model.Ska.CompTop

/-! # `+bake-need`, `+bake-need-ord`, `+need-fits` (track MOD, 2026-12-17)

The model of the arms `+bake-need` (Hoon line 3770 of `desk/lib/nock-compilation.hoon`), `+need-fits` (3817),
`+known-sock` (3835) and `+bake-need-ord` (3842), written from the Hoon on the types of the tree that builds (`Need`,
`NeedOrd`, `Sock`, `So.hed`, `So.tel`, `Ca.all`, `consNeed`, `consOrd`).  The old text (`lemmas/Ska/BakeNeed.lean`,
behind the old chain, which does not build) was TOTAL: it kept a `%lax` where the Hoon crashes and read the data of a
`%void` sock as `0`.  Here every crash of the Hoon is `none`, so the two differ exactly on a `%lax` (in the need, or
met by `+need-fits`) and on `+known-sock` of a `%void`.

Crash sites (each is `none` here, at the same place):
* `+need-fits`: `?>  ?=(^ ned)` (3822), reached exactly at a `%lax` whose noun is a cell with a cell head (the tag
  `%lax` is read as the head of a cell need: at an atom the arm answers no, and at a cell it goes into the head with
  the atom `%lax` for a need, where an atom answers no and a cell crashes).  The other two assertions (3826, 3831)
  hold of every need and of every shape.
* `+bake-need`: `%lax-in-a-shape` in the trap `all` (3791) and in the loop (3800); `+known-sock` of a `%void`
  (3838, read at 3793 and 3796).
* `+bake-need-ord`: `%lax-in-a-shape` (3850). -/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- `+need-fits` (Hoon line 3817) on a need: does a known noun have the structure the need asks of it?  `&` is
lazy: the tail is not read when the head answers no. -/
def needFits : Need → Noun → Option Bool
  | Need.none, _ => some true
  | Need.this _, _ => some true
  | Need.lax _ _ _ _, Noun.atom _ => some false
  | Need.lax _ _ _ _, Noun.cell (Noun.atom _) _ => some false
  | Need.lax _ _ _ _, Noun.cell (Noun.cell _ _) _ => Option.none
  | Need.pair _ _, Noun.atom _ => some false
  | Need.pair p q, Noun.cell a b => (needFits p a).bind fun x => if x then needFits q b else some false
  | Need.both _ _ _, Noun.atom _ => some false
  | Need.both _ h t, Noun.cell a b => (needFits h a).bind fun x => if x then needFits t b else some false

/-- `+need-fits` (Hoon line 3817) on a shape (the same gate: a shape has no register before the halves). -/
def ordFits : NeedOrd → Noun → Option Bool
  | NeedOrd.none, _ => some true
  | NeedOrd.this, _ => some true
  | NeedOrd.lax _ _, Noun.atom _ => some false
  | NeedOrd.lax _ _, Noun.cell (Noun.atom _) _ => some false
  | NeedOrd.lax _ _, Noun.cell (Noun.cell _ _) _ => Option.none
  | NeedOrd.pair _ _, Noun.atom _ => some false
  | NeedOrd.pair p q, Noun.cell a b => (ordFits p a).bind fun x => if x then ordFits q b else some false
  | NeedOrd.both _ _, Noun.atom _ => some false
  | NeedOrd.both h t, Noun.cell a b => (ordFits h a).bind fun x => if x then ordFits t b else some false

/-- `data:(known-sock j)` (Hoon line 3835): `none` on `%void`. -/
def knownData : Sock → Option Noun
  | Sock.mk _ d => some d
  | Sock.void => Option.none

/-- The test of a node of `+bake-need` and of `+bake-need-ord` (Hoon lines 3782 to 3785, 3848): a sock that is not
`%void`, wholly known, whose data fits.  `?&` is lazy: `+need-fits` is read only at a wholly known sock. -/
def bakeTest (fits : Noun → Option Bool) : Sock → Option Bool
  | Sock.mk c d => if Ca.all c then fits d else some false
  | Sock.void => some false

/-- The trap `all` of `+bake-need` (Hoon lines 3788 to 3798): the registers of a part that is baked whole, each with
the known noun at its place, put on the front of `imm`. -/
def bakeAll : Need → Sock → List (Nat × Noun) → Option (List (Nat × Noun))
  | Need.lax _ _ _ _, _, _ => Option.none
  | Need.none, _, imm => some imm
  | Need.this r, j, imm => (knownData j).map fun d => (r, d) :: imm
  | Need.pair p q, j, imm => (bakeAll p (So.hed j) imm).bind fun i => bakeAll q (So.tel j) i
  | Need.both r h t, j, imm =>
    (knownData j).bind fun d => (bakeAll h (So.hed j) ((r, d) :: imm)).bind fun i => bakeAll t (So.tel j) i

/-- The loop of `+bake-need` (Hoon lines 3780 to 3814), `k` the sock taken down with the walk. -/
def bakeGo : Need → Sock → List (Nat × Noun) → Option (Need × List (Nat × Noun))
  | Need.none, k, imm =>
    (bakeTest (needFits Need.none) k).bind fun fit =>
      if fit then (bakeAll Need.none k imm).map fun i => (Need.none, i) else some (Need.none, imm)
  | Need.this r, k, imm =>
    (bakeTest (needFits (Need.this r)) k).bind fun fit =>
      if fit then (bakeAll (Need.this r) k imm).map fun i => (Need.none, i) else some (Need.this r, imm)
  | Need.lax g r h t, k, imm =>
    (bakeTest (needFits (Need.lax g r h t)) k).bind fun fit =>
      if fit then (bakeAll (Need.lax g r h t) k imm).map fun i => (Need.none, i) else Option.none
  | Need.pair p q, k, imm =>
    (bakeTest (needFits (Need.pair p q)) k).bind fun fit =>
      if fit then (bakeAll (Need.pair p q) k imm).map fun i => (Need.none, i) else
      (bakeGo p (So.hed k) imm).bind fun l =>
        (bakeGo q (So.tel k) l.2).map fun r => (consNeed l.1 r.1, r.2)
  | Need.both r h t, k, imm =>
    (bakeTest (needFits (Need.both r h t)) k).bind fun fit =>
      if fit then (bakeAll (Need.both r h t) k imm).map fun i => (Need.none, i) else
      (bakeGo h (So.hed k) imm).bind fun a =>
        (bakeGo t (So.tel k) a.2).map fun b =>
          match consNeed a.1 b.1 with
          | Need.pair x y => (Need.both r x y, b.2)
          | _ => (Need.this r, b.2)

/-- **`+bake-need`** (Hoon line 3770): the need without the leaves inside what the bell knows of the subject, and
the registers to load with their values (`$baked`, the list in the Hoon's order: each put on the front). -/
def bakeNeed (ned : Need) (know : Sock) : Option (Need × List (Nat × Noun)) := bakeGo ned know []

/-- **`+bake-need-ord`** (Hoon line 3842): `+bake-need` for a shape. -/
def bakeNeedOrd : NeedOrd → Sock → Option NeedOrd
  | NeedOrd.none, k =>
    (bakeTest (ordFits NeedOrd.none) k).bind fun _ => some NeedOrd.none
  | NeedOrd.this, k =>
    (bakeTest (ordFits NeedOrd.this) k).bind fun fit => some (if fit then NeedOrd.none else NeedOrd.this)
  | NeedOrd.lax h t, k =>
    (bakeTest (ordFits (NeedOrd.lax h t)) k).bind fun fit => if fit then some NeedOrd.none else Option.none
  | NeedOrd.pair p q, k =>
    (bakeTest (ordFits (NeedOrd.pair p q)) k).bind fun fit =>
      if fit then some NeedOrd.none else
      (bakeNeedOrd p (So.hed k)).bind fun l => (bakeNeedOrd q (So.tel k)).map fun r => Compiler.consOrd l r
  | NeedOrd.both h t, k =>
    (bakeTest (ordFits (NeedOrd.both h t)) k).bind fun fit =>
      if fit then some NeedOrd.none else
      (bakeNeedOrd h (So.hed k)).bind fun a => (bakeNeedOrd t (So.tel k)).map fun b =>
        match Compiler.consOrd a b with
        | NeedOrd.pair x y => NeedOrd.both x y
        | _ => NeedOrd.this

end Comp
end SkaModel
end Formalization
