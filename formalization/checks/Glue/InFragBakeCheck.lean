import checks.Ska.SoftAgreeCheck

/-! # `LinkedLeft.inFrag` at the classes `FM15`, `FN15`, EXECUTED (track T7, 2026-12-07, TEST ONLY)

The top `Glue.full17_linked` asks `hK : ClassLeavesH CSet libP FM FN` and `hL.inFrag` at ONE pair of
classes `FM`, `FN` (free in the top).  The only n-ary class with proved raw contracts is `FN15 CSet
libP` (`Glue/Assemble15.lean`) = `FragXN ∪ PlainCallsN ∪ NoNary`: each of its parts asks NOTHING BAKED,
`∀ ned, bake ned = (ned, [])` (`FragXN`, `PlainNC`; `NoNary` is empty).  `inFrag.inFragN` asks the class
at every bell where the no-ring reference `refDH CSet (noRingD (DOf tabOf)) snP .. b false`
(`refD`: `finishLFC` at the table's environment, shape and bake `bakeNeed · b.less`) answers.

Here, at the 241 keys of the 73 one-poke tables of `tabdump.py` (`TabModelData`, the compiler's final
data, as `SoftAgreeCheck.lean`), the no-ring reference is evaluated (`refK (envK ks false ..)`: the
ring reference `finishLFCR` at an environment with no ring is `finishLFC`), and the bake is tested at
ONE need, `nedOf cape` (a register at every leaf of the bell's cape): if `bakeNeed` bakes a register
there, `bake ned ≠ (ned, [])` and the bell is in no part of `FN15`.

Codes per key: `0` the reference does not answer (`inFragN` is not asked), `1` it answers and nothing is
baked at `nedOf cape`, `2` it answers and something is baked (`inFragN` FAILS at `FN15` there).
-/

namespace Formalization.SkaModel.SccLoop.InFragBakeCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck

/-- A register at every leaf of a cape. -/
def nedOf : Cape → Need
  | Cape.cell p q => Need.pair (nedOf p) (nedOf q)
  | _ => Need.this 0

def keyCode (ks : List Key) (k : Key) : Nat :=
  match k.bell.less with
  | Sock.mk cape data =>
    match refK (envK ks false k.bell) k with
    | none => 0
    | some _ => if (bakeNeed (nedOf cape) (Sock.mk cape data)).2.isEmpty then 1 else 2
  | Sock.void => 0

def codes : List Nat := (cases.filterMap decCase).map (fun ks => ks.map (keyCode ks)) |>.flatten

/-- Per case: its name and, per key with code `2`, the lengths of the dumped inlined nomm and bell,
and the inlined nomm. -/
def bad : List (String × Nat × Nat × String) :=
  (cases.filterMap fun c => (decCase c).map fun ks =>
    ((ks.zip c.keys).filter fun p => keyCode ks p.1 == 2).map fun p => (c.nam, p.2.inl.length, p.2.bell.length, p.2.inl)).flatten

-- THE CHECK: of 241 keys the no-ring reference answers at 87 (as in `SoftAgreeCheck`: 87 where both
-- models answer), and at 69 of them `bakeNeed` bakes a register of `nedOf cape`: `inFragN` FAILS at
-- `FN15` there.  Nothing is baked at the other 18.
#guard (codes.length, (codes.filter (· == 0)).length, (codes.filter (· == 1)).length,
  (codes.filter (· == 2)).length) = (241, 154, 18, 69)
-- the smallest such key (shortest dumped inlined nomm): case `hm2`, a constant `[1 ..]`
#guard ((bad.mergeSort (fun a b => a.2.1 ≤ b.2.1)).take 1).map (fun x => (x.1, x.2.2.2)) =
  [("hm2", "[1 [1717658988 [98 [111 0]]]]")]
-- the cases (of 73) with such a key
#guard (bad.map (·.1)).eraseDups.length = 33

end Formalization.SkaModel.SccLoop.InFragBakeCheck
