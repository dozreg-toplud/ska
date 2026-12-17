import checks.Mod.Decode
import lemmas.Ska.SccLoopPessData

/-! # Track MOD: the arm `+coerce-soft` against its dumped calls (`PessData`)

`coerceSoftM` of `lemmas/Run/Model/Ska/CoerceSoftArm.lean` on the eight dumped calls of `+coerce-soft` (`CsRec`:
the bell, `u.pessimized`, `ned.bak`, the block, the counters, the ring; the product's need and block, the counters
after, the blocks emitted).  The decoder's text was `lemmas/Ska/SccLoopPessCheck.lean` (behind the old chain).

THE DUMP IS OLD: `lemmas/Ska/SccLoopPessData.lean` was written on 2026-12-01, before the relink of 2026-12-15 to the
flat lazy need.  Its `CsRec` (the arm's own inputs and outputs) are still in the layout of today's types and are
compared here.  Its `DoneRec` (the whole pessimized compile, with `laz`) are in the old layout of `need-lazy` and do
not decode: the pessimized `finish` as a whole (``(finish `need-pessimized)``) has NO record at the current compiler
(see the report of track MOD). -/

namespace Formalization.SkaModel.Mod.Pess

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Mod
open Formalization.SkaModel.SccLoop.PessData
open Formalization.Compiler Formalization.Hoon

/-- The table of shared nodes: entries in order, `N ` an atom, `i.j ` the cell of the entries `i`
and `j`. -/
def shareTab (s : String) : Array Noun :=
  (s.foldl (fun (st : Array Noun × Nat × Option Nat) c =>
    if c.isDigit then (st.1, st.2.1 * 10 + (c.toNat - 48), st.2.2)
    else if c == '.' then (st.1, 0, some st.2.1)
    else (st.1.push (match st.2.2 with
      | none => A st.2.1
      | some i => C (st.1.getD i (A 0xbad)) (st.1.getD st.2.1 (A 0xbad))), 0, none)) (#[], 0, none)).1

/-- The state of `nounOfT`: the open brackets with their items (last first), the number being
read, and whether it is a `#k`. -/
structure PS where
  stack : List (List Noun)
  cur : Option Nat
  isRef : Bool

/-- A noun from its compact syntax (atoms in decimal, cells `[h t]`), with `#k` the entry `k` of
the table. -/
def nounOfT (tab : Array Noun) (s : String) : Noun :=
  let flush (st : PS) : PS :=
    match st.cur with
    | none => st
    | some n =>
      let x := if st.isRef then tab.getD n (A 0xbad) else A n
      match st.stack with
      | top :: rest => ⟨(x :: top) :: rest, none, false⟩
      | [] => ⟨[[x]], none, false⟩
  let close (items : List Noun) : Noun :=
    match items with
    | [] => A 0xbad
    | x :: rest => rest.foldl (fun r y => C y r) x
  let step (st : PS) (c : Char) : PS :=
    if c.isDigit then { st with cur := some (st.cur.getD 0 * 10 + (c.toNat - 48)) }
    else if c == '#' then { st with isRef := true }
    else
      let st := flush st
      if c == '[' then { st with stack := [] :: st.stack }
      else if c == ']' then
        match st.stack with
        | top :: next :: rest => { st with stack := (close top :: next) :: rest }
        | _ => st
      else st
  match (flush (s.foldl step ⟨[[]], none, false⟩)).stack with
  | [x] :: _ => x
  | _ => A 0xbad

/-- Equality of nouns that stops at one shared node on both sides (`withPtrEqDecEq`): the nouns
of a table are compared in the time of the cells around the shared nodes. -/
def nounEq : (a b : Noun) → Decidable (a = b)
  | Noun.atom x, Noun.atom y => if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Noun.atom.inj e))
  | Noun.atom _, Noun.cell _ _ => isFalse nofun
  | Noun.cell _ _, Noun.atom _ => isFalse nofun
  | Noun.cell h t, Noun.cell h' t' =>
    withPtrEqDecEq (Noun.cell h t) (Noun.cell h' t') fun _ =>
      match nounEq h h' with
      | isFalse p => isFalse (fun e => p (Noun.cell.inj e).1)
      | isTrue p =>
        match nounEq t t' with
        | isFalse q => isFalse (fun e => q (Noun.cell.inj e).2)
        | isTrue q => isTrue (by rw [p, q])

def nounsEq (xs ys : List Noun) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (a, b) => @decide _ (nounEq a b)

/-- Dumped blocks `[o blob]`, sorted by label. -/
def sortBlocksT (tab : Array Noun) (bs : List String) : List Noun :=
  let key : Noun → Nat := fun n => match n with | Noun.cell (Noun.atom o) _ => o | _ => 0
  (bs.map (nounOfT tab)).mergeSort fun a b => key a ≤ key b

def sortBlocks (bs : List String) : List Noun := sortBlocksT #[] bs

/-- The blocks of a map over the treaps, `[o blob]`, sorted by label. -/
def blockList (m : TreapMap mugF Blob) : List Noun :=
  ((TreapMap.tap m).mergeSort fun a b => a.1 ≤ b.1).map fun (k, b) => C (A k) b.toNoun

/-- `+coerce-soft` alone, over the TREAPS of the compiler, the nouns read over the table `tab`, at
`mode.gen` `%run` or (`drop`) `%drop`.  `0` agrees; `1` decode, `2` the model crashes, `3` the
need, `4` the first block, `5` the counters, `6` the blocks. -/
def csOk (tab : Array Noun) (c : CsRec) (drop : Bool := false) : Nat :=
  match bellOf (nounOfT tab c.bell), ordOf (nounOfStr c.np), needOf (nounOfStr c.ned) with
  | some b, some np, some ned =>
    let rin : Option Noun := match nounOfT tab c.rin with
      | Noun.cell (Noun.atom 0) u => some u
      | _ => none
    match coerceSoftM (Map := TreapMap mugF) b rin np ned c.o
        { (gen0 : Comp.Gen (TreapMap mugF)) with re := c.re, bo := c.bo, drop := drop } with
    | none => 2
    | some ((nd, first), g) =>
      if needN nd != nounOfStr c.cned then 3 else if first != c.first then 4 else
      if g.re != c.re1 || g.bo != c.bo1 then 5 else
      if !nounsEq (blockList g.blocks) (sortBlocksT tab c.blocks) then 6 else 0
  | _, _, _ => 1

def tab : Array Noun := shareTab tabStr

/-! The eight calls: two pessimized compiles (`recs`), two of `%fast` cores where the bell has a ring (`fast`), the
same two at `mode.gen` `%drop` (`drops`), two of the compile of `ream` (`real`, the nouns over the table of shared
nodes). -/
#guard recs.map (fun p => csOk #[] p.c) = [0, 0]
#guard fast.map (fun p => csOk #[] p.c) = [0, 0]
#guard drops.map (fun c => csOk #[] c true) = [0, 0]
#guard real.map (fun c => csOk tab c) = [0, 0]

/-! The `DoneRec` of the set are in the old layout: none decodes.  Pinned, so that a regenerated file shows here. -/
#guard (recs ++ fast).all fun p => (decode p.d).isNone

end Formalization.SkaModel.Mod.Pess
