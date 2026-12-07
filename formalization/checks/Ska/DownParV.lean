import checks.Ska.RawInvRegCheck
import lemmas.Ska.CompNestCoerce
import lemmas.Ska.CompLazyRun
import lemmas.Ska.SccLoopSoft

/-! # `DownPar` with virtual parameters: the Bool twin of the run invariant (track C2, TEST ONLY)

`Opt.DownPar bl` (`Ska/OptDownPar.lean`): no argument register of a jump is a parameter of a block
reachable from the jump's target (`RFrom`, reflexive).  The run of `runLCS2` grows the blocks
backwards, and later steps put new definitions BELOW old jumps: `+fork`'s `+insert-hop` splices a
join whose parameters are the registers of the sure need of the lazy entry it is spliced into
(`+fork-need`'s `barg`), `+soft-done` splices merges whose parameters are the registers of a soft
call's req needs between its head and its bond, and the ops `+kern` / `+mede` / `+coerce-lazy` add at
an entry define the registers of that entry's need.  The invariant names those definitions to come:

**`DPV`**: no jump passes a register that a block reachable from its target defines or will define:
a parameter of it, an op's destination in it, a register of the sure need of a node of the goal's
lazy tree entered there (the root at the goal's target), or a register of a req need of a soft call
whose head it is.

`dpvSt l T sf` is its twin on the blocks `l`, the tree `T` (a lazy tree and the goal's target), the
soft map `sf` (as a list); `dpvB l V` the same with any list `V` of virtual parameters by label (the
ops' destinations always counted).  At `V = []` and no op it is `RawInvRegCheck.downParB`.
Executed in `DownParRunCheck.lean` (the finish) and, through the wrapper of `RawStRunCheck.lean`, at
every sub-run (report `track-C2.md` of 2026-12-07).
-/

namespace Formalization.SkaModel.DownParV

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Lazy
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks pushNew)

/-- The virtual parameters of a lazy tree: the sure need of each node at its entry, the root's at
`th`. -/
def virtTree {S : Type} [HoonSet S] (laz : Lazy S) (th : Nat) : List (Nat × List Nat) :=
  (th, flattenNeed laz.sure.ned) :: (entries laz).map fun e => (e.1, flattenNeed e.2.sure.ned)

/-- The virtual parameters of the soft calls: the registers of the req needs of each at its head. -/
def virtSoft (l : List (Nat × SoftCall)) : List (Nat × List Nat) :=
  l.map fun (_, c) => (c.head, c.req.flatMap fun (_, n) => flattenNeed n)

/-- The ops' destinations of each block. -/
def virtOps (a : Blk) : List (Nat × List Nat) :=
  (blocks a).map fun (o, b) => (o, b.body.filterMap Opt.aliasDst)

/-- The virtual parameters by label, as an array of the size of `a`. -/
def vArr (n : Nat) (V : List (Nat × List Nat)) : Array (List Nat) :=
  V.foldl (fun v (o, l) => if o < v.size then v.modify o (l ++ ·) else v) (Array.replicate n [])

/-- No block reachable from the worklist has a parameter or a virtual parameter in `bad`. -/
def safeGoV (a : Blk) (v : Array (List Nat)) (bad : Nat → Bool) : Nat → List Nat → Array Bool → Bool
  | _, [], _ => true
  | 0, _, _ => false
  | fuel + 1, z :: todo, seen =>
    if (v.getD z []).any bad then false else
    match getB a z with
    | Option.none => safeGoV a v bad fuel todo seen
    | some bz => if bz.par.any bad then false else
      let r := pushNew bz todo seen; safeGoV a v bad fuel r.1 r.2

/-- `DownPar` with the virtual parameters `v` (a search from every jump with arguments). -/
def dpvA (a : Blk) (v : Array (List Nat)) : Bool :=
  (blocks a).all fun (_, b) => (Opt.getJmps b.fin).all fun j =>
    let rs := Opt.jmpRegs j
    rs.isEmpty || safeGoV a v (fun r => rs.contains r) (a.size + 2) [j.there]
      ((Array.replicate a.size false).setIfInBounds j.there true)

/-- **`DPV` on the blocks `l`** with the virtual parameters `V` and the ops' destinations. -/
def dpvB (l : List (Nat × Blob)) (V : List (Nat × List Nat)) : Bool :=
  let a := mkBlk l
  dpvA a (vArr a.size (virtOps a ++ V))

/-- **`DPV` of a state**: the blocks `l`, the tree `T` (with the goal's target), the soft map. -/
def dpvSt {S : Type} [HoonSet S] (l : List (Nat × Blob)) (T : Option (Lazy S × Nat)) (sf : List (Nat × SoftCall)) : Bool :=
  dpvB l (((T.map fun (laz, th) => virtTree laz th).getD []) ++ virtSoft sf)

/-- The tree of a goal with its target (`%next`), none for `%pick` and `%done`. -/
def goalT {S : Type} : CGoalL S → Option (Lazy S × Nat)
  | CGoalL.next laz th => some (laz, th.there)
  | _ => Option.none

/-! ## The twin sees each clause fail -/

/-- A block that hops to `t` passing `a`. -/
def hb (t : Nat) (a : List (Option Nat)) : Blob := ⟨[], [], Termin.hop ⟨a, t⟩⟩

/-- Block `2` passes `r5` to block `1`, which hops to block `3`. -/
def base (p1 p3 : List Nat) (ops3 : List Pole) : List (Nat × Blob) :=
  [(1, ⟨p1, [], Termin.hop ⟨[], 3⟩⟩), (2, hb 1 [some 5]), (3, ⟨p3, ops3, Termin.don 0⟩)]

-- a parameter of the target, of a block below it, an op below it, a virtual parameter below it
-- (at the target, below it, at the jumping block itself: not below); and nothing
#guard (dpvB (base [5] [] []) [], dpvB (base [] [5] []) [], dpvB (base [] [] [Pole.imm (Noun.atom 0) 5]) [],
  dpvB (base [] [] []) [(1, [5])], dpvB (base [] [] []) [(3, [7, 5])], dpvB (base [] [] []) [(2, [5])],
  dpvB (base [] [] []) []) = (false, false, false, false, false, true, true)

/-- A tree: sure `r9` at the root, a bond at `3` with sure `r5`. -/
def tree1 : Lazy LS := mk ⟨Need.this 9, HoonSet.empty⟩ [] [(3, mk ⟨Need.this 5, HoonSet.empty⟩ [] [])]

#guard virtTree tree1 2 = [(2, [9]), (3, [5])]
-- the bond's register is below the jump: fails; the root's at the jumping block: holds
#guard (dpvSt (base [] [] []) (some (tree1, 2)) [], dpvSt (base [] [] []) (some ((mk ⟨Need.this 5, HoonSet.empty⟩ [] [] : Lazy LS), 2)) [])
  = (false, true)

end Formalization.SkaModel.DownParV
