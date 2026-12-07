import checks.Ska.DownParV
import checks.Ska.RawStGenCheck

/-! # `CoerceSoftV`, EXECUTED at the finish (track C9b, TEST ONLY)

`CoerceSoftV` (`Ska/DownParVRunEnd.lean`): after the run, `+need-ord-alloc-regs` and `+coerce-lazy`,
every register of a req need of a soft call (at its head `z`) is, at a label `z'` reachable from `z`,
a register of the soft map after the run (`softV`) or of the sure need of the result tree's node
entered at `z'`.  Asked here of every registered compile (the three sets of `RawStGenCheck`: 257,
171, 55), with the three clauses:

| # | clause |
|---|---|
| 0 | `CoerceSoftV` at every head (not only at reached ones) |
| 1 | the proof's route: the entry at the key `k` after `+coerce-lazy` is the one after the run with req needs put in front (same head), each new need's registers are of a node of the tree entered at `k`, and the head reaches `k` |
| 2 | the run fact under 1 (`RunSoftKeyR`): after the run, the head of every entry reaches its key |
| 3 | `+coerce-lazy` keeps the keys of the soft map |

and, per set, the number of entries that `+coerce-lazy` gave a new req need (so the clauses are not
vacuous). -/

namespace Formalization.SkaModel.Raw.CoerceSoftVCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks pushNew reachGo)
open Formalization.SkaModel.DownParV

/-- The labels reachable from `h` (reflexive). -/
def reachL (a : Blk) (h : Nat) : List Nat :=
  let seen := reachGo a (a.size + 2) [h] ((Array.replicate a.size false).setIfInBounds h true)
  h :: (List.range a.size).filter fun z => seen.getD z false

def regsOf (req : List (Nat × Need)) : List Nat := req.flatMap fun (_, n) => flattenNeed n

/-- `p` is a virtual parameter at `z` of `V`. -/
def inV (V : List (Nat × List Nat)) (z p : Nat) : Bool := V.any fun (o, l) => o == z && l.contains p

/-- Clauses 0, 1, 2 and the count of entries with new req needs, of one finish. -/
def clauses (bl1 bl3 : List (Nat × Blob)) (sf1 sf3 : List (Nat × SoftCall)) (T : List (Nat × List Nat)) :
    List Bool × Nat :=
  let a1 := mkBlk bl1
  let a3 := mkBlk bl3
  let V := virtSoft sf1 ++ T
  let c0 := sf3.all fun (_, c) => let R := reachL a3 c.head
    (regsOf c.req).all fun p => R.any fun z => inV V z p
  let c1 := sf3.all fun (k, c) => match sf1.lookup k with
    | Option.none => false
    | some c1 =>
      let n := c.req.length - c1.req.length
      c1.head == c.head && c1.req.length ≤ c.req.length && c.req.drop n == c1.req &&
        (regsOf (c.req.take n)).all (fun p => inV T k p) && (reachL a3 c.head).contains k
  let c2 := sf1.all fun (k, c) => (reachL a1 c.head).contains k
  let nw := (sf3.filter fun (k, c) => match sf1.lookup k with
    | some c1 => c1.req.length < c.req.length
    | Option.none => false).length
  ([c0, c1, c2, sf1.length == sf3.length], nw)

/-- The finish up to `+coerce-lazy` (stage 2 of `DownParRunCheck`). -/
def stage2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) :
    Option (List Bool × Nat) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        some (clauses (Formalization.Compiler.TreapMap.tap g1.g.blocks)
          (Formalization.Compiler.TreapMap.tap g3.g.blocks)
          (Formalization.Compiler.TreapMap.tap g1.soft) (Formalization.Compiler.TreapMap.tap g3.soft)
          (virtTree nex.laz nex.th.there))

/-- Per set: records, finishes reaching stage 2, per clause the records failing it, the entries
with new req needs. -/
def tally (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × List Nat × Nat :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stage2 (env g g.d d) snd d.nm d.ord d.cape
  (rs.length, xs.length, (List.range 4).map fun i => (xs.filter fun x => (x.1.getD i false) == false).length,
    (xs.map (·.2)).foldl (· + ·) 0)

-- THE CHECK, per set: records, finishes reaching `+coerce-lazy`, per clause (0 `CoerceSoftV`, 1 the
-- proof's route, 2 the run fact `RunSoftKeyR`, 3 the keys kept) the records failing it: NOTHING fails;
-- the entries `+coerce-lazy` gave a new req need: 21, 58, 17
#guard tally Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd = (257, 257, [0, 0, 0, 0], 21)
#guard tally Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd = (171, 171, [0, 0, 0, 0], 58)
#guard tally Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM = (55, 55, [0, 0, 0, 0], 17)

end Formalization.SkaModel.Raw.CoerceSoftVCheck
