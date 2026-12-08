import checks.Ska.SectCountRun

/-!
# `RunCondAt` is FALSE as stated (for every `snd`): a dead definition (track CU1, 2026-12-09; seconds)

FINDING.  `RunCondV` (`Ska/SectRunCond.lean`), and so `RunCondAt runLCS2` (`Ska/DownParVRunAt.lean`), asks that every
`cond` entry `p ↦ (df, tag)` a sub-run puts, whose tag does not hold the region head, has `df` defined in a block the
sub-run made or in a node of the result's tree.  `RunCondAt` quantifies over EVERY `snd` (the model's `+sound`).  It
fails at a reachable sub-run for a `snd` that calls `[7 p q]` sound when `q` is (`sndD` below; the suite's `sndS` says
no at every `%7`):

    w1 = [%mean [[0 2] [6 [0 2] [7 [3 0 1] [6 [0 2] [0 6] [0 7]]] [0 7]]] [0 1]]      (trap of bell V, `MeanForkCheck`)

The trap's soft need is a cell.  `%6` asks `snd` of its branches (`unsoundQR`); told they are sound it hands the cell
need on, the inner `%6` makes proxies whose definitions are the need's leaf registers, and the need arrives at
`[3 0 1]`.  `%3` produces an atom, so `+collapse-lazy-atom` at the root cell need emits the `%bom` block and DROPS the
leaf registers: they are defined in no block and are in no tree from then on.  The proxies stay in `cond`.  So the
entry's `df` is defined NOWHERE (second guard: not even the necessary half of the clause holds).  At `sndS` the stated
clause holds at `w1` (third guard) and at all 4760 dead-branch variants of `MeanForkCheck.enumF` that run.

Two truthful restatements; which one is the author's call (does `+sound` ever say yes to a formula whose product is
not made by a cons where parts are wanted?):
* a law of `snd` (the need a sound formula is handed never reaches a formula that makes an atom), or
* one more alternative in the clause (last guard): `df` is DEAD: a register the sub-run made (`s.re ≤ df < s'.re`),
  defined in no block, in no node of the result's tree, in no `req` need of the soft map.  EXECUTED (scratch
  `track-cu1/Dead8.lean`): with it the clause holds at every `%next` sub-run of the 4760 variants, at `sndD` and at
  `sndS` (0 failures; the stated clause fails at 216 of them at `sndD`).
Not restated in `lemmas/` yet.  With the dead alternative the consumer (`condSite_of_runsV`, `diSectCond_at`) needs
the dead register to stay dead through branch 0's run (the run's count at `defD` and `reqPot`) and to be above every
register of the stack below the arm; `CondFam`'s `CondWhy` needs the same third reason, born at `collapse`.
-/

namespace Formalization
namespace SkaModel
namespace Raw
namespace SectCondDead

open Nock Comp Lazy
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB)

/-- A `snd` that is transparent to `%7`: `[7 p q]` is sound when `q` is. -/
def sndD : Nomm → NeedOrd → Bool
  | Nomm.n0 _, _ => true
  | Nomm.n6 _ q r, n => sndD q n && sndD r n
  | Nomm.n7 _ q, n => sndD q n
  | _, _ => false

def isNext : CGoalL LS → Bool
  | CGoalL.next _ _ => true
  | _ => false

/-- What both halves of `RunCondV`'s clause need: `df` is defined in some block or is in some node of the result's
tree (`dead = false`); with the dead alternative (`dead = true`). -/
def clause (dead : Bool) (s s' : GenSf TM) (region : List Nat) (nex : NextL LS) : Bool :=
  match region with
  | [] => true
  | rid :: _ =>
  if s'.g.drop then true else
  let a := mkBlk (TreapMap.tap s'.g.blocks)
  let vt := DownParV.virtTree nex.laz nex.th.there
  (TreapMap.tap s'.g.cond).all fun (k, (df, tag)) =>
    HoonMap.get s.g.cond k == some (df, tag) || tag.any (· == rid) ||
      !(DownParCondCheck.defLabs a df).isEmpty || (vt.any fun (_, rs) => rs.contains df) ||
      (dead && s.g.re ≤ df && df < s'.g.re && !(sarR nex.laz).contains df &&
        !(reqPot (Map := TM) s'.soft).contains df)

/-- The run with the clause checked at every sub-run for a `%next` goal. -/
def W (dead : Bool) : WrS := fun cx R Gs f goal region s =>
  let cx' := Cx.run s.g goal region Gs.length R.length :: cx
  match f cx' goal region s with
  | Option.none => Option.none
  | some (nex, s') => if !isNext goal || clause dead s s' region nex then some (nex, s') else Option.none

def run (dead : Bool) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Bool :=
  (W dead [] [] [] (fun cx => runS (fun _ _ _ _ => true) false (hookC 0) (W dead) MeanForkCheck.envF snd
    cx [] [] Option.none nm) CGoalL.done [] (GenSf.ofGen gen0)).isSome

def w1 : Nomm := MeanForkCheck.mB MeanForkCheck.bellV
  (Nomm.cons (Nomm.n0 2) (Nomm.n6 (Nomm.n0 2)
    (Nomm.n7 (Nomm.n3 (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n0 7))) (Nomm.n0 1)

-- the run succeeds at `sndD`
#guard (runLCS2 (S := LS) (Map := TM) MeanForkCheck.envF sndD Option.none w1 CGoalL.done [] (GenSf.ofGen gen0)).isSome
-- at `sndD` some sub-run for a `%next` goal puts an entry whose definition is defined nowhere and is in no node of
-- its result's tree
#guard !run false sndD w1
-- at the suite's `sndS` every definition is defined or in the result's tree
#guard run false MeanForkCheck.sndS w1
-- with the dead alternative the clause holds at every sub-run for a `%next` goal, at both
#guard run true sndD w1 && run true MeanForkCheck.sndS w1

end SectCondDead
end Raw
end SkaModel
end Formalization
