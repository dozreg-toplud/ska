import lemmas.Ska.CompDirectMCheck
import lemmas.Ska.RawInvCheck
import lemmas.Ska.CompHintEq

/-! # `+sect`'s threading passes `~`: `TopKerfA` and `NoPoison` fail on a `%6` (track H4, 2026-12-08, TEST ONLY)

`MonoEntry` asks `NoPoison` of the whole-subject straight `finishLUCH env snd nm`, and its leaf `TopKerfA`
asks `InvA K` (whose `ok.noNone` is `NoPoison` of the raw blocks) at the state the top `+kerf` leaves, at
the members with a hint or a `%6`.  `+sect` (`sectStep`) gives the join a parameter for each proxy a
branch made in a lazy block outside the branch's region, and the OTHER branch's end passes `~` for it.
Such a proxy is made when a `%6` inside a branch forks a lazy need whose fork blocks are older than the
branch (`forkL`'s kids copy the tag of the fork block: the outer region).

Witness `nm1 = [7 [6 [0 2] [6 [0 6] [0 14] [0 15]] [0 7]] [6 [0 2] [0 6] [0 7]]]` (no hint, no call, so
any environment and `+sound` give the same run; here `envD`, which has no ring, and `snd = &`): the
result of the formula's `%6` has a fork, the subject's `%6` forks it (`sixNextForkC`), and its yes branch,
itself a `%6`, forks the kids again (`proxy` at a block tagged with the formula's region).  The raw state
after the top `+kerf` has a jump passing `~` (block 8), and so does the straight (blocks 38 and 8:
`hop [~ 6] -> 9`).  So `TopKerfA` and the `NoPoison` part of `MonoEntry` are FALSE at `nm1`; they can
hold only on classes whose runs thread nothing at `+sect` (the 346 table keys: none does,
`MonoLeavesGuardCheck`). -/

namespace Formalization.SkaModel.Glue.MonoLeavesPoisonCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- The labels of the blocks with a jump that passes `~`. -/
def poisonB (bl : List (Nat × Blob)) : List Nat :=
  bl.filterMap fun (o, b) =>
    if (Opt.getJmps b.fin).any (fun j => j.args.contains Option.none) then some o else Option.none

def z (a : Nat) : Nomm := Nomm.n0 a

/-- `[7 [6 [0 2] [6 [0 6] [0 14] [0 15]] [0 7]] [6 [0 2] [0 6] [0 7]]]`. -/
def nm1 : Nomm := Nomm.n7 (Nomm.n6 (z 2) (Nomm.n6 (z 6) (z 14) (z 15)) (z 7)) (Nomm.n6 (z 2) (z 6) (z 7))

/-- The poisoned blocks of the raw state after the top `+kerf` of the hinted run. -/
def rawPoison (nm : Nomm) : Option (List Nat) :=
  (runLCH (S := LS) (Map := FM) envD (fun _ _ => true) true Option.none nm CGoalL.done [] gen0).bind
    fun (nex, g1) => (kerf nex g1).map fun (_, g2) => poisonB (Raw.blocksOf g2.blocks)

/-- The poisoned blocks of the whole-subject straight. -/
def finPoison (nm : Nomm) : Option (List Nat) :=
  (finishLUCH (S := LS) (Map := FM) envD (fun _ _ => true) nm).map fun c => poisonB (Raw.blocksOf c.blocks)

#guard nm1.noHint && nm1.noDirect
#guard (envD.ring bellR2).isNone
#guard rawPoison nm1 == some [8]
#guard finPoison nm1 == some [38, 8]

end Formalization.SkaModel.Glue.MonoLeavesPoisonCheck
