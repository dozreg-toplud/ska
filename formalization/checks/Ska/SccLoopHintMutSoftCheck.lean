import checks.Ska.SccLoopHintCallCheck
import checks.Ska.SccLoopHintMutSoftData

/-! # A SOFT call between members of a multi-bell SCC, in the REGISTERED corpus (track X12, TEST ONLY)

Track X11's set `mutual` made no soft entry (`mu3`, `mu4`: each member reads its argument's part
on ONE path only, so the shapes the sweeps leave take it whole and `+sound` holds).  The compiler's
`sof` (line 4001) has no condition that excludes a member callee: in the `%done` pass
`+callee-need` (line 4631) reads `map-local`, the sweeps' shape of the member, and `+callee-sure`
the sweeps' `sure.cache` entry.  So the set `mutsoft` of `tools/hoon/regcorpus.py`
(`MUTSOFT_CASES`): the callee member reads a part of its argument on EVERY path and the caller
passes an atom (or a part of its own subject) for it.  `mx1`, `mx2`: `od` calls `ev` in a tail
position (poked through `ev` / `od`); `mx3`: the same call in a cons (`%call`, not a tail call);
`mx4`: three members `ev -> od -> th -> ev`; `mx5`, `mx6`: `ev -> od`, with and without a kept
hint in `od`'s argument.  Run `sccreal.py OUT --hint --one --reg mutsoft`, dump
`tools/hoon/regmutsofthintdump.txt`, data `SccLoopHintMutSoftData.lean` (MANIFEST
`hintmutsoftdata`).  Every case makes exactly ONE soft entry at a member compile, whose callee is
another member of the same SCC (the guards below); a scratch print of the compiler's `sof` and its
parts at each member call (track X12's `diag.py`) shows `sof` `&` there with `+sound` `|` and
`+need-soft` `&`, at the goal `%done` (`mx3`: `%next`).

The guards of `SccLoopHintRegCheck.lean` (`oneConjG`, `finOkG`) are asked at every record, by the
same functions (imported, not copied), and the member records with a soft entry are PINNED. -/

namespace Formalization.SkaModel.SccLoop.HintMutSoftCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.HintRegCheck (tabOf sndOf ringsOf envR finOkG oneConjG ringFlagOk)

def tabX : List (Noun × Nomm × Bool) := tabOf HintMutSoftData.codes
def sndX : Nomm → NeedOrd → Bool := sndOf tabX
def regsX : List RegRec := HintMutSoftData.regs
def envX (g : RegRec) : DoneRec → Dec → CallEnv := envR tabX (some (ringsOf g))

/-- the bells of the record's members (the head of each `mem` entry) -/
def memBells (r : DoneRec) : List Noun :=
  r.mem.filterMap fun s => match nounOfStr s with
    | Noun.cell b _ => some b
    | _ => Option.none

/-- the kind of each soft entry (`%tail` 1818845556, `%call` 1819042147, `%mean` 1851876717) -/
def softKinds (r : DoneRec) : List Noun :=
  r.soft.filterMap fun s => match nounOfStr s with
    | Noun.cell _ (Noun.cell k _) => some k
    | _ => Option.none

/-- the records of a member of a multi-bell SCC with a soft entry whose callee is ANOTHER member of
the same SCC: `(index, case, bell mug, members, kinds)` -/
def memSoft : List (Nat × String × Nat × Nat × List Noun) :=
  (regsX.zipIdx.filter fun (g, _) => g.d.mem.length ≥ 2 && !(softBells g.d).isEmpty &&
      (softBells g.d).all fun c => (memBells g.d).contains c).map
    fun (g, i) => (i, g.d.cs, g.d.b, g.d.mem.length, softKinds g.d)

/-! 101 `%done` compiles (the 6 cases and the sweep `k0`..`k19`), 33 with a soft entry, no ring.
23 of the 33 are member compiles of a multi-bell SCC whose soft callee is a member of the same SCC
(each case has exactly one, the sweep 17 copies); the other 10 are one-bell compiles of a poked root
(or its sweep copy) whose soft tail call enters the SCC from outside (`mx2` has none: `od`'s need of
the sample is not split). -/

#guard regsX.length = 101
#guard tabX.length = HintMutSoftData.codes.length
#guard regsX.all ringFlagOk
#guard (regsX.filter fun g => !(softBells g.d).isEmpty).length = 25  -- track RL (2026-12-17): 33 before the cape check (`+cell-sound` in the soft test of `%2`)
#guard regsX.all fun g => oneConjG (envX g) sndX g.d == [true, true, true, true, true, true, true, true]
#guard regsX.all fun g => finOkG (envX g) sndX g.d == 0
#guard memSoft.length = 15  -- track RL (2026-12-17): 23 before the cape check (`+cell-sound` in the soft test of `%2`)
#guard (memSoft.filter fun (_, c, _, _, _) => c.startsWith "mx").map (fun (i, c, b, n, k) => (i, c, b, n, k)) =
  [(2, "mx1", 154941556, 2, [Noun.atom 1818845556]), (6, "mx2", 154941556, 2, [Noun.atom 1818845556]),
   (10, "mx3", 1529769999, 2, [Noun.atom 1819042147]), (14, "mx4", 1741104120, 3, [Noun.atom 1818845556])]
  -- track RL (2026-12-17): before the cape check also (18, "mx5", 2095780565, ..) and (23, "mx6", 2038103129, ..)

end Formalization.SkaModel.SccLoop.HintMutSoftCheck
