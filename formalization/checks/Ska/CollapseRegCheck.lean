import checks.Ska.CollapseCheck
import checks.Ska.TabModelRegCheck

/-! # How much of the REGISTERED corpus the fragment of `CollapseAgree` covers (track X7)

`CollapseCheck.lean`'s counts (`simFrag false` of the inlined nomm, `CallsOK` at the final views
`envF`) over the 105 keys of `TabModelRegData.lean` instead of the 241 of `TabModelData.lean`.  A
count, not a comparison: nothing can fail.  What changed: the nomm alone is in the fragment at 51
of 105 keys (221 of 241 before), 54 keys are outside it with a kept hint (18 before: hoon.hoon's
gates are hinted, `~/` and `~_`); with the hypotheses 46 (87 of 241), 20 of the 40 loop members
(49 of 113).  Since track M6 the fragment holds the hints `+run` drops (`%fast`): 78 keys, 67 with
the hypotheses, 23 of the 40 loop members.  Since track M8 (`%6` under `%next`) ALL 105 keys, all 40
loop members. -/

namespace Formalization.SkaModel.SccLoop.CollapseRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.TabCheck

def tabsR : List (List Key) := TabRegCheck.cs.filterMap decCase
def cntR (f : List Key → Key → Bool) : Nat := (tabsR.map fun ks => (ks.filter (f ks)).length).sum

#guard cntR (fun _ _ => true) = 105
#guard cntR (fun _ k => loopK k) = 40
-- track M8: with `%6` under `%next` in the fragment (before: 78, 27; track M6, with the dropped
-- hints, before: 51, 23, 0, 46, 20, 20, 16)
#guard cntR (fun _ k => simFrag false k.inl) = 105
#guard cntR (fun _ k => loopK k && simFrag false k.inl) = 40
#guard cntR (fun _ k => k.scc.length > 1 && simFrag false k.inl) = 0
-- with the soft call proved (track M6, `SofAgreeAt`: the two tests agree at every direct call of
-- every key) the hypotheses cost nothing: the fragment with them is `simFrag false` itself (with
-- `NoSoftAt`: 67, 23, 23, 16; before track M8: 78, 27, 27, 19)
#guard cntR inFragK = 105
#guard cntR (fun ks k => loopK k && inFragK ks k) = 40
#guard cntR (fun ks k => (k.scc.length == 1 && k.kids.length == 1) && inFragK ks k) = 40
#guard (tabsR.filter fun ks => ks.any fun k => loopK k && inFragK ks k).length = 19
#guard cntR (fun ks k => callsOKB (xC ks) (envF ks k) none k.inl) = 105
#guard cntR (fun ks k => callsAllB (fun _ _ _ b => (envF ks k).cod b == some ((envF ks k).pure b)) none k.inl) = 105
#guard cntR (fun ks k => callsAllB (sofAgreeB (xC ks) (envF ks k)) none k.inl) = 105
#guard cntR (fun ks k => loopK k && simFrag false k.inl && callsAllB (sofAgreeB (xC ks) (envF ks k)) none k.inl) = 40
-- a soft call at 11 keys
#guard cntR noSoftK = 94
#guard cntR (fun _ k => !simFrag false k.inl && !k.inl.noHint) = 0
-- `MeanOK` (track M7, the hypothesis of `%mean`; at the table by definition, `meanOK_tab`): its
-- `pure`, EXECUTED at the bell of every `%mean` of every key (27 keys have one)
#guard cntR (fun _ k => (trapBells k.inl).length > 0) = 27
#guard cntR (fun ks k => (trapBells k.inl).all fun c => (envF ks k).cod c == some ((envF ks k).pure c)) = 105
-- 14 loop members in the fragment have a ring (5 before track M8, one before track M6)
#guard cntR (fun ks k => loopK k && inFragK ks k && k.ring) = 14

/-! ## What keeps each key out of the fragment (track M6)

`missM nxt n`: the features of `n` outside `simFrag nxt`, as a bit mask: 1 a kept static hint
(`%11` with `+hint-static`), 2 a kept dynamic hint (`+hint-dynamic`), 4 a hint `+run` drops (the
body under the hint's own goal, a dynamic clue run beside it), 8 a `%6` under `%next`, 16 a direct
`%2` with a memo key, 32 a `%mean`.  The goals are `+run`'s: a `%6` under `%next` runs its test
under `%next` too, a dropped hint its body under its own goal.  `softBit`: 64 where `noSoftK` fails
at the final views (a soft call).  RESULT, over the 105 registered keys: no kept hint and no memo
key at all; every hint is `%fast` (`~/`, dynamic, dropped: 43 keys) and the 27 keys with a `%mean`
(a `%11 %mean` whose trap arm `+fol-loop` knows) all have a `%6` under `%next` as well.  The masks: `0` 46 keys, `4` (a `%fast` alone) 21,
`64` (a soft call alone) 5, `4 + 64` 6, `8 + 32` 11, `4 + 8 + 32` 16.  So the dropped hint
unlocks 21 keys, the soft call 5 more and 6 with it, and `%6` under `%next` with `%mean` 27, of
which 11 need nothing else.  (A soft call: `noSoftK` fails, `sof` of `+run` true at a direct call.)
Both are proved now (track M6): the fragment holds the masks `0`, `4`, `64`, `4 + 64`, 78 keys;
`%mean` (track M7) and `%6` under `%next` (track M8) are proved too: the fragment is every key
(until track L7 `simFrag false` was exactly "no kept hint and no memo key", mask bits 1, 2, 16, on
both corpora, and the 7 one-poke keys outside it had a kept dynamic hint; track L7 put the kept hints
in: `simFrag false` is "no memo key", the bit 16 alone, and holds at every key of both corpora). -/

def missM : Bool → Nomm → Nat
  | _, Nomm.cons p q => missM true p ||| missM true q
  | _, Nomm.n0 _ => 0
  | _, Nomm.n1 _ => 0
  | _, Nomm.n3 p => missM true p
  | _, Nomm.n4 p => missM true p
  | _, Nomm.n5 p q => missM true p ||| missM true q
  | nxt, Nomm.n6 p q r => (if nxt then 8 ||| missM true p else missM false p) ||| missM nxt q ||| missM nxt r
  | nxt, Nomm.n7 p q => missM true p ||| missM nxt q
  | _, Nomm.n10 _ v q => missM true v ||| missM true q
  | _, Nomm.n2 p q (some (_, some _)) => 16 ||| missM true p ||| missM true q
  | _, Nomm.n2 p q _ => missM true p ||| missM true q
  | _, Nomm.n12 p q => missM true p ||| missM true q
  | nxt, Nomm.n11s t q _ => if hintStatic t then 1 ||| missM true q else 4 ||| missM nxt q
  | nxt, Nomm.n11d t h q _ =>
      if hintDynamic t then 2 ||| missM true h ||| missM true q else 4 ||| missM true h ||| missM nxt q
  | _, Nomm.mean p _ q _ _ => 32 ||| missM true p ||| missM true q

/-- The hint tags of a nomm (`true` for `%11` static); a `%mean` as tag `0`. -/
def hintTags : Nomm → List (Nat × Bool)
  | Nomm.cons p q => hintTags p ++ hintTags q
  | Nomm.n2 p q _ => hintTags p ++ hintTags q
  | Nomm.n3 p => hintTags p
  | Nomm.n4 p => hintTags p
  | Nomm.n5 p q => hintTags p ++ hintTags q
  | Nomm.n6 p q r => hintTags p ++ hintTags q ++ hintTags r
  | Nomm.n7 p q => hintTags p ++ hintTags q
  | Nomm.n10 _ v q => hintTags v ++ hintTags q
  | Nomm.n12 p q => hintTags p ++ hintTags q
  | Nomm.n11s t q _ => (t, true) :: hintTags q
  | Nomm.n11d t h q _ => (t, false) :: hintTags h ++ hintTags q
  | Nomm.mean p _ q _ _ => (0, false) :: hintTags p ++ hintTags q
  | _ => []

def softBit (ks : List Key) (k : Key) : Nat := if noSoftK ks k then 0 else 64
def maskK (ks : List Key) (k : Key) : Nat := missM false k.inl ||| softBit ks k

-- `missM` is `0` exactly on the old fragment (51 keys); `simFrag false` is exactly the masks without
-- the bit 16, a memo-keyed call (track L7, which put the kept hints in; track M8: none of the bits 1,
-- 2, 16; the masks `0` and `4` from track M6 to M7), on the registered corpus and on the one-poke
-- corpus, where the 7 keys with a kept dynamic hint are now in the fragment
#guard cntR (fun _ k => missM false k.inl == 0) = 51
#guard cntR (fun _ k => (missM false k.inl &&& 16 == 0) == simFrag false k.inl) = 105
#guard cnt (fun _ k => (missM false k.inl &&& 16 == 0) == simFrag false k.inl) = 241
#guard cnt (fun _ k => simFrag false k.inl && (missM false k.inl &&& 2 != 0)) = 7
-- the hints: `%fast` (`0x74736166`; dynamic, dropped) at 43 keys, `%mean` at 27, nothing else
#guard cntR (fun _ k => (hintTags k.inl).all fun t => t == (0x74736166, false) || t == (0, false)) = 105
#guard cntR (fun _ k => (hintTags k.inl).contains (0x74736166, false)) = 43
#guard cntR (fun _ k => (hintTags k.inl).contains (0, false)) = 27
-- the masks
#guard cntR (fun ks k => maskK ks k == 0) = 46
#guard cntR (fun ks k => maskK ks k == 4) = 21
#guard cntR (fun ks k => maskK ks k == 64) = 5
#guard cntR (fun ks k => maskK ks k == 68) = 6
#guard cntR (fun ks k => maskK ks k == 40) = 11
#guard cntR (fun ks k => maskK ks k == 44) = 16
-- the 40 loop members: `0` 20, `4` 3, `64` 3, `4 + 64` 1, `4 + 8 + 32` 13
#guard cntR (fun ks k => loopK k && maskK ks k == 0) = 20
#guard cntR (fun ks k => loopK k && maskK ks k == 4) = 3
#guard cntR (fun ks k => loopK k && maskK ks k == 64) = 3
#guard cntR (fun ks k => loopK k && maskK ks k == 68) = 1
#guard cntR (fun ks k => loopK k && maskK ks k == 44) = 13

end Formalization.SkaModel.SccLoop.CollapseRegCheck
