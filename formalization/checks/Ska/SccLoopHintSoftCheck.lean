import lemmas.Ska.SccLoopHintRegCheck
import checks.Ska.SccLoopHintSoftData
import checks.Ska.SccLoopHintMeanData
import checks.Ska.SccLoopHintOrderData

/-! # The soft model at the set `soft` of the REGISTERED corpus (track X9, TEST ONLY)

Track K43 (2026-12-05) put three cases of the soft `+run` into the proved class after executing
them on scratch runs only: a soft call beneath a `%6` under a `%next` goal, a dropped cell-tag
hint whose clue is not `safe-nomm` with a soft call beneath it, and a `%mean` with a constant trap
with a soft call beneath it.  The committed registered guards (`SccLoopHintRegCheck.lean`, set
`regsmall`) hold none of them.  Here K43's cases are cases of `tools/hoon/regcorpus.py` (set
`soft`: `v1` .. `v6`, `w1` .. `w5`, `x1` .. `x3`, and X9's `y1` .. `y5`, which put the soft call
beneath a `%6` whose product a later fork reads by parts), run by `sccreal.py OUT --hint --one
--reg soft` (dump `tools/hoon/regsofthintdump.txt`, data `SccLoopHintSoftData.lean` by the
MANIFEST row `hintsoftdata`), and the guards of `SccLoopHintRegCheck.lean` (`oneConjG`: the run
from `%done` with the soft map; `finOkG`: the straight of `finishLFCS2`) are asked at every record
with the dump's rings, by the same functions (imported, not copied).

The static tests of the three cases are K43's (scratch `Aim1.lean`, `Aim3.lean`, `Aim4.lean`):
a record has the case when a callee of an entry of its soft map is called beneath such a node
(for the `%6`: ONLY beneath one).  Which branch of `%6` under `%next` each record takes is read
off the compiler itself (`tools/hoon/sixbranch.py`, `tools/hoon/sixbranch.txt`), not here.

The environment is `envR`'s, whose `sof` is PER CALL since track X9 (see its docstring).

Result: NOTHING FAILS on the set.  171 `%done` compiles (76 with a soft entry, 34 ringed, 74
one-bell with no self call): `oneConjG` is all true and `finOkG` is 0 at every one; case 1 at 27
records (all four branches of `%6` under `%next`), case 2 at 14, case 3 at 9.  ONE case was
taken out of the set because `finOkG` FAILS on it: `y4` of `regcorpus.py` (`SOFT_FAIL`, `+kerf` by
`+soft-fork`, two soft calls): the blocks of `finishLFCS2` differ from the compiler's at its loop
(report `track-X9.md` of 2026-12-05). -/

namespace Formalization.SkaModel.SccLoop.HintSoftCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.HintCheck (hintsOf oneNoSelf dirCallsL)
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.HintRegCheck (tabOf sndOf ringsOf envR finOkG oneConjG ringFlagOk ringed)

/-- the `%6` nodes that run under a `%next` goal (`dn = true`: the node runs off `%next`). -/
def sixNext : Bool → Nomm → List Nomm
  | _, Nomm.cons p q => sixNext false p ++ sixNext false q
  | _, Nomm.n2 p q _ => sixNext false p ++ sixNext false q
  | _, Nomm.n3 p => sixNext false p
  | _, Nomm.n4 p => sixNext false p
  | _, Nomm.n5 p q => sixNext false p ++ sixNext false q
  | true, Nomm.n6 p q r => sixNext true p ++ sixNext true q ++ sixNext true r
  | false, Nomm.n6 p q r => Nomm.n6 p q r :: (sixNext false p ++ sixNext false q ++ sixNext false r)
  | dn, Nomm.n7 p q => sixNext false p ++ sixNext dn q
  | _, Nomm.n10 _ v q => sixNext false v ++ sixNext false q
  | dn, Nomm.n11s tag q _ => sixNext (dn && !hintStatic tag) q
  | dn, Nomm.n11d tag h q _ => sixNext false h ++ sixNext (dn && !hintDynamic tag) q
  | _, Nomm.n12 p q => sixNext false p ++ sixNext false q
  | _, Nomm.mean p _ q _ _ => sixNext false p ++ sixNext false q
  | _, _ => []

/-- the callees of the direct calls that are NOT beneath a `%6` under `%next`. -/
def callsOff : Bool → Nomm → List Noun
  | _, Nomm.cons p q => callsOff false p ++ callsOff false q
  | _, Nomm.n2 p q info => (match info with | some (b, _) => [b.toNoun] | Option.none => []) ++
      callsOff false p ++ callsOff false q
  | _, Nomm.n3 p => callsOff false p
  | _, Nomm.n4 p => callsOff false p
  | _, Nomm.n5 p q => callsOff false p ++ callsOff false q
  | true, Nomm.n6 p q r => callsOff true p ++ callsOff true q ++ callsOff true r
  | false, Nomm.n6 _ _ _ => []
  | dn, Nomm.n7 p q => callsOff false p ++ callsOff dn q
  | _, Nomm.n10 _ v q => callsOff false v ++ callsOff false q
  | dn, Nomm.n11s tag q _ => callsOff (dn && !hintStatic tag) q
  | dn, Nomm.n11d tag h q _ => callsOff false h ++ callsOff (dn && !hintDynamic tag) q
  | _, Nomm.n12 p q => callsOff false p ++ callsOff false q
  | _, Nomm.mean p _ q _ _ => callsOff false p ++ callsOff false q
  | _, _ => []

/-- the dropped cell-tag hints with an unsafe clue: `(tag, the node)`. -/
def unsafeClue : Nomm → List (Nat × Nomm)
  | Nomm.cons p q => unsafeClue p ++ unsafeClue q
  | Nomm.n2 p q _ => unsafeClue p ++ unsafeClue q
  | Nomm.n3 p => unsafeClue p
  | Nomm.n4 p => unsafeClue p
  | Nomm.n5 p q => unsafeClue p ++ unsafeClue q
  | Nomm.n6 p q r => unsafeClue p ++ unsafeClue q ++ unsafeClue r
  | Nomm.n7 p q => unsafeClue p ++ unsafeClue q
  | Nomm.n10 _ v q => unsafeClue v ++ unsafeClue q
  | Nomm.n11s _ q _ => unsafeClue q
  | Nomm.n11d tag h q b => (if !hintDynamic tag && !safeNomm h then [(tag, Nomm.n11d tag h q b)] else []) ++
      unsafeClue h ++ unsafeClue q
  | Nomm.n12 p q => unsafeClue p ++ unsafeClue q
  | Nomm.mean p _ q _ _ => unsafeClue p ++ unsafeClue q
  | _ => []

/-- the `%mean` nodes: `(the model's constant is some, the node)`. -/
def means (env : CallEnv) : Nomm → List (Bool × Nomm)
  | Nomm.cons p q => means env p ++ means env q
  | Nomm.n2 p q _ => means env p ++ means env q
  | Nomm.n3 p => means env p
  | Nomm.n4 p => means env p
  | Nomm.n5 p q => means env p ++ means env q
  | Nomm.n6 p q r => means env p ++ means env q ++ means env r
  | Nomm.n7 p q => means env p ++ means env q
  | Nomm.n10 _ v q => means env v ++ means env q
  | Nomm.n11s _ q _ => means env q
  | Nomm.n11d _ h q _ => means env h ++ means env q
  | Nomm.n12 p q => means env p ++ means env q
  | Nomm.mean p b q bd k => ((meanKonst env b k).isSome, Nomm.mean p b q bd k) :: (means env p ++ means env q)
  | _ => []

def bellsUnder (n : Nomm) : List Noun := (dirCallsL n).map fun (_, _, _, c, _) => c.toNoun

/-! ## The dump of the set `soft` -/

def tab : List (Noun × Nomm × Bool) := tabOf HintSoftData.codes
def snd : Nomm → NeedOrd → Bool := sndOf tab
def regs : List RegRec := HintSoftData.regs
def envG (g : RegRec) : DoneRec → Dec → CallEnv := envR tab (some (ringsOf g))

/-- Case 1: a callee of a soft entry is called ONLY beneath a `%6` under `%next`. -/
def caseSix (g : RegRec) : Bool :=
  match decode g.d with
  | Option.none => false
  | some d =>
    let under := (sixNext true d.nm).flatMap bellsUnder
    let off := callsOff true d.nm
    (softBells g.d).any fun b => under.contains b && !off.contains b

/-- Case 2: a callee of a soft entry is called beneath a dropped cell-tag hint whose clue is not
`safe-nomm`. -/
def caseClue (g : RegRec) : Bool :=
  match decode g.d with
  | Option.none => false
  | some d =>
    let uu := ((unsafeClue d.nm).map (·.2)).flatMap bellsUnder
    (softBells g.d).any fun b => uu.contains b

/-- Case 3: a callee of a soft entry is called beneath a `%mean` whose constant the model has. -/
def caseMean (g : RegRec) : Bool :=
  match decode g.d with
  | Option.none => false
  | some d =>
    let under := (((means (envG g g.d d) d.nm).filter (·.1)).map (·.2)).flatMap bellsUnder
    (softBells g.d).any fun b => under.contains b

#guard regs.length = 171
#guard tab.length = HintSoftData.codes.length
#guard regs.all ringFlagOk
#guard (regs.filter fun g => !(softBells g.d).isEmpty).length = 76
#guard (regs.filter ringed).length = 34
#guard (regs.filter fun g => oneNoSelf g.d).length = 74

/-! ## The guards of `SccLoopHintRegCheck.lean` hold at every record -/

#guard regs.all fun g => oneConjG (envG g) snd g.d == [true, true, true, true, true, true, true, true]
#guard regs.all fun g => finOkG (envG g) snd g.d == 0

/-! ## The three cases are held

Case 1, by branch of the `%6` the soft call is beneath (read off the compiler by
`tools/hoon/sixbranch.py`, `tools/hoon/sixbranch.txt`: the same 27 records): simple (K42's
`linkM_sixNextSimple`) 0 7 28 40 44 80 86 119 125 129 141 149 161 163 167; `+kerf` (`linkM_sixKerf`;
the re-entry on the register is simple) 56 60 90 100 145 162; the fork (`linkM_sixNextFork`) 52 104
107; after `+leap` (`linkM_sixLeap`; the re-entry is the fork) 64 91 121. -/

#guard (regs.zipIdx.filter fun (g, _) => caseSix g).map (·.2) =
  [0, 7, 28, 40, 44, 52, 56, 60, 64, 80, 86, 90, 91, 100, 104, 107, 119, 121, 125, 129, 141, 145, 149, 161,
   162, 163, 167]
#guard (regs.zipIdx.filter fun (g, _) => caseClue g).map (·.2) =
  [20, 25, 28, 34, 36, 70, 75, 81, 82, 92, 112, 115, 149, 161]
#guard (regs.zipIdx.filter fun (g, _) => caseMean g).map (·.2) = [40, 44, 48, 80, 119, 131, 141, 160, 167]

/-! ## The set `mean` (K44's six cases of `%mean` with a computed trap, `m1` .. `m6`)

The dump keeps the records of the cases only (`sccreal.py --hint-dump .. --keep-cases m1,..,m6`: the
sweep of `m6` is 500 compiles of the closure of `mug`, 34 MB); data `SccLoopHintMeanData.lean`, MANIFEST
row `hintmeandata`.  `m6` holds the compile (bell mug 1,143,640,407) where a callee is soft at one call
and not at another: there the old per-callee `sof` of `envR` gave one soft entry too many. -/

def tabM : List (Noun × Nomm × Bool) := tabOf HintMeanData.codes
def sndM : Nomm → NeedOrd → Bool := sndOf tabM
def regsM : List RegRec := HintMeanData.regs
def envM (g : RegRec) : DoneRec → Dec → CallEnv := envR tabM (some (ringsOf g))

/-- A callee of the compile is soft at one of its calls and not at another (`sof` per call). -/
def mixedSof (g : RegRec) : Bool :=
  match decode g.d with
  | Option.none => false
  | some d =>
    let e := envM g g.d d
    let cs := ((dirCallsL d.nm).filter fun c => c.2.2.2.2.isNone).map fun (a, p, q, b, _) =>
      (b.toNoun, e.sof a p q b ((e.need b).getD NeedOrd.none))
    cs.any fun (b, s) => s && cs.any fun (b', s') => b' == b && !s'

#guard regsM.length = 55
#guard tabM.length = HintMeanData.codes.length
#guard regsM.all ringFlagOk
#guard ((regsM.filter fun g => !(softBells g.d).isEmpty).length, (regsM.filter ringed).length) = (18, 17)
#guard regsM.all fun g => oneConjG (envM g) sndM g.d == [true, true, true, true, true, true, true, true]
#guard regsM.all fun g => finOkG (envM g) sndM g.d == 0
#guard (regsM.zipIdx.filter fun (g, _) => mixedSof g).map (fun (g, i) => (i, g.d.cs, g.d.b)) = []  -- track RL (2026-12-17): `[(40, "m6", 1143640407)]` before the cape check (`+cell-sound` in the soft test of `%2`)

/-! ## The order of `+soft-done` (track X10): the set `order` (`y4`, `z3`)

`+soft-done` (line 5327) walks `~(tap by soft.gen)`, the TREAP's order; the proved link
`Compiler.finGateS2` is stated at `TreapMap mugF` with `TreapMap.tap` (`softDone softEmit
TreapMap.tap`).  `finOkG` ran `FM` with `tapFM` (the list's order) until track X10.  The order shows
in the blocks only where two or more soft entries ALLOCATE (registers or labels) in `+soft-emit`:
at the loop of `y4` / `z3` (two calls of one callee, labels 3 and 27; the pill and the treap walk 3
first, `FM` 27 first), and nowhere in the sets `regsmall`, `soft`, `mean` (and track K44's 606 of
`r3`, scratch).  `finOkFM` is the old check, kept as the witness. -/

open Formalization.Compiler (TreapMap) in
open Formalization.Hoon (mugF) in
/-- per soft entry, in the treap's order, each emitted from the state after `+coerce-lazy`: the
label, and the registers and labels its `+soft-emit` allocates -/
def allocs (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (d : Dec) : Option (List (Nat × Nat × Nat)) :=
  (runLCS2 (S := LS) (Map := TreapMap mugF) env snd d.nm CGoalL.done [] (GenSf.ofGen gen0)).bind
    fun (nex, g1) => (needOrdAllocRegs d.ord g1.g).bind fun (nedFinal, g2) =>
      (coerceLazyLS nedFinal d.cape nex.th.there nex.laz ⟨g2, g1.soft, g1.sofp⟩).map fun (_, g3) =>
        (TreapMap.tap g3.soft).map fun (o, s) => match softEmit (Map := TreapMap mugF) o s g3.g with
          | some (_, g') => (o, g'.re - g3.g.re, g'.bo - g3.g.bo)
          | Option.none => (o, 0, 0)

/-- how many soft entries of the record allocate in `+soft-emit` -/
def allocN (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (d : Dec) : Nat :=
  ((allocs env snd d).getD []).filter (fun (_, r, b) => r + b > 0) |>.length

/-- the soft map's walk, keys only: `FM` with `tapFM` (the old check) and the treap's `TreapMap.tap` -/
def walks (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (d : Dec) : Option (List Nat) × Option (List Nat) :=
  let f := (runLCS2 (S := LS) (Map := FM) env snd d.nm CGoalL.done [] (GenSf.ofGen gen0)).bind
    fun (nex, g1) => (needOrdAllocRegs d.ord g1.g).bind fun (nedFinal, g2) =>
      (coerceLazyLS nedFinal d.cape nex.th.there nex.laz ⟨g2, g1.soft, g1.sofp⟩).map fun (_, g3) =>
        (tapFM g3.soft).map (·.1)
  (f, ((allocs env snd d).map fun l => l.map (·.1)))

/-- the old `finOkG` (track X9): `finishLFCS2` over `FM`, walked by `tapFM` -/
def finOkFM (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Nat :=
  match decode r with
  | Option.none => 1
  | some d =>
    match finishLFCS2 (S := LS) (Map := FM) (env r d) snd tapFM d.nm d.ord d.cape
        (fun ned => bakeNeed ned (Sock.mk d.cape d.data)) with
    | Option.none => 2
    | some st => if st.need.toNoun != nounOfStr r.zneed then 3 else if st.nargs != r.znargs then 4 else
        if blockList st.blocks != blockDump r then 5 else 0

def tabO : List (Noun × Nomm × Bool) := tabOf HintOrderData.codes
def sndO : Nomm → NeedOrd → Bool := sndOf tabO
def regsO : List RegRec := HintOrderData.regs
def envO (g : RegRec) : DoneRec → Dec → CallEnv := envR tabO (some (ringsOf g))

#guard (regsO.length, regsO.all ringFlagOk, (regsO.filter fun g => !(softBells g.d).isEmpty).length,
  (regsO.filter ringed).length) = (18, true, 10, 3)
#guard regsO.all fun g => oneConjG (envO g) sndO g.d == [true, true, true, true, true, true, true, true]
#guard regsO.all fun g => finOkG (envO g) sndO g.d == 0
/- The old check failed exactly at the records with two soft entries (`y4`'s loop, bell mug 1,204,765,501,
and `z3`'s, 1,813,323,765, with their sweep copies), on the compiler of `9131f57d`.  RELINK OF 2026-12-15
(compiler of `005da1b5`): the three pins below are statistics about the ORDER of the walk, not comparisons of a
model with the compiler, and they changed with the labels.  The two entries now have the labels 3 and 47 (27
before), `FM` and the treap walk them in the same order, and so the old check fails nowhere on this set: the
set `order` no longer tells the two walks apart. -/
#guard (regsO.zipIdx.filter fun (g, _) => finOkFM (envO g) sndO g.d != 0).map (·.2) = []
#guard (regsO.zipIdx.filter fun (g, _) => g.d.soft.length ≥ 2).map (·.2) = [0, 4, 6, 8, 9, 16]
/- There both entries allocate; `FM` and the treap both walk 3 first (see above); no callee has a ring (so the
link's `hring` holds trivially); the nomm is of `softForm true true`. -/
#guard regsO.all fun g => g.d.soft.length < 2 || match decode g.d with
  | Option.none => false
  | some d => allocN (envO g g.d d) sndO d == 2 && walks (envO g g.d d) sndO d == (some [3, 47], some [3, 47]) &&
      (ringsOf g).isEmpty && softForm true true d.nm
/- Elsewhere: no record of `soft` or `regsmall` has two soft entries; in `mean` 8 have (the walks agree at
2), and at most one entry of each allocates, so the order does not show. -/
#guard (regs.filter fun g => g.d.soft.length ≥ 2).length = 0
#guard (HintRegCheck.regs.filter fun g => g.d.soft.length ≥ 2).length = 0
#guard regsM.zipIdx.filterMap (fun (g, i) => match decode g.d with
    | Option.none => Option.none
    | some d => if g.d.soft.length < 2 then Option.none else
      some (i, allocN (envM g g.d d) sndM d, (walks (envM g g.d d) sndM d).1 == (walks (envM g g.d d) sndM d).2)) =
  [(6, 1, false), (16, 1, true), (21, 1, false), (38, 0, false), (45, 0, false), (46, 0, true),
   (52, 1, true)]  -- track RL (2026-12-17): also (40, 0, true) before the cape check

end Formalization.SkaModel.SccLoop.HintSoftCheck
