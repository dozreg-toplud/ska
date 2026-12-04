import checks.Ska.TabModelCheck
import lemmas.Ska.SccLoopHintCheck

/-! # The table model at the callees of the one-bell compiles, EXECUTED (track N6, 2026-12-04)

`Glue.OneTabCls` (`Glue/OneStatTab.lean`, track N5) states what is left of `OneStat` on the TABLE
model: a need of the table at each callee whose need the call reads, and the VALUE of the table's
test `sof` at each keyless direct call.  K25 and K28 evaluated those on the COMPILER's cache views
(`HintCheck.callConj`, `Ska/SccLoopHintCheck.lean`), not on the table model (N5's 4.2).  Here the two
dumps are JOINED: nothing is proved.

* the 33 one-bell compiles of `sccreal.py --hint` (`Ska/SccLoopHintData.lean`: the nomm `+run` got,
  the views the compile read at the keys of `nary.cache`, the soft entries it made), and
* the table of the same case in `tabdump.py`'s corpus (`Ska/TabModelData.lean`), EVALUATED from the
  code table alone by `TabCheck.table` (the model `tabAt` of `Ska/TabModel.lean`, bottom-up).

The two dumps come from two driver files, so the `%spot` clues (source positions) of `hs1`, `hs2`,
`ho1` differ, and with them the bells: bells and calls are matched up to those clues (`spotless`).
Per compile, first `[the table's inlined nomm of the bell is the nomm the compile ran]`, then per
direct call `[%2 p q [~ c key]]` of that nomm, at the `sup` its run gets (`HintCheck.dirCallsL`):
`[c is a key of the table, the view's need of c is the table's, the view's sure need of c is the
table's, with no key the compiler's sof at the call is the table's test, the table's test]`.  The
table's test is `TabCheck.tstC` at the keys the bell reaches and the table's sure needs: the
computable twin of `(tabOf cf).sof L h b` (`sofT`: `sofMask` on what `b` reaches).

RESULT: no difference.  At the 33 compiles the nomm is the table's, and at each of their 26 direct
calls (none with a memo key) the callee is a key, need and sure need of the views are the table's,
and the compiler's `sof` is the table's test; the test is `&` at 22 calls (the 20 of the soft
class and the two of `hs1`, K28's 2.2) and `|` at 4 (indices 34, 35, 37, 38).  The guards are read:
with the table's needs and sure needs replaced by none, 26 calls differ. -/

namespace Formalization.SkaModel.Glue.GateTabCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.TabCheck Formalization.SkaModel.SccLoop.TabData

/-- The decoded table of a case, by name. -/
def caseOf (nam : String) : Option (List Key) := (cases.find? (·.nam == nam)).bind decCase

/-- A noun with the clue of every `%spot` hint replaced by `0`.  The two dumps come from two driver
files, so the source positions in the `%spot` clues of the same formula differ (`hs1`, `hs2`, `ho1`:
code under `!:`), and with them the bells; the bells and calls of the two dumps are MATCHED up to
those clues.  Nothing is evaluated on a noun without its clues. -/
def spotless : Noun → Noun
  | Noun.cell (Noun.atom 1953460339) (Noun.cell (Noun.atom 1) _) => C (A 1953460339) (C (A 1) (A 0))
  | Noun.cell a b => Noun.cell (spotless a) (spotless b)
  | n => n

/-- One compile against the table `t` of its case (`live = false`: the table's needs and sure needs
replaced by none, to see that the guards read them).  The compile's bell is matched to a key `kb`
of the table, and the direct calls of the nomm the compile ran (`d.nm`, the dump of `sccreal.py`)
are paired in order with those of the table's inlined nomm of `kb` (`kb.inl`, the dump of
`tabdump.py`).  The compiler's views and `sof` are read at the first, the table at the second. -/
def callTab (live : Bool) (ks : List Key) (t : List (Bell × Option (St Noun NeedOrd) × Option NeedOrd × Bool))
    (r : DoneRec) : List (List Bool) :=
  match decode r with
  | none => [[false]]
  | some d =>
    match d.mem.head?.bind fun m => ks.find? fun k => spotless k.bell.toNoun == spotless m.bell with
    | none => [[false]]
    | some kb =>
      let e := HintCheck.envT r d
      let stT : Bell → Option (St Noun NeedOrd) := fun c => if live then (t.find? fun p => p.1 == c).bind (·.2.1) else none
      let needT : Bell → Option NeedOrd := fun c => (stT c).bind fun s => s.ml c.toNoun
      let sureT : Bell → NeedOrd := fun c => ((stT c).bind fun s => s.sure c.toNoun).getD NeedOrd.none
      let sofT := tstC ks (reachOf ks kb.bell) sureT
      let ch := HintCheck.dirCallsL Option.none d.nm
      let ct := HintCheck.dirCallsL Option.none kb.inl
      [spotless kb.inl.toNoun == spotless d.nm.toNoun && ch.length == ct.length] ::
        (ch.zip ct).map fun ((ms, p, q, c, k), (ms', p', q', c', _)) =>
        [ (key? ks c').isSome && spotless c.toNoun == spotless c'.toNoun, e.need c == needT c', e.sure c == sureT c',
          match k, e.need c with
          | Option.none, some nb => e.sof (made p ms) p q c nb == sofT (made p' ms') p' q' c' nb
          | _, _ => k.isSome,
          match k, e.need c with
          | Option.none, some nb => sofT (made p' ms') p' q' c' nb
          | _, _ => false ]

/-- The one-bell compiles of the corpus. -/
def oneRecs : List DoneRec := HintData.recs.filter HintCheck.oneNoSelf

/-- The compiles of a case against its table. -/
def caseTab (live : Bool) (nam : String) : List (List (List Bool)) :=
  match caseOf nam with
  | none => []
  | some ks => let t := table ks; (oneRecs.filter (·.cs == nam)).map (callTab live ks t)

def names : List String := (oneRecs.map (·.cs)).eraseDups

def allTab (live : Bool) : List (List (List Bool)) := (names.map (caseTab live)).flatten

#guard oneRecs.length = 33
#guard names.length = 14
-- every one-bell compile has its case in the table corpus
#guard (allTab true).length = 33
-- the nomm the compile ran is the table's inlined nomm of the bell
#guard (allTab true).all fun l => l.head? == some [true]
-- the direct calls: 26 at the 33 compiles
#guard ((allTab true).map fun l => (l.drop 1).length).sum = 26
-- THE CHECK: at every direct call the callee is a key, the views' need and sure need are the
-- table's, and the compiler's `sof` is the table's test
#guard (allTab true).all fun l => (l.drop 1).all fun x => x.take 4 == [true, true, true, true]
-- the table's test: `&` at 22 calls, `|` at 4
#guard (((allTab true).map fun l => l.drop 1).flatten.filter fun x => x.drop 4 == [true]).length = 22
-- the guards are read: without the table's needs and sure needs every call differs
#guard (((allTab false).map fun l => l.drop 1).flatten.filter fun x => x.take 4 != [true, true, true, true]).length = 26

end Formalization.SkaModel.Glue.GateTabCheck
