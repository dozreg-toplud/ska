import lemmas.Ska.SccLoopData
import lemmas.Ska.ShapeCol

/-! # The model of the loop of `+compile-scc-in` against the real compiler

The dumps of `SccLoopData.lean` (MANIFEST row `loopdata`, from the committed dumps
`tools/hoon/sccloopdump.txt` and `sccloopmeet.txt` of `tools/hoon/sccloop.py`: 18 formulas, 23 SCCs that go
through the loop, and since tracks I15 and X2 the 20 SCCs of `sccloop.py --meet`, where `+meet-sure` runs (in 4 of them on two different arguments), with the arm
itself on 1156 pairs of shapes (the guards at the end); the 23: self-recursive bells (a decrement, a list walk, a tree walk, a loop that swaps
fields, a loop that grows one field, Ackermann), SCCs of two and three bells (even/odd, a cycle
of three, members that read different parts of a cell, a member that calls itself and another, four members reading shifted parts of a pair, a ring
rotating a triple).
The member compile is the dump itself (`look`: the record of the same bell, mode and views of
the kids), `+msg-need-ord` is `msgOrd` of `ShapeCol.lean` with the member's cape.  Checked:
* `traceOk`: the model's compiles are the compiler's, in the same order, with the same `keep`,
  `need-new`, `sur` (after `keep`), previous entry and `need-pessimized`; the sweeps set the same
  `any`; the entries of the final pass have the needs of the compiler's final map.  So the
  schedule (`dirty`, the ticks, `keep` when no need changed since the last compile), `moved`, `chg` and
  `+msg-need-ord` agree, and every compile the model asks for is one the compiler made.
* `bOk`: property (b) on the real compiler: on `%done` `need-new` is that of the member's last
  `%must` compile and `need-pessimized` is the entry found (it never differs).
* `detOk`: the hypotheses `kidsOnly` and `shape` of `Hyp` on the dumps: two compiles of a bell on
  the same views of its kids give the same `need-new` and `sur`, `%must` and `%done` alike. -/

namespace Formalization.SkaModel.SccLoop
open Formalization.SkaModel

def Dump.kidsOf (d : Dump) (b : Nat) : List Nat := (d.kids.lookup b).getD []

def Dump.capeOf (d : Dump) (b : Nat) : Cape := (d.capes.lookup b).getD Cape.no

/-- The member compile of a dump: the record with the same bell, mode and views. -/
def look (d : Dump) (b : Nat) (m : Mode) (vn vs : Nat → NeedOrd) : Out NeedOrd :=
  let vw := (d.kidsOf b).map (fun k => (k, vn k, vs k))
  match d.comps.find? (fun r => decide (r.b = b) && decide (r.mode = m) && decide (r.views = vw)) with
  | some r => ⟨r.nn, r.surRaw⟩
  | none => ⟨NeedOrd.both NeedOrd.none NeedOrd.none, NeedOrd.both NeedOrd.none NeedOrd.none⟩

def cfgOf (d : Dump) : Cfg Nat NeedOrd where
  scc := d.mem
  order := d.order
  kids := d.kidsOf
  none := NeedOrd.none
  msg := fun b n p => Comp.msgOrd n p (d.capeOf b)
  meet := Comp.meetSure
  comp := look d

structure Key where
  b : Nat
  mode : Mode
  keep : Bool
  nn : NeedOrd
  sur : NeedOrd
  prev : Option NeedOrd
  np : NeedOrd
  deriving DecidableEq

def Rec.key (r : Rec) : Key := ⟨r.b, r.mode, r.keep, r.nn, r.sur, r.prev, r.np⟩

def Ev.key (e : Ev Nat NeedOrd) : Key := ⟨e.b, e.mode, e.keep, e.nn, e.sur, e.prev, e.np⟩

def run (d : Dump) : Option (St Nat NeedOrd) := compileSccIn (cfgOf d) false 10 St.empty

def traceOk (d : Dump) : Bool :=
  match run d with
  | none => false
  | some s =>
    decide ((s.tr.map Ev.key : List Key) = (d.comps.map Rec.key : List Key)) &&
      decide (s.sw = d.sweeps) &&
      d.fin.all (fun (b, n) => decide (s.ml b = some n)) && decide (d.fin.length = d.mem.length)

def bOk (d : Dump) : Bool :=
  d.comps.all fun r =>
    r.mode != Mode.done ||
      (decide (r.prev = some r.np) &&
        match (d.comps.filter (fun q => decide (q.b = r.b) && decide (q.mode = Mode.must))).getLast? with
        | some q => decide (q.nn = r.nn)
        | none => false)

def detOk (d : Dump) : Bool :=
  d.comps.all fun r => d.comps.all fun q =>
    !(decide (r.b = q.b) && decide (r.views = q.views) && r.mode != Mode.may && q.mode != Mode.may) ||
      (decide (r.nn = q.nn) && decide (r.surRaw = q.surRaw))

/-- The 23 SCCs of the 18 formulas (`sccloopdump.txt`). -/
def dumps0 : List Dump := dumps.take 23

/-- The 20 SCCs of the cases `MEET` of `tools/hoon/sccloop.py --meet` (`sccloopmeet.txt`, Hoon
2b315ccb): in each, a `%must` compile runs with `keep` set and an entry of `sure.cache`, so the
member's `sur` is `+meet-sure` of what the compile found and the entry. -/
def dumpsM : List Dump := dumps.drop 23

/-- The 16 of track I15 (found by search): the two arguments of `+meet-sure` are equal there. -/
def dumpsI : List Dump := dumpsM.take 16

/-- The 4 of track X2 (`x2u`, `x2v`, `x2w`, `x2d`, constructed): the two arguments differ. -/
def dumpsX : List Dump := dumpsM.drop 16

/-- The `%must` compiles of a dump where `+meet-sure` ran. -/
def Dump.kept (d : Dump) : List Rec :=
  d.comps.filter fun r => decide (r.mode = Mode.must) && r.keep && r.was.isSome

/-- The kept compiles where the two arguments of `+meet-sure` differ: what the compile found
(`surRaw`) is not the entry (`was`). -/
def Dump.keptDiff (d : Dump) : List Rec :=
  d.kept.filter fun r => decide (r.was ≠ some r.surRaw)

#guard dumps.length = 43
#guard dumps.all traceOk
#guard dumps.all detOk
#guard dumps.all bOk
-- Every SCC of the 23 took three sweeps (the last compiles nothing); those of `MEET` up to five.
#guard dumps0.all (fun d => d.sweeps = [true, true, false])
#guard dumpsM.all (fun d => 3 ≤ d.sweeps.length && d.sweeps.length ≤ 5)
-- Compiles per SCC in the loop (`%must`): at most twice the members on the 23.
#guard dumps0.all (fun d => (d.comps.filter (fun r => decide (r.mode = Mode.must))).length ≤ 2 * d.mem.length)
-- A need changed in the second sweep in three SCCs (`%deep`, `%deep4`, `%deep2` or `%rot3`):
-- `need-pessimized` there is not the previous need.
#guard (dumps0.filter (fun d => d.comps.any (fun r => r.mode == Mode.must &&
    match r.prev with | some p => decide (p ≠ r.np) | none => false))).length = 3
-- `+meet-sure` runs nowhere on the 23 (no `%must` compile has `keep`), and at 19 compiles of the
-- 20 of `MEET`.  `traceOk` compares `keep` and the `sur` put, so on these the model's `free` (the
-- tick `ned` of the last need change) and `keptSur` are the compiler's.  At every one the `sur` put
-- is `Comp.meetSure` of what the compile found and the entry.
#guard dumps0.all (fun d => d.kept.isEmpty)
#guard dumps.all (fun d => d.kept.all fun r =>
    match r.was with | some w => decide (r.sur = Comp.meetSure r.surRaw w) | none => false)
-- The 16 of I15: 14 kept compiles, one in each SCC but two, and at ALL 14 the two arguments of
-- the arm are equal (what the compile found is the entry: the arm returns at its first test).
#guard dumpsI.length = 16
#guard (dumpsI.map (fun d => d.kept.length)).sum = 14
#guard (dumpsI.filter (fun d => !d.kept.isEmpty)).length = 14
#guard dumpsI.all (fun d => d.keptDiff.isEmpty)
#guard dumpsI.all (fun d => d.kept.all fun r => decide (r.was = some r.surRaw) && decide (r.sur = r.surRaw))
-- The 4 of X2: a sweep in which the arm gets two DIFFERENT arguments is EXECUTED, and the model
-- (`traceOk` above) makes the compiler's compiles through it.  Kept compiles per SCC, and those
-- with different arguments:
#guard dumpsX.map (fun d => d.kept.length) = [1, 1, 1, 2]
#guard dumpsX.map (fun d => d.keptDiff.length) = [1, 1, 1, 1]
-- `x2u`, `x2v`, `x2w`: the compile found MORE than the entry, the meet is the entry and is not
-- what the compile found (the arm changes `sur`; the entry does not move).  In `x2u` and `x2v`
-- the entry is `none`, in `x2w` it is a shape.
#guard (dumpsX.take 3).all (fun d => d.keptDiff.all fun r =>
    decide (r.sur ≠ r.surRaw) && decide (some r.sur = r.was) && !r.moved)
#guard (dumpsX.take 3).map (fun d => d.keptDiff.map fun r => decide (r.was = some NeedOrd.none)) =
    [[true], [true], [false]]
-- `x2d`: the compile found LESS than the entry (`none` under a shape): the meet is what the compile
-- found, and the entry moves at a kept compile.
#guard (dumpsX.drop 3).all (fun d => d.keptDiff.all fun r =>
    decide (r.sur = r.surRaw) && decide (some r.sur ≠ r.was) && r.moved && decide (r.surRaw = NeedOrd.none))
-- THE ARM `+meet-sure` itself, on unequal arguments: the compiler's arm called on every pair of 34
-- shapes (`sccloop.py --meet`, the records `[%ms a b (meet-sure a b)]`): `Comp.meetSure` gives the
-- arm's product on all 1156 pairs (1114 of unequal shapes); on 478 of them it is neither argument.
#guard meets.length = 1156
#guard (meets.filter (fun (a, b, _) => decide (a ≠ b))).length = 1114
#guard meets.all (fun (a, b, c) => decide (Comp.meetSure a b = c))
#guard (meets.filter (fun (a, b, c) => decide (c ≠ a) && decide (c ≠ b))).length = 478

end Formalization.SkaModel.SccLoop
