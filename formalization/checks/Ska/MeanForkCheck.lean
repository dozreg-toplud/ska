import lemmas.Ska.MeanSafeOf

/-! # A fork of a soft bond, and `SoftEmitAsk` on it (track W28i, TEST ONLY)

W28h asked whether `+fork` of a soft bond can give a join (`+fork-need`'s `barg`, whose parameters are
the registers of the bond's sure need) registers of the entry's need.  It can: when `+sound` holds of
both branches of a `%6` for the bond's need, `+soft-fork` is false and the `%6` forks its goal.  If the
bond is forked whole, nothing asks at the key after (`req = ~`, the entry is no `%mean` with tries).
If a cons in the trap split the bond first (`+split` hands the bond to both halves), one half is forked
and the other is taken apart at the finish: the entry keeps a `req`, and a block has registers of its
need as parameters.  So `MeanParFree` over EVERY register of the need is false (the guard's fifth
number); W28i's `MeanBad` is the ROOT of the need and the sources of `req`, the only registers `rub` can
be (`softConsM_reg`), and those are no parameter.

Witnesses: `%mean`s over traps whose `%6`s have `%0` branches (`F1`, alone, in a cons on either side,
nested), traps that make atoms (`%3`, `%5`, a `%6` of loobeans: `+crash-need` asks with a register of
the run, a proxy), four bells (`[& this this]`, `[& this [& this this]]`, `[& [& this this] this]`,
`[& [& this this] [& this this]]`), `+sound` of `%0` and of `%6`s over sound branches (`sndS`), along
`finishLFCS2` at `pes = ~` as `SoftEmitAsk` reads it (`FM`, three final needs).

**Result** (`sndS` / `sndN`): 1188 finishes, 1044 / 1188 `%mean` entries; 102 / 246 whole forks; 942
with a `req`, of them 180 / 108 with a register of the need as a parameter where `+soft-done` starts
(the FINDING); 628 / 658 with tries and an OLD `rub`; `MeanParFree` and `MeanReqFree` at W28i's
`MeanBad`, `out` off the head, `MeanSafe` and `MeanRubOk` never fail (15 s). -/

namespace Formalization
namespace SkaModel
namespace Raw
namespace MeanForkCheck

open Nock Opt Comp Lazy

/-- The trap's bell: a sock that knows nothing (`sureAt 1` is `some false`), need `[& this this]`. -/
def bellT : Bell := ⟨Sock.mk Cape.no (A 0), A 7⟩
/-- A second trap: need `[& this [& this this]]`. -/
def bellV : Bell := ⟨Sock.mk Cape.no (A 0), A 9⟩
/-- A soft call's callee: need `[& this this]`. -/
def bellC : Bell := ⟨Sock.mk Cape.no (A 0), A 10⟩

/-- A second `+sound`: a `%0` is sound, so a `%6` whose branches are `%0`s forks its goal (with a
soft bond: `+soft-fork` is false) instead of kerfing it. -/
def sndN : Nomm → NeedOrd → Bool := fun nm _ => match nm with | Nomm.n0 _ => true | _ => false

def tapF (m : FM SoftCall) : List (Nat × SoftCall) :=
  (HoonMapKeys.keys m).filterMap fun k => (m.f k).map (k, ·)

def succs (bl : FM Blob) (x : Nat) : List Nat :=
  match bl.f x with | some b => (getJmps b.fin).map (·.there) | Option.none => []

def reachL (bl : FM Blob) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, x :: rest, seen => if seen.contains x then reachL bl n rest seen else reachL bl n (succs bl x ++ rest) (x :: seen)

def okAtB (bl : FM Blob) (sf : FM SoftCall) (r z : Nat) : Bool :=
  !(softV sf z).contains r && match bl.f z with | some b => !b.par.contains r | Option.none => true

def mB (b : Bell) (p q : Nomm) : Nomm := Nomm.mean p b q (A 5) Option.none
/-- A soft call of `bellC` on the subject `p`. -/
def cT (p : Nomm) : Nomm := Nomm.n2 p (Nomm.n1 (A 10)) (some (bellC, Option.none))

def baseQ : List Nomm :=
  [Nomm.n0 1, Nomm.n0 3, Nomm.n1 (A 0), Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 7),
   Nomm.cons (Nomm.n0 2) (Nomm.n0 3)]

def ords : List NeedOrd :=
  [NeedOrd.this, NeedOrd.both NeedOrd.this NeedOrd.this,
   NeedOrd.both NeedOrd.this (NeedOrd.both NeedOrd.this NeedOrd.this)]


def bellW : Bell := ⟨Sock.mk Cape.no (A 0), A 11⟩
def bellX : Bell := ⟨Sock.mk Cape.no (A 0), A 12⟩

def envF : CallEnv :=
  ⟨fun b => if b = bellT then some (NeedOrd.both NeedOrd.this NeedOrd.this)
     else if b = bellV then some (NeedOrd.both NeedOrd.this (NeedOrd.both NeedOrd.this NeedOrd.this))
     else if b = bellW then some (NeedOrd.both (NeedOrd.both NeedOrd.this NeedOrd.this) NeedOrd.this)
     else if b = bellX then some (NeedOrd.both (NeedOrd.both NeedOrd.this NeedOrd.this) (NeedOrd.both NeedOrd.this NeedOrd.this))
     else if b = bellC then some (NeedOrd.both NeedOrd.this NeedOrd.this) else Option.none,
   fun _ => NeedOrd.none, fun _ => false, fun _ => Option.none, fun _ => some false, fun _ _ _ b _ => b = bellC⟩

/-- `+sound`: a `%0`, and a `%6` whose branches are; a cons is not (so the trap of a `%mean` that is a
cons makes a soft entry, and a `%6` inside it may fork its half of the bond). -/
def sndS : Nomm → NeedOrd → Bool
  | Nomm.n0 _, _ => true
  | Nomm.n6 _ q r, n => sndS q n && sndS r n
  | _, _ => false

def rootOf : Need → List Nat
  | Need.this r => [r]
  | Need.both r _ _ => [r]
  | _ => []

/-- `MeanBad` (track W28i): the root of the need and the sources of `req`. -/
def badN (s : SoftCall) : List Nat := rootOf s.ned ++ s.req.map (·.1)

def parHas (bl : FM Blob) (rs : List Nat) : Bool := (HoonMapKeys.keys bl).any fun k => match bl.f k with
  | some b => rs.any fun r => b.par.contains r
  | Option.none => false

/-- Per `%mean` entry: `[req ≠ ~, tries, rub old, MeanRubOk, a register of the need a parameter (g3),
MeanParFree (g3), MeanReqFree, out off the head (g), MeanSafe (g)]`. -/
def facts (sf3 : FM SoftCall) (g3 g : Comp.Gen FM) (s : SoftCall) : List Bool :=
  let rch := reachL g.blocks 100000 [s.out] []
  let (tri, old, ok) : Bool × Bool × Bool :=
    match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) : CM FM _) g with
    | Option.none => (false, false, false)
    | some ((_, topsC), g1) =>
      if (softTriesP topsC).isEmpty then (false, false, true) else
      match (softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) s.ned 1 s.b.less : CM FM (List Pole × Nat)) g1 with
      | Option.none => (true, false, false)
      | some ((_, rub), _) => (true, decide (rub < g.re), !(decide (rub < g.re)) || rch.all (fun z => okAtB g.blocks sf3 rub z))
  let reqFree := (tapF sf3).all fun (_, c) => c.head == s.head ||
    c.req.all fun p => (flattenNeed p.2).all fun y => !(badN s).contains y
  [!s.req.isEmpty, tri, old, ok, parHas g3.blocks (flattenNeed s.ned), !parHas g3.blocks (badN s), reqFree,
   !rch.contains s.head, rch.all fun z => (badN s).all fun r => okAtB g.blocks sf3 r z]

def walk (sf3 : FM SoftCall) (g3 : Comp.Gen FM) : List (Nat × SoftCall) → Comp.Gen FM → List (List Bool) → Option (List (List Bool))
  | [], _, acc => some acc.reverse
  | (o, s) :: rest, g, acc =>
    let acc := if s.kin == 2 then facts sf3 g3 g s :: acc else acc
    match (softEmit o s : CM FM Unit) g with
    | Option.none => Option.none
    | some (_, g') => walk sf3 g3 rest g' acc

def run (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) : Option (List (List Bool)) :=
  (runLCS2 (S := LS) (Map := FM) envF snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      (coerceLazyLS nedFinal Cape.no nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        if g3.g.drop then some [] else walk g3.soft g3.g (tapF g3.soft) g3.g []

def F1 : Nomm := Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 7)
def traps : List Nomm :=
  [F1, Nomm.cons (Nomm.n0 2) F1, Nomm.cons F1 (Nomm.n0 3), Nomm.cons F1 F1, Nomm.n7 (Nomm.n0 1) F1,
   Nomm.cons (Nomm.n0 2) (Nomm.n6 (Nomm.n0 2) F1 (Nomm.n0 7)), Nomm.cons (Nomm.n6 (Nomm.n0 3) F1 F1) (Nomm.n0 2),
   Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 3) F1),
   Nomm.n3 (Nomm.n0 2), Nomm.n5 (Nomm.n0 2) (Nomm.n0 3), Nomm.n6 (Nomm.n0 2) (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n0 6) (Nomm.n0 7)),
   Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n0 6) (Nomm.n0 7), Nomm.cons (Nomm.n0 2) (Nomm.n3 (Nomm.n0 3)),
   Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)), Nomm.cons (Nomm.n0 2) (Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n1 (A 0)))]
def bellsF : List Bell := [bellT, bellV, bellW, bellX]
def enumF : List Nomm :=
  (bellsF.flatMap fun b => traps.flatMap fun p => baseQ.map fun q => mB b p q) ++
  (bellsF.flatMap fun b => (traps.take 8).flatMap fun p => [mB b (mB bellT p (Nomm.n0 1)) (Nomm.n0 3),
     Nomm.cons (mB b p (Nomm.n0 3)) (mB b (Nomm.n0 2) (Nomm.n0 3)), cT p])

/-- Finishes; `%mean` entries; whole forks (`req = ~`, a register of the need a parameter); with a
`req`; of them the FINDING (a register of the need a parameter); with tries; old `rub`; then the
failures over the entries with a `req`: `MeanParFree`, `MeanReqFree`, `out` off the head, `MeanSafe`,
`MeanRubOk`. -/
def tally (snd : Nomm → NeedOrd → Bool) : List Nat :=
  let xs := enumF.flatMap fun nm => ords.filterMap fun o => run snd nm o
  let es := xs.flatten
  let rq := es.filter (·.getD 0 false)
  let fails (i : Nat) := (rq.filter (!·.getD i false)).length
  [xs.length, es.length, (es.filter fun l => !l.getD 0 false && l.getD 4 false).length, rq.length,
   (rq.filter (·.getD 4 false)).length, (rq.filter (·.getD 1 false)).length, (rq.filter (·.getD 2 false)).length,
   fails 5, fails 6, fails 7, fails 8, fails 3]

-- THE CHECK: forks give joins registers of the need (102 / 246 whole, 180 / 108 split with a `req`:
-- `MeanParFree` over every register of the need is false); the root and the sources never are, and
-- `SoftEmitAsk`'s two facts, `out` off the head, `MeanSafe` and `MeanRubOk` hold at 628 / 658 old `rub`s
#guard tally sndS = [1188, 1044, 102, 942, 180, 628, 628, 0, 0, 0, 0, 0]
#guard tally sndN = [1188, 1188, 246, 942, 108, 658, 658, 0, 0, 0, 0, 0]

end MeanForkCheck
end Raw
end SkaModel
end Formalization
