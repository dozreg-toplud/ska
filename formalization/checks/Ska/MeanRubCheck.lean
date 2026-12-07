import lemmas.Ska.MeanSafeOf

/-! # `MeanRubOk` and `MeanSafe` on hand witnesses (track W28h, TEST ONLY)

`MeanRubOk` (`SoftDonePreOf.lean`) is vacuous on the corpus: no `%mean` call there has tries
(`checks/Ska/DownParDistCheck.lean`).  Here hand-made formulas reach it: `%mean`s over traps whose
bell's sock knows nothing (`sureAt 1` is `some false`, so a `req` need that covers a cell of the trap
is a try), needs `[& this this]`, `this`, `[& this [& this this]]`, the trap from the subject, from a
`%6`, a cons, a `%7`; nested in the trap, in the body, beside another, and with soft `%call` / `%tail`
(`bellC`, `sof` true) in the body and around (`enumM`, 849 formulas), each finished at three final
needs (`ords`), along `finishLFCS2` at `pes = ~` with the map `FM` (`walk`, as `SoftEmitAsk` reads it:
`V` the `softV` where `+soft-done` starts, `g` the state where the entry's `+soft-emit` starts).

Per `%mean` entry with a `req`, the facts (`facts`): tries; `rub` old (`rub < g.re`); `MeanRubOk`;
`MeanSafe` at `g` and where `+soft-done` starts; whether the old `rub` is a source of `req` (the top at
the axis `1`) or a register of the need; `MeanParFree` at `g` and where `+soft-done` starts;
`MeanReqFree`; `out` not reaching the head at `g`.

Two `+sound`s: `sndT` (nothing sound: every `%6` kerfs a goal with a soft bond, `+soft-fork`) and
`sndN` (a `%0` is sound: fewer soft `%mean`s, `%6`s over `%0` branches may fork).

**Result** (the guards): at `sndT` 2547 finishes (all return), 5093 entries with a `req`, 3878 of them
`%mean`, 2234 `%mean`s with tries, 1736 with an OLD `rub` (1464 a source of `req`, 272 a register of
the need); at `sndN` 2547, 2049, 834, 514, 468 (422, 46).  The `rub` clause is NOT vacuous here.
NOTHING FAILS: `MeanRubOk`, `MeanSafe` (both states), and the global split of `meanSafe_of`
(`MeanParFree` at both states, `MeanReqFree`, `out` off the head) hold at every `%mean` entry with a
`req`.  (Settled by track W28i in `checks/Ska/MeanForkCheck.lean`: a fork of a soft bond CAN give a
join registers of the need as parameters; W28i's `MeanBad` is the need's root and the sources of
`req`, which these guards' wider `badRegs` contains.) -/

namespace Formalization
namespace SkaModel
namespace Raw
namespace MeanRubCheck

open Nock Opt Comp Lazy

/-- The trap's bell: a sock that knows nothing (`sureAt 1` is `some false`), need `[& this this]`. -/
def bellT : Bell := ⟨Sock.mk Cape.no (A 0), A 7⟩
/-- A second trap: need `this`. -/
def bellU : Bell := ⟨Sock.mk Cape.no (A 0), A 8⟩
/-- A third trap: need `[& this [& this this]]`. -/
def bellV : Bell := ⟨Sock.mk Cape.no (A 0), A 9⟩
/-- A soft call's callee: need `[& this this]`. -/
def bellC : Bell := ⟨Sock.mk Cape.no (A 0), A 10⟩

def envT : CallEnv :=
  ⟨fun b => if b = bellT then some (NeedOrd.both NeedOrd.this NeedOrd.this)
     else if b = bellU then some NeedOrd.this
     else if b = bellV then some (NeedOrd.both NeedOrd.this (NeedOrd.both NeedOrd.this NeedOrd.this))
     else if b = bellC then some (NeedOrd.both NeedOrd.this NeedOrd.this) else Option.none,
   fun _ => NeedOrd.none, fun _ => false, fun _ => Option.none, fun _ => some false, fun _ _ _ b _ => b = bellC⟩

def sndT : Nomm → NeedOrd → Bool := fun _ _ => false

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

/-- The registers `rub` can be when old: the need's and the sources of `req`. -/
def badRegs (s : SoftCall) : List Nat := flattenNeed s.ned ++ s.req.map (·.1)

def safeB (bl : FM Blob) (sf : FM SoftCall) (s : SoftCall) : Bool :=
  (reachL bl 100000 [s.out] []).all fun z => (badRegs s).all fun r => okAtB bl sf r z

/-- Per entry with a `req`: `[mean, tries, rubOld, meanRubOk, safeAtEmit, safeAtDone, rubSrc, rubNed,
parFreeAtEmit, reqFree, parFreeAtDone, outOffHead]`. -/
def facts (sf3 : FM SoftCall) (g3 g : Comp.Gen FM) (s : SoftCall) : List Bool :=
  match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) : CM FM _) g with
  | Option.none => [false]
  | some ((_, topsC), g1) =>
    let tri := !(softTriesP topsC).isEmpty
    let tom := (topsC.map fun (q, r, _) => (q, r)).reverse
    let rch := reachL g.blocks 100000 [s.out] []
    let (old, ok, src, ned) : Bool × Bool × Bool × Bool := if !tri then (false, true, false, false) else
      match (softConsM tom s.ned 1 s.b.less : CM FM (List Pole × Nat)) g1 with
      | Option.none => (false, false, false, false)
      | some ((_, rub), _) => (decide (rub < g.re),
          !(decide (rub < g.re)) || rch.all (fun z => okAtB g.blocks sf3 rub z),
          s.req.any (·.1 == rub), (flattenNeed s.ned).contains rub)
    let parFree (bl : FM Blob) := (HoonMapKeys.keys bl).all fun k => match bl.f k with
      | some b => (badRegs s).all fun r => !b.par.contains r
      | Option.none => true
    let reqFree := (tapF sf3).all fun (_, c) => c.head == s.head ||
      c.req.all fun p => (flattenNeed p.2).all fun y => !(badRegs s).contains y
    [s.kin == 2, tri, old, ok, safeB g.blocks sf3 s, safeB g3.blocks sf3 s, src, ned,
     parFree g.blocks, reqFree, parFree g3.blocks, !rch.contains s.head]

def walk (sf3 : FM SoftCall) (g3 : Comp.Gen FM) : List (Nat × SoftCall) → Comp.Gen FM → List (List Bool) → Option (List (List Bool))
  | [], _, acc => some acc.reverse
  | (o, s) :: rest, g, acc =>
    let acc := if s.req.isEmpty then acc else facts sf3 g3 g s :: acc
    match (softEmit o s : CM FM Unit) g with
    | Option.none => Option.none
    | some (_, g') => walk sf3 g3 rest g' acc

def run (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Option (List (List Bool)) :=
  (runLCS2 (S := LS) (Map := FM) envT snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        if g3.g.drop then some [] else walk g3.soft g3.g (tapF g3.soft) g3.g []

def mB (b : Bell) (p q : Nomm) : Nomm := Nomm.mean p b q (A 5) Option.none
/-- A soft call of `bellC` on the subject `p`. -/
def cT (p : Nomm) : Nomm := Nomm.n2 p (Nomm.n1 (A 10)) (some (bellC, Option.none))

def baseP : List Nomm :=
  [Nomm.n0 1, Nomm.n0 2, Nomm.n0 3, Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 7),
   Nomm.cons (Nomm.n0 2) (Nomm.n0 3), Nomm.n7 (Nomm.n0 3) (Nomm.n0 1),
   Nomm.n6 (Nomm.n0 2) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)) (Nomm.cons (Nomm.n0 7) (Nomm.n0 6)),
   Nomm.n6 (Nomm.n0 2) (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 0))) (Nomm.n0 3)]

def baseQ : List Nomm :=
  [Nomm.n0 1, Nomm.n0 3, Nomm.n1 (A 0), Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 7),
   Nomm.cons (Nomm.n0 2) (Nomm.n0 3)]

def bells : List Bell := [bellT, bellU, bellV]

/-- One `%mean`, then nested in `p`, in `q`, and two in a cons. -/
def enumM : List Nomm :=
  let one := bells.flatMap fun b => baseP.flatMap fun p => baseQ.map fun q => mB b p q
  let small := bells.flatMap fun b => (baseP.take 3).flatMap fun p => (baseQ.take 3).map fun q => mB b p q
  one ++ small.flatMap (fun m => bells.flatMap fun b =>
    [mB b m (Nomm.n0 1), mB b (Nomm.n0 1) m, Nomm.cons m (mB b (Nomm.n0 2) (Nomm.n0 3)),
     mB b (Nomm.n0 2) (Nomm.n6 (Nomm.n0 2) m (Nomm.n0 7)),
     mB b m (cT (Nomm.n0 1)), mB b (Nomm.n0 1) (Nomm.cons (cT (Nomm.n0 2)) m), cT m,
     Nomm.cons (cT (Nomm.n0 1)) m, mB b (cT m) (Nomm.n0 3)])

def ords : List NeedOrd :=
  [NeedOrd.this, NeedOrd.both NeedOrd.this NeedOrd.this,
   NeedOrd.both NeedOrd.this (NeedOrd.both NeedOrd.this NeedOrd.this)]

/-- Finishes, entries with a `req`, of them `%mean`, `%mean`s with tries, of them with an old `rub`,
of these a source of `req`, a register of the need; then over the `%mean` entries with a `req` the
failures of `MeanRubOk`, `MeanSafe` at the entry's `+soft-emit` and where `+soft-done` starts,
`MeanParFree` at both, `MeanReqFree`, `out` off the head. -/
def tally (snd : Nomm → NeedOrd → Bool) : List Nat :=
  let xs := enumM.flatMap fun nm => ords.filterMap fun o => run snd nm o Cape.no
  let cs0 := xs.flatten
  let cs := cs0.filter (·.getD 0 false)
  let mt := cs.filter (·.getD 1 false)
  let mo := mt.filter (·.getD 2 false)
  let fails (i : Nat) := (cs.filter (!·.getD i false)).length
  [xs.length, cs0.length, cs.length, mt.length, mo.length, (mo.filter (·.getD 6 false)).length,
   (mo.filter (·.getD 7 false)).length, fails 3, fails 4, fails 5, fails 8, fails 10, fails 9, fails 11]

-- THE CHECK: old `rub`s at 1736 / 468 `%mean` calls with tries; nothing fails
#guard tally sndT = [2547, 5093, 3878, 2234, 1736, 1464, 272, 0, 0, 0, 0, 0, 0, 0]
#guard tally sndN = [2547, 2049, 834, 514, 468, 422, 46, 0, 0, 0, 0, 0, 0, 0]

end MeanRubCheck
end Raw
end SkaModel
end Formalization

