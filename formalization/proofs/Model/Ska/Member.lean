import proofs.Sound.Run.LawRun
import proofs.Model.Ska.CoerceLazy
import proofs.Model.Ska.CoerceSoftArm
import proofs.Model.Ska.BakeNeed
import proofs.Model.Ska.ShapeCollapse
import proofs.Model.Ska.SccLoopSoftTry

/-! # The compile of one function: `member` of `+compile-scc-in` in the final pass

The model of the gate `member` of `+compile-scc-in` (Hoon lines 4142 to 4290 of `desk/lib/nock-compilation.hoon`) at
the mode `%done`, as ONE composition of the models of the arms it runs, in the Hoon's order:

1. `?>  ?=(^ less.b)` (3591);
2. `+run` of the nomm on `[%done ~]` with `mono` `|` (3639): `runModel false`, from the state
   `*line-short` at the mode `%run` (`gen0`, with no soft call);
3. `+collapse-shape`: `collapseShapeS`, which is `+shape-collapse` (`shapeColH`) and
   `+need-ord-alloc-regs` (`needOrdAllocRegs`);
4. `+bake-need` with `less.b` (3642): `bakeNeed`;
5. `+sure-of` of the sure part of `laz` (3644): `sureOfS`; `need-new` is `+need-to-ordered` of `ned.bak`;
6. `.sur` as it is kept (3649 to 3659): `keptSur`;
7. `finish` (3674 to 3694): `finishS`, which is `+coerce-lazy` (`coerceLazyLS`), `+soft-done` (`softDone (softEmit mine)`),
   the load of the baked registers (`addOps`), and `+to-straight` of the block, or of the product of `+coerce-soft`
   at a pessimized shape (`finPes`);
8. the choice of the pessimized shape (3702 to 3723): `+msg-need-ord-kept` of `need-new` with the previous shape
   (`msgOrdKept`), through `+held-out` (`heldOut`).

The nomm is the product of `+inlined` (3593), a parameter here, as the callees are (`CallEnv`: `+callee-need`,
`+callee-sure`, the flags of the code table, the rings).  The two debug assertions (3662 to 3669, 3713 to 3718) are
compiled out: `shape-check` is commented at 2903, so `!@` takes its first branch.  The branch of
`!@  dedicated-shape-pass` (3616) is the second one: the wing is defined at 2900.

Crash sites of `member` itself (each is `none` here, at the same place): `?>  ?=(^ less.b)` (3591), in `memberRes` and
`memberDone`; `?>  =(~ args.then.nex)` of `+collapse-shape`, in `collapseShapeS`.  The others are those of
the arms, in their modules. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

section Generic
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- An empty `soft.gen` and `sofp.gen` on a state. -/
def GenSf.ofGen (g : Gen Map) : GenSf Map := ⟨g, HoonMap.empty, HoonMap.empty⟩

/-- **`+collapse-shape`**: the shape of the subject with registers allocated, the lazy need and the
block of the `next`.  `none` where an argument is left (`?>  =(~ args.then.nex)`). -/
def collapseShapeS (nex : NextL S) (less : Lore) (fre : Cape) : CM Map (Need × Lazy S × Nat) := fun g =>
  if nex.th.args ≠ [] then Option.none else
  (shapeColH nex.laz less fre).bind fun ord =>
    (needOrdAllocRegs ord g).map fun (nedF, g') => ((nedF, nex.laz, nex.th.there), g')

/-- The record `res` of `member` (Hoon lines 4174 to 4180): `need-new`, `laz`, `ned-final`, `bak`, `o`, `sur`. -/
structure MemRes (S : Type) where
  needNew : NeedOrd
  laz : Lazy S
  nedFinal : Need
  bak : Need × List (Nat × Noun)
  o : Nat
  sur : NeedOrd

/-- `.sur` as `member` keeps it (Hoon lines 4220 to 4224): as it was found, or, at `keep`, what the sweeps found
(the final pass) or the meet with what was found before (a sweep). -/
def keptSur (done keep : Bool) (was : Option NeedOrd) (sur : NeedOrd) : NeedOrd :=
  match was with
  | Option.none => sur
  | some w => if !keep then sur else if done then w else meetSure sur w

/-- **`finish`** of `member` at `%done` (Hoon lines 4241 to 4261): `+coerce-lazy`, `+soft-done`, the load of the
baked registers, and `+to-straight` of the block (`pessimized` is `~`) or of the product of `+coerce-soft`. -/
def finishS [HoonMapKeys Map] (ring : Bell → Option Ring) (mine : Rets) (tapS : Map SoftCall → List (Nat × SoftCall))
    (b : Bell) (cape : Cape) (r : MemRes S) (pes : Option NeedOrd) (st : GenSf Map) : Option (Straight Map) :=
  (coerceLazyLS r.nedFinal cape r.o r.laz st).bind fun (_, g3) =>
    (softDone (softEmit mine) tapS g3).bind fun g3' =>
      (addOps r.o (r.bak.2.map fun (reg, v) => Pole.imm v reg) g3').bind fun (_, g4) =>
        finPes ring mine (pes.map fun np => (b, np)) r.bak.1 r.o g4

/-- What `member` produces at `%done`: whether the shape or `.sur` changed, the straight, and `.sur` as it is put
into `sure.cache`. -/
structure MemOut (Map : Type → Type) where
  chg : Bool
  str : Straight Map
  sur : NeedOrd

end Generic

/-- **The run of `member` at `%done`** (Hoon lines 4203 to 4212) on the nomm `nm` of a bell whose sock is `less`:
the record `res` and the state after `+collapse-shape`.  `hel` and `fre` are the entry of the bell in
`held.long-ska`, `(~(gut by held.long-ska) b [| |])`: what every call site holds of the bell's subject, which with
the cape of the sock is the lore `lor` of the collapse, and what every call site makes anew for the call. -/
def memberRes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (less : Sock) (hel fre : Cape) :
    Option (MemRes LS × GenSf TM) :=
  match less with
  | Sock.void => Option.none
  | Sock.mk cape _ =>
    (runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
      (collapseShapeS nex ⟨cape, hel⟩ fre g1.g).bind fun ((nedF, laz, o), g2) =>
        (bakeNeed nedF less).bind fun bak =>
          (sureOfS (needToOrd laz.sure.ned) laz.sure.lok cape).map fun sur =>
            (⟨needToOrd bak.1, laz, nedF, bak, o, sur⟩, { g1 with g := g2 })

/-- **`member` at `%done`** (Hoon lines 4143 to 4291): the compile of the function `b` whose inlined nomm is `nm`.
`env.mine` is `mine.gen`, which `member` sets by `=.  mine.gen  (~(got by rets.cache) b)`: the driver does the
`got` and hands the environment with that `mine` (`Drv.doneMember`).
`was` is `(~(get by sure.cache) b)`, `prev` the need of `(~(get by map-local) b)`, `topB` is
`(~(gut by top) b [%none ~])` (the final pass gives an empty `top`, so `[%none ~]`), `hel` and `fre` are
`(~(gut by held.long-ska) b [| |])`. -/
def memberDone (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (hel fre : Cape) (keep : Bool)
    (was prev : Option NeedOrd) (topB : NeedOrd) : Option (MemOut TM) :=
  match b.less with
  | Sock.void => Option.none
  | Sock.mk cape _ =>
    (memberRes env snd nm b.less hel fre).bind fun (r, st) =>
      let sur := keptSur true keep was r.sur
      let moved := sur != was.getD NeedOrd.none
      match prev with
      | Option.none =>
        (finishS env.ring env.mine TreapMap.tap b cape r Option.none st).map fun s =>
          ⟨moved || r.needNew != NeedOrd.none || topB != NeedOrd.none, s, sur⟩
      | some p =>
        ((msgOrdKept r.needNew p ⟨cape, hel⟩).bind fun k => heldOut k fre).bind fun np =>
          (finishS env.ring env.mine TreapMap.tap b cape r (if np = r.needNew then Option.none else some np) st).map fun s =>
            ⟨moved || np != p, s, sur⟩

end Comp
end SkaModel
end Formalization
