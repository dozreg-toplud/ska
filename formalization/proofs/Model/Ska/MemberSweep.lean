import proofs.Model.Ska.Member
import proofs.Model.Ska.RunShape

/-! # The compile of one function in a sweep

`member` of `+compile-scc-in` (Hoon lines 4142 to 4290 of `desk/lib/nock-compilation.hoon`) at the modes `%must` and
`%may`.  `dedicated-shape-pass` is defined (line 3088), so `!@` at 4182 takes its second branch: `+run-shape`, then
`+laze-collapse` (`%must`) or `+laze-may` (`%may`), `+bake-need-ord`, and `+sure-of` of the sure need of the `laze`.
`finish` gives `[need 0 ~]` (3681).  `shape-check` is not defined (2903 is a comment), so the two asserts under it
(3662 to 3669, 3713 to 3718) are not compiled.

Crash sites of the arm itself: `?>  ?=(^ less.b)` (3591): `none` at a `%void` sock.  The rest are those of the
arms called (`runShape`, `lazeCollapseT`, `lazeMay`, `bakeNeedOrd`, `sureOfS`, `msgOrdKept`).  `+inlined` (3593) is
not modelled here: the nomm `nm` is its product. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The record `res` of `member` in a sweep (Hoon lines 4194 to 4203): `need-new` (the shape) and the raw `sur`;
with them the `laze` and the state of `+run-shape`, and the collapsed shape before `+bake-need-ord`. -/
structure SweepRes where
  shape : NeedOrd
  sur : NeedOrd
  l : Laze LS
  st : RSt LS
  col : NeedOrd

/-- **The run of `member` in a sweep** (Hoon lines 4194 to 4203).  `hel` and `fre` are
`(~(gut by held.long-ska) b [| |])`: the collapse of a `%must` sweep reads both (`+laze-collapse` with the lore
and `fre`), that of a `%may` sweep reads `fre` (`+laze-may` with the cape of the bell and `fre`). -/
def sweepRes (senv : ShapeEnv) (must : Bool) (nm : Nomm) (less : Sock) (hel fre : Cape) : Option SweepRes :=
  match less with
  | Sock.void => Option.none
  | Sock.mk cape _ =>
    (runShape (S := LS) senv nm GoalS.done rsSt0).bind fun (l, st) =>
      (if must then lazeCollapseH l ⟨cape, hel⟩ fre else lazeMayH l cape fre).bind fun col =>
        (bakeNeedOrd col less).bind fun shape =>
          (sureOfS l.sure.ned l.sure.lok cape).map fun sur => ⟨shape, sur, l, st, col⟩

/-- What `member` produces in a sweep: whether the shape or `.sur` changed, the need of the straight put into
`map-local` (its `n-args` is 0 and it has no block), and `.sur` as it is put into `sure.cache`. -/
structure SweepOut where
  chg : Bool
  need : NeedOrd
  sur : NeedOrd

/-- **`member` in a sweep** (Hoon lines 4143 to 4291, `mode` `%must` or `%may`).  `senv.mine` is `mine.gen`, which
`member` sets by `=.  mine.gen  (~(got by rets.cache) b)`: the driver does the `got` and hands the environment
with that `mine` (`Drv.sweepMember`).  `was` is
`(~(get by sure.cache) b)`, `prev` the need of `(~(get by map-local) b)`, `topB` is `(~(gut by top) b [%none ~])`. -/
def memberSweep (senv : ShapeEnv) (b : Bell) (nm : Nomm) (hel fre : Cape) (must keep : Bool)
    (was prev : Option NeedOrd) (topB : NeedOrd) : Option SweepOut :=
  match b.less with
  | Sock.void => Option.none
  | Sock.mk cape _ =>
    (sweepRes senv must nm b.less hel fre).bind fun r =>
      let sur := keptSur false keep was r.sur
      let moved := sur != was.getD NeedOrd.none
      match prev with
      | Option.none => some ⟨moved || r.shape != NeedOrd.none || topB != NeedOrd.none, r.shape, sur⟩
      | some p =>
        ((msgOrdKept r.shape p ⟨cape, hel⟩).bind fun k => heldOut k fre).map fun np => ⟨moved || np != p, np, sur⟩

end Comp
end SkaModel
end Formalization
