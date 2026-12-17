import lemmas.Run.Model.Ska.Member
import lemmas.Run.Model.Ska.RunShape

/-! # The compile of one function in a sweep (track MOD, 2026-12-17)

`member` of `+compile-scc-in` (Hoon lines 3494 to 3638 of `desk/lib/nock-compilation.hoon`) at the modes `%must` and
`%may`.  `dedicated-shape-pass` is defined (line 2814), so `!@` at 3530 takes its second branch: `+run-shape`, then
`+laze-collapse` (`%must`) or `+laze-may` (`%may`), `+bake-need-ord`, and `+sure-of` of the sure need of the `laze`.
`finish` gives `[need 0 ~]` (3595).  `shape-check` is not defined (2817 is a comment), so the two asserts under it
(3576 to 3583, 3627 to 3632) are not compiled.

Crash sites of the arm itself: `?>  ?=(^ less.b)` (3505): `none` at a `%void` sock.  The rest are those of the
arms called (`runShape`, `lazeCollapseT`, `lazeMay`, `bakeNeedOrd`, `sureOfS`, `msgOrdKept`).  `+inlined` (3507) is
not modelled here: the nomm `nm` is its product. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The record `res` of `member` in a sweep (Hoon lines 3541 to 3550): `need-new` (the shape) and the raw `sur`;
with them the `laze` and the state of `+run-shape`, and the collapsed shape before `+bake-need-ord`. -/
structure SweepRes where
  shape : NeedOrd
  sur : NeedOrd
  l : Laze LS
  st : RSt LS
  col : NeedOrd

/-- **The run of `member` in a sweep** (Hoon lines 3541 to 3550). -/
def sweepRes (senv : ShapeEnv) (must : Bool) (nm : Nomm) (less : Sock) : Option SweepRes :=
  match less with
  | Sock.void => Option.none
  | Sock.mk cape _ =>
    (runShape (S := LS) senv Option.none nm GoalS.done rsSt0).bind fun (l, st) =>
      (if must then lazeCollapseT l cape else lazeMay l cape).bind fun col =>
        (bakeNeedOrd col less).bind fun shape =>
          (sureOfS l.sure.ned l.sure.lok cape).map fun sur => ⟨shape, sur, l, st, col⟩

/-- What `member` produces in a sweep: whether the shape or `.sur` changed, the need of the straight put into
`map-local` (its `n-args` is 0 and it has no block), and `.sur` as it is put into `sure.cache`. -/
structure SweepOut where
  chg : Bool
  need : NeedOrd
  sur : NeedOrd

/-- **`member` in a sweep** (Hoon lines 3494 to 3638, `mode` `%must` or `%may`).  `was` is
`(~(get by sure.cache) b)`, `prev` the need of `(~(get by map-local) b)`, `topB` is `(~(gut by top) b [%none ~])`. -/
def memberSweep (senv : ShapeEnv) (b : Bell) (nm : Nomm) (must keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) : Option SweepOut :=
  match b.less with
  | Sock.void => Option.none
  | Sock.mk cape _ =>
    (sweepRes senv must nm b.less).bind fun r =>
      let sur := keptSur false keep was r.sur
      let moved := sur != was.getD NeedOrd.none
      match prev with
      | Option.none => some ⟨moved || r.shape != NeedOrd.none || topB != NeedOrd.none, r.shape, sur⟩
      | some p => (msgOrdKept r.shape p cape).map fun np => ⟨moved || np != p, np, sur⟩

end Comp
end SkaModel
end Formalization
