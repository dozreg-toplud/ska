import lemmas.Link.Drv.BodyAlone
import lemmas.Link.Drv.CompileScc
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Link.ModelEq.KTree
import lemmas.Hoon.RollUni
import lemmas.Link.Sco.Enc
import lemmas.Link.Lib.JugOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of the passes of `+compile-scc-in` on the pill's formula (track DRV, run five)

`BodyInv.lean` takes the Nock of the passes as six functions on nouns (`ClassN`) with the equations of the Hoon
text between them (`ClassLaws`).  Here the functions get their instance on the pill and the equations are proved
of the pill's formula, in plain `nock`, by hand: the formula of `s6/compile-scc-in/$` is `fol3` of table `Drv`
(`compile_scc_in_hit_fol`), cut into its parts by the kernel (`fol3_skel`; the nouns below are written by
`S/drv/r5/mk.py` from the dump's formula, and `fol3_skel` checks them against the table).

Hoon (`desk/lib/nock-compilation.hoon` 3461 to 3655):

```hoon
?:  (levy ~(tap in scc) ~(has by nary.cache))  ..            ::  csiLevyF, csiHitF
=|  map-local=(map bell straight)
=/  kids=(jug bell bell)  ..                                 ::  csiKidsF
=/  done=?  &(?=([* ~ ~] scc) !(~(has ju kids) n.scc n.scc)) ::  csiDoneF
=/  member  ..                                               ::  csiMemMk: the gate [csiMemBody csiMemBunt ctx]
=/  final                                                    ::  csiFinMk: the gate [csiFinBody bunt [member ctx]]
  |=  [keep=? map-local=(map bell straight) cache=comp-cache]
  =;  [m=(map bell straight) c=comp-cache]
    [m c(nary (~(uni by nary.c) m))]                         ::  csiFinKF
  %+  roll  ~(tap in scc)                                    ::  csiFinRoll
  |=  [b=bell m=_map-local c=_cache]
  =/  r  (member b %done keep m ~ c)
  [+<.r +>.r]                                                ::  csiFinGate
?:  done  (final | map-local cache)                          ::  csiAloneF
..                                                           ::  csiFixF
```

* **The instance**: the gate of the roll of `final` reads of its core only `member` and `keep`, so it is a
  function of the gate `member` alone: `finG mb mc keep [m c] b` slams `member` (battery `mb`, context `mc`) on
  `[b %done keep m ~ c]` and returns `[+<.r +>.r]` (`finGate_run`).  What stands behind the roll reads only the
  roll's product and the library: `finKG` (`finK_run`).
* **`finBody_run`**: the body of `final` on its core is `finKG` of the roll of `finG` over `~(tap in scc)`, an
  equation of `Option Noun` (`roll_gate_M`: the roll of a gate that may crash).
* **`finKG_law`**: `ClassLaws.finK` of `finKG` (`+uni:by`: `uni_by`).
* **The prefix at a miss**: `csiLevy_run` (the test of the cache is `flag` of "every member has a straight"),
  `csiKids_run` (`kids` is the jug `kidsJ L sc`: at each member its callees in `calls.long-ska` that are
  members), `csiDone_run` (`done` is the model's `Drv.alone`, on a table whose `calls` is the state's: `hT`),
  **`csi_miss_run`**: at a miss the whole is, by `Drv.alone`, the body of `final` on `[| ~ cache]` or the fixed
  point `csiFixF` on the subject with the two gates.
* **`csi_alone`**: `ClassLaws.alone` of the pill; **`bodyOne_alone_pill`**: `BodyOne` at a class alone with both
  equations paid; what is left there is the member step `hF`.
* The ties to the state and their payers: `longNoun_calls` (the bridge writes `calls.long-ska` as `callsNoun L`),
  `tabX_calls` (the driver's table reads the same `calls`).  Of the outer context: `slot? 65535 outC = some
  layer2` and the bunt of `bell` (`csiBell_drvK` at the pill's core `drvK`).

The library runs in plain `nock`: the links of `lemmas/Link/Lib` (stated for `minkR`) through `nock_of_minkR` at
the library `rpLib` with no scry gate.  Checked against false variants (`S/drv/r5/NegTest{1,2,3}.lean`: `done` as
`flag (!alone)`, the two branches of `csi_miss_run` swapped, the test of the cache negated: each is rejected).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-! ## The parts of the formula (written by `S/drv/r5/mk.py`, checked by `fol3_skel`) -/

noncomputable section Parts

/-- The part at axis 17178672893 of `fol3`. -/
def csiFinGate : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 0) (A 62)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1701736292)))) (C (C (A 0) (A 124)) (C (C (A 0) (A 58)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 59)))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 10)) (C (A 0) (A 11)))))

/-- The part at axis 2088829 of `fol3`. -/
def csiKidsGate : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) (C (A 9) (C (A 85) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 2027))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 252))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 1048503 of `fol3`. -/
def csiFinKF : Noun :=
  (C (C (A 0) (A 4)) (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 686) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2))))))))) (C (A 0) (A 5)))))

/-- The part at axis 1048502 of `fol3`. -/
def csiFinRoll : Noun :=
  (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 2044))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (C (A 1) csiFinGate) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 262125 of `fol3`. -/
def csiFinBody : Noun :=
  (C (A 8) (C csiFinRoll csiFinKF))

/-- The part at axis 262061 of `fol3` (1064 cells), kept whole. -/
def csiMemBody : Noun := (slot? 262061 fol3).getD (A 0)

/-- The part at axis 18014398508941053 of `fol3` (358 cells), kept whole. -/
noncomputable def csiSwGate : Noun := (slot? 18014398508941053 fol3).getD (A 0)

/-- The part at axis 35184372087802 of `fol3` (126 cells), kept whole. -/
noncomputable def csiPrintF : Noun := (slot? 35184372087802 fol3).getD (A 0)

/-- The part at axis 8796093021951 of `fol3`. -/
def csiLoopFin : Noun :=
  (C (A 8) (C (C (A 0) (A 510)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 0) (A 16382)) (C (A 0) (A 524279))))) (C (A 0) (A 2))))))))

/-- The part at axis 8796093021950 of `fol3`. -/
def csiLoopAgain : Noun :=
  (C (A 8) (C csiPrintF (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 131063) (C (A 0) (A 11))) (C (A 10) (C (C (A 4094) (C (A 0) (A 10))) (C (A 10) (C (C (A 14) (C (A 10) (C (C (A 2) (C (A 1) (A 1))) (C (A 0) (A 4))))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 14)))) (C (A 0) (A 3))))))))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 1099511627742 of `fol3`. -/
def csiSwRoll : Noun :=
  (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 254)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 0) (A 14)) (C (C (A 0) (A 4094)) (C (A 0) (A 131063))))) (C (C (A 1) csiSwGate) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 549755748093 of `fol3`. -/
def csiMayGate : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 0) (A 62)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7954797)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (C (A 0) (A 58)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 59)))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 6)) (C (A 0) (A 7)))))

/-- The part at axis 68719476733 of `fol3`. -/
def csiLoopBody : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C csiSwRoll (C (A 6) (C (C (A 0) (A 8)) (C csiLoopAgain csiLoopFin)))))))

/-- The part at axis 536870910 of `fol3`. -/
def csiTopF : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 766) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) (C (A 0) (A 12))) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))

/-- The part at axis 268434941 of `fol3` (260 cells), kept whole. -/
noncomputable def csiOrderBody : Noun := (slot? 268434941 fol3).getD (A 0)

/-- The part at axis 8388607 of `fol3`. -/
def csiMayK : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 8183) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C csiTopF (C (A 8) (C (C (A 1) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) csiLoopBody) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))))

/-- The part at axis 8388606 of `fol3`. -/
def csiMayF : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 12198) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 382) (C (A 0) (A 8191)))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 22) (C (A 0) (A 1023)))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 4087)))) (C (C (A 1) csiMayGate) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))))

/-- The part at axis 524286 of `fol3`. -/
def csiOrderF : Noun :=
  (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 33554431)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 4092))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) csiOrderBody) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

/-- The part at axis 131071 of `fol3` (1035 cells): the fixed point, Hoon 3675 to 3762 (cut in run six: the DFS
of `order`, the `%may` roll, `top`, the loop). -/
def csiFixF : Noun :=
  (C (A 8) (C csiOrderF (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C csiMayF csiMayK))))))

/-- The part at axis 131070 of `fol3`. -/
def csiAloneF : Noun :=
  (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (C (A 0) (A 126)) (C (A 0) (A 4087))))) (C (A 0) (A 2))))))))

/-- The part at axis 131029 of `fol3` (12 cells), kept whole. -/
def csiMemBunt : Noun := (slot? 131029 fol3).getD (A 0)

/-- The part at axis 16382 of `fol3`. -/
def csiFinMk : Noun :=
  (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (C (C (A 1) csiFinBody) (C (A 0) (A 1)))))

/-- The part at axis 4094 of `fol3`. -/
def csiMemMk : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 1) csiMemBunt) (C (C (A 1) csiMemBody) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2239160375956875739957595978166115) (C (C (A 0) (A 1048575)) (A 0))))) (C (A 0) (A 1))))))

/-- The part at axis 1022 of `fol3`. -/
def csiDoneF : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 60))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 121))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 242)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 243)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 1048575)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 248)) (C (A 0) (A 248)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

/-- The part at axis 254 of `fol3`. -/
def csiKidsF : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 524287)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) csiKidsGate) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))

/-- The part at axis 14 of `fol3` (90 cells), kept whole. -/
def csiHitF : Noun := (slot? 14 fol3).getD (A 0)

/-- The part at axis 6 of `fol3`. -/
def csiLevyF : Noun :=
  (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 1 of `fol3`. -/
def csiSkel : Noun :=
  (C (A 6) (C csiLevyF (C csiHitF (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C csiKidsF (C (A 8) (C csiDoneF (C (A 8) (C csiMemMk (C (A 8) (C csiFinMk (C (A 6) (C (C (A 0) (A 14)) (C csiAloneF csiFixF))))))))))))))))

end Parts

/-- **The formula of `+compile-scc-in` is its skeleton**: the kernel's check of the nouns above. -/
theorem fol3_skel : fol3 = csiSkel := by kernel_rfl


/-! ## The gate of the roll of `final` -/

/-- **The gate of the roll of `final`** as a function of the gate `member` (battery `mb`, context `mc`): on the
accumulator `[m c]` and the bell `b`, `(member b %done keep m ~ c)`, then `[+<.r +>.r]`. -/
def finG (mb mc keepN : Noun) (acc b : Noun) : Option Noun :=
  match acc with
  | Noun.cell m c =>
    (nock (C mb (C (C b (C (A 1701736292) (C keepN (C m (C (A 0) c))))) mc)) mb).bind fun r =>
      (slot? 6 r).bind fun x => (slot? 7 r).bind fun y => some (C x y)
  | Noun.atom _ => none

/-- The gate of the roll of `final`, on the core of `final` whose context starts with the gate `member`. -/
theorem finGate_run (fb k ml ca mb mu mc rest x acc : Noun) :
    nock (C csiFinGate (C (C x acc) (C fb (C (C k (C ml ca)) (C (C mb (C mu mc)) rest))))) csiFinGate =
      finG mb mc k acc x := by
  unfold csiFinGate finG
  cases acc with
  | atom n => simp [nock_exec]
  | cell m c =>
    simp [nock_exec]


/-! ## Behind the roll of `final` -/

/-- **Behind the roll of `final`** (Hoon 3649, 3650): `[m c(nary (~(uni by nary.c) m))]`, on the roll's product. -/
def finKG (p : Noun) : Option Noun :=
  match p with
  | Noun.cell m (Noun.cell nary rest) =>
    (nock (C by.uni.battery (C m (C by.battery (C nary layer2)))) by.uni.battery).bind fun u =>
      some (C m (C u rest))
  | _ => none

/-- The formula behind the roll of `final` reads the roll's product and the library only. -/
theorem finK_run (p FC : Noun) (hl : slot? 16777215 FC = some layer2) : nock (C p FC) csiFinKF = finKG p := by
  unfold csiFinKF finKG
  rcases p with n | ⟨m, n | ⟨nary, rest⟩⟩
  · simp [nock_exec]
  · simp [nock_exec, hl, by.arm_at, by_arm, by.uni.arm_at, uni_by_arm]
  · simp [nock_exec, hl, by.arm_at, by_arm, by.uni.arm_at, uni_by_arm]
    generalize nock _ by.uni.battery = o
    cases o <;> rfl


/-- **`ClassLaws.finK` of the pill** (Hoon 3649, 3650): the map goes into `nary.cache`, the map's value at a
common key (`+uni:by`). -/
theorem finKG_law (m : FinMap Bell (Straight TM)) (c : CacheX) : ∃ n' : FinMap Bell (Straight TM),
    (∀ a, Treap.get n' a = (Treap.get m a).or (Treap.get c.nary a)) ∧
    finKG (C (mapN m) (Frame.cacheNoun c)) = some (C (mapN m) (Frame.cacheNoun { c with nary := n' })) := by
  refine ⟨KTr.uniF c.nary m, fun a => ?_, ?_⟩
  · show (m.1 a).orElse (fun _ => c.nary.1 a) = (m.1 a).or (c.nary.1 a)
    cases m.1 a <;> rfl
  · have h := nock_of_minkR (uniByT_l2 rpLib Straight.toNoun c.nary m (KTr.uniF c.nary m) (A 0) [] (fun k => rfl))
    show finKG (C (mapN m) (C (FinMap.toNoun Straight.toNoun c.nary) _)) = _
    have h' : nock (C by.uni.battery (C (mapN m) (C by.battery (C (FinMap.toNoun Straight.toNoun c.nary) layer2))))
        by.uni.battery = some (FinMap.toNoun Straight.toNoun (KTr.uniF c.nary m)) := h
    unfold finKG
    simp only []
    rw [h']
    rfl


/-! ## The body of `final` -/

/-- The bunt of `bell`, which the gate of a roll over bells computes for its sample: on the outer context. -/
def csiBellF : Noun := C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

/-- The context of the gate `member`: `[done kids map-local core]`, `map-local` the bunt of 3477 and `core` the
core of `+compile-scc-in` on its sample. -/
def memCtxN (dn kd F sam outC : Noun) : Noun := C dn (C kd (C (A 0) (C F (C sam outC))))

/-- `~(tap in scc)` in plain Nock. -/
theorem tapIn_nock (sc : FinMap Bell Unit) (ctx : Noun) :
    nock (C in.battery (C (FinMap.setNoun sc) ctx)) by.tap.arm = some (listN ((tapKeys sc).map Bell.toNoun)) := by
  have h := nock_of_minkR (tapInB_l2 rpLib sc ctx (A 0) [])
  rw [listNoun_listN] at h
  exact h

/-- **The body of `final` on its core** (Hoon 3647 to 3653): the roll of the gate over `~(tap in scc)` from the
sample's `[map-local cache]`, then `finKG`.  An equation of `Option Noun`: the gate `member` is any noun. -/
theorem finBody_run {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (sc : FinMap Bell Unit) (fb k ml ca mb mu dn kd F rs : Noun) :
    nock (C fb (C (C k (C ml ca)) (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))
        (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))) csiFinBody =
      (rollB (finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k) (tapKeys sc) (C ml ca)).bind finKG := by
  have htap := tapIn_nock sc layer2
  have hroll := roll_gate_M layer2 csiFinGate bb (C ml ca)
    (C fb (C (C k (C ml ca)) (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))
        (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))))
    (fun x acc => finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k acc x)
    ((tapKeys sc).map Bell.toNoun) (fun x _ acc => finGate_run _ _ _ _ _ _ _ _ _ _)
  have hfold : ((tapKeys sc).map Bell.toNoun).foldlM
      (fun acc x => finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k acc x) (C ml ca) =
      rollB (finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k) (tapKeys sc) (C ml ca) := by
    unfold rollB
    rw [List.foldlM_map]
  rw [hfold] at hroll
  unfold csiBellF at hbb
  simp only [nock_exec] at hbb
  unfold csiFinBody csiFinRoll memCtxN at *
  generalize FinMap.setNoun sc = scN at *
  simp [nock_exec, hl2, roll.arm_at, roll_arm, in.arm_at, in_arm, in.tap.arm_at, htap, hbb, hroll, finK_run]


/-! ## The prefix at a miss: the test of the cache, `kids`, `done` -/

/-- **The test of the cache** (Hoon 3468): `(levy ~(tap in scc) ~(has by nary.cache))`. -/
theorem csiLevy_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (sc : FinMap Bell Unit)
    (nary : FinMap Bell (Straight TM)) (F r1 r2 crest : Noun) :
    nock (C F (C (C (FinMap.setNoun sc) (C r1 (C r2 (C (FinMap.toNoun Straight.toNoun nary) crest)))) outC))
        csiLevyF = some (flag ((tapKeys sc).all fun p => Treap.has nary p)) := by
  have htap := tapIn_nock sc layer2
  have hlevy := nock_of_minkR (levy_l2 rpLib (pn := fun p : Bell => p.toNoun) (p := fun p : Bell => Treap.has nary p)
    (L := tapKeys sc) (xl := listN ((tapKeys sc).map Bell.toNoun)) (bp := by.has.battery) (bs := A 0)
    (bc := C by.battery (C (FinMap.toNoun Straight.toNoun nary) layer2)) (c := layer2)
    (listNoun_listN _ _).symm (fun x _ gul tr => hasByT_l2 rpLib Straight.toNoun nary x gul tr) (A 0) [])
  unfold csiLevyF
  generalize FinMap.setNoun sc = scN at *
  generalize FinMap.toNoun Straight.toNoun nary = naryN at *
  simp [nock_exec, hl2, levy.arm_at, levy_arm, in.arm_at, in_arm, in.tap.arm_at, htap, by.arm_at, by_arm,
    by.has.arm_at, has_arm, hlevy]

/-- The callees of a bell in `calls.long-ska`. -/
noncomputable def callsAt (L : LongB FinMap) (b : Bell) : FinMap Bell Unit :=
  ((Treap.get L.code b).map fun e => e.calls).getD Treap.empty

/-- The intersection of two sets of bells (`+int:in`). -/
noncomputable def csiIntF (a b : FinMap Bell Unit) : FinMap Bell Unit :=
  ⟨fun k => if (a.1 k).isSome && (b.1 k).isSome then some () else none, a.supp, fun k h =>
    a.mem_supp (fun e => h (by simp [e]))⟩

theorem has_csiIntF (a b : FinMap Bell Unit) (k : Bell) :
    Treap.has (csiIntF a b) k = (Treap.has a k && Treap.has b k) := by
  show (if (a.1 k).isSome && (b.1 k).isSome then some () else none).isSome = ((a.1 k).isSome && (b.1 k).isSome)
  cases (a.1 k).isSome && (b.1 k).isSome <;> rfl

/-- **The gate of `kids`** (Hoon 3482, 3483): `(~(put by acc) m (~(int in (~(gut by calls.long-ska) m ~)) scc))`. -/
theorem csiKidsGate_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (L : LongB FinMap)
    (sc : FinMap Bell Unit) (b : Bell) (acc : FinMap Bell (FinMap Bell Unit)) (e ml0 F codeN jetsN rs : Noun) :
    nock (C csiKidsGate (C (C b.toNoun (jugN acc))
        (C ml0 (C F (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN (callsNoun L))) rs)) outC))))) csiKidsGate =
      some (jugN (Treap.put acc b (csiIntF (callsAt L b) sc))) := by
  have e1 : ((Treap.get L.code b).map fun e : VarEntry FinMap => FinMap.setNoun e.calls).getD (A 0) =
      FinMap.setNoun (callsAt L b) := by
    unfold callsAt
    cases Treap.get L.code b with
    | none => exact fs_empty.symm
    | some v => rfl
  have hgut : nock (C by.gut.battery (C (C b.toNoun (A 0)) (C by.battery (C (callsNoun L) layer2)))) by.gut.battery =
      some (FinMap.setNoun (callsAt L b)) :=
    e1 ▸ nock_of_minkR (gutByT_l2 rpLib (fun e : VarEntry FinMap => FinMap.setNoun e.calls) L.code b (A 0) (A 0) [])
  have hint : nock (C in.int.battery (C (FinMap.setNoun sc) (C in.battery (C (FinMap.setNoun (callsAt L b)) layer2))))
      in.int.battery = some (FinMap.setNoun (csiIntF (callsAt L b) sc)) :=
    nock_of_minkR (intInT_l2 rpLib (callsAt L b) sc (csiIntF (callsAt L b) sc) (A 0) [] (has_csiIntF _ _))
  have hput : nock (C by.put.battery (C (C b.toNoun (FinMap.setNoun (csiIntF (callsAt L b) sc)))
      (C by.battery (C (jugN acc) layer2)))) by.put.battery =
      some (jugN (Treap.put acc b (csiIntF (callsAt L b) sc))) :=
    nock_of_minkR (putByT_l2 rpLib (fun s : FinMap Bell Unit => Treap.setNoun s) acc b
      (csiIntF (callsAt L b) sc) (A 0) [])
  unfold csiKidsGate
  generalize jugN (Treap.put acc b (csiIntF (callsAt L b) sc)) = outN at *
  generalize jugN acc = accN at *
  generalize FinMap.setNoun (csiIntF (callsAt L b) sc) = intN at *
  generalize FinMap.setNoun (callsAt L b) = cbN at *
  generalize FinMap.setNoun sc = scN at *
  generalize callsNoun L = callsN at *
  generalize b.toNoun = bN at *
  simp [nock_exec, hl2, in.arm_at, in_arm, by.arm_at, by_arm, by.put.arm_at, put_arm, in.int.arm_at, int_in_arm,
    hint, by.gut.arm_at, gut_arm, hgut, hput]

/-- A fold of steps that all return is the plain fold. -/
theorem foldlM_someD {α σ : Type} (f : σ → α → σ) : ∀ (l : List α) (s : σ),
    l.foldlM (fun s a => some (f s a)) s = some (l.foldl f s)
  | [], _ => rfl
  | a :: l, s => by
    simp only [List.foldlM_cons, List.foldl_cons, Option.bind_some]
    exact foldlM_someD f l _

/-- **`kids` of the class** (Hoon 3480 to 3483): at each member, its callees that are members. -/
noncomputable def kidsJ (L : LongB FinMap) (sc : FinMap Bell Unit) : FinMap Bell (FinMap Bell Unit) :=
  (Treap.rap sc).foldl (fun s p => Treap.put s p.1 (csiIntF (callsAt L p.1) sc)) Treap.empty

theorem foldl_put_get (g : Bell → FinMap Bell Unit) : ∀ (l : List (Bell × Unit))
    (s : FinMap Bell (FinMap Bell Unit)) (b : Bell),
    Treap.get (l.foldl (fun s p => Treap.put s p.1 (g p.1)) s) b =
      if b ∈ l.map Prod.fst then some (g b) else Treap.get s b
  | [], s, b => by simp
  | p :: l, s, b => by
    rw [List.foldl_cons, foldl_put_get g l _ b, Treap.get_put]
    by_cases h1 : b ∈ l.map Prod.fst
    · simp [h1]
    · by_cases h2 : b = p.1
      · subst h2
        simp
      · simp [h1, h2]

theorem kidsJ_get (L : LongB FinMap) (sc : FinMap Bell Unit) (b : Bell) (hb : b ∈ tapKeys sc) :
    Treap.get (kidsJ L sc) b = some (csiIntF (callsAt L b) sc) := by
  unfold kidsJ
  rw [foldl_put_get (fun b => csiIntF (callsAt L b) sc), if_pos]
  exact (mem_rapKeys sc b).mpr ((mem_tapKeys sc b).mp hb)

/-- **`kids`** on the core of `+compile-scc-in` under `map-local`. -/
theorem csiKids_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (L : LongB FinMap)
    (sc : FinMap Bell Unit) (F codeN jetsN rs : Noun) :
    nock (C (A 0) (C F (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN (callsNoun L))) rs)) outC))) csiKidsF =
      some (jugN (kidsJ L sc)) := by
  have hrep := nock_of_minkR (repIn_l2 rpLib (toN := fun s : FinMap Bell (FinMap Bell Unit) => jugN s)
    (gf := fun (p : Bell × Unit) s => some (Treap.put s p.1 (csiIntF (callsAt L p.1) sc))) (I := fun _ => True)
    (m := sc)
    (s := Treap.empty) (r := kidsJ L sc) (mn := FinMap.setNoun sc) (x := A 0) (bp := csiKidsGate)
    (e := C (C (A 1) (A 0)) (C (A 0) (A 0)))
    (bc := C (A 0) (C F (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN (callsNoun L))) rs)) outC)))
    (ctx := layer2)
    (foldlM_someD (fun (s : FinMap Bell (FinMap Bell Unit)) (p : Bell × Unit) =>
      Treap.put s p.1 (csiIntF (callsAt L p.1) sc)) _ _) rfl
    (FinMap.toNoun_empty _).symm trivial (fun _ _ _ _ _ => trivial)
    (fun p _ s s' _ hs gul tr => by
      cases hs
      exact minkR_of_nock rpLib gul tr (csiKidsGate_run hl2 L sc p.1 s (A 0) (A 0) F codeN jetsN rs)) (A 0) [])
  unfold csiKidsF
  generalize jugN (kidsJ L sc) = outN at *
  generalize FinMap.setNoun sc = scN at *
  simp [nock_exec, hl2, in.arm_at, in_arm, in.rep.arm_at, rep_arm, hrep]

/-- The noun of a set of one bell. -/
theorem setNoun_one (sc : FinMap Bell Unit) (b : Bell) (h : tapKeys sc = [b]) :
    FinMap.setNoun sc = C b.toNoun (C (A 0) (A 0)) := by
  symm
  refine fs_eq sc ?_ (fun kn => ?_)
  · show IsMap mugF (toMap _)
    simp only [toMap_node, toMap_atom]
    exact IsMap.node IsMap.nil IsMap.nil (fun _ _ h => absurd h Get_atom) (fun _ _ h => absurd h Get_atom)
  · rw [has_node]
    constructor
    · rintro (rfl | h | h)
      · refine ⟨b, ?_, rfl⟩
        obtain ⟨v, hv⟩ := (mem_tapKeys sc b).mp (by rw [h]; simp)
        show (Treap.get sc b).isSome = true
        rw [hv]
        rfl
      · exact absurd h not_has_atom
      · exact absurd h not_has_atom
    · rintro ⟨k, hk, rfl⟩
      left
      have hk' : k ∈ tapKeys sc := (mem_tapKeys sc k).mpr (Option.isSome_iff_exists.mp hk)
      rw [h] at hk'
      simp at hk'
      rw [hk']
      rfl

/-- A set noun `[n ~ ~]` is the noun of a set of one bell. -/
theorem one_of_setNoun (sc : FinMap Bell Unit) (n : Noun) (h : FinMap.setNoun sc = C n (C (A 0) (A 0))) :
    ∃ b, tapKeys sc = [b] := by
  have e := fs_tapList sc
  have e' : tapList (FinMap.setNoun sc) = ((Treap.tap sc).map Prod.fst).map TKey.enc := e
  rw [h] at e'
  have e2 : (tapKeys sc).length = 1 := by
    have := congrArg List.length e'
    simp [tapList] at this
    unfold tapKeys
    simpa using this.symm
  match hl : tapKeys sc, e2 with
  | [b], _ => exact ⟨b, rfl⟩


/-- `(~(has ju kids) b b)` at a member: the bell calls itself. -/
theorem kidsJ_self (L : LongB FinMap) (sc : FinMap Bell Unit) (b : Bell) (hb : b ∈ tapKeys sc) :
    Treap.has (getJuB (kidsJ L sc) b) b = Treap.has (callsAt L b) b := by
  unfold getJuB
  rw [kidsJ_get L sc b hb, Option.getD_some, has_csiIntF]
  obtain ⟨v, hv⟩ := (mem_tapKeys sc b).mp hb
  have h2 : Treap.has sc b = true := by
    show (Treap.get sc b).isSome = true
    rw [hv]
    rfl
  rw [h2, Bool.and_true]

/-- **`done`** (Hoon 3487) is the model's `Drv.alone`, on a table whose `calls` is `calls.long-ska`. -/
theorem csiDone_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (L : LongB FinMap) (T : Drv.Tab)
    (hT : ∀ b, T.calls b = tapKeys (callsAt L b)) (sc : FinMap Bell Unit) (ml0 F rs : Noun) :
    nock (C (jugN (kidsJ L sc)) (C ml0 (C F (C (C (FinMap.setNoun sc) rs) outC)))) csiDoneF =
      some (flag (Drv.alone T (tapKeys sc))) := by
  by_cases h1 : ∃ b, tapKeys sc = [b]
  · obtain ⟨b, hb⟩ := h1
    have hju := nock_of_minkR (hasJuT_l2 rpLib (kidsJ L sc) b b (A 0) [])
    rw [kidsJ_self L sc b (by rw [hb]; simp)] at hju
    have hal : Drv.alone T (tapKeys sc) = !(Treap.has (callsAt L b) b) := by
      rw [hb]
      show (!((T.calls b).filter fun k => decide (k ∈ [b])).contains b) = _
      congr 1
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, hT, mem_tapKeys]
      simp [Treap.has, Option.isSome_iff_exists]
    rw [hal, setNoun_one sc b hb]
    unfold csiDoneF
    generalize jugN (kidsJ L sc) = kdN at *
    have hju' : nock (C ju.has.battery (C (C b.toNoun b.toNoun) (C ju.battery (C kdN layer2)))) ju.has.battery =
        some (flag (Treap.has (callsAt L b) b)) := hju
    generalize b.toNoun = bN at *
    cases hh : Treap.has (callsAt L b) b <;> rw [hh] at hju' <;>
      simp [nock_exec, hl2, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hju', flag, eqCode]
  · have hal : Drv.alone T (tapKeys sc) = false := by
      unfold Drv.alone
      split
      · rename_i b hb
        exact absurd ⟨b, hb⟩ h1
      · rfl
    have hne : ∀ n, FinMap.setNoun sc ≠ C n (C (A 0) (A 0)) := fun n e => h1 (one_of_setNoun sc n e)
    rw [hal]
    unfold csiDoneF
    generalize FinMap.setNoun sc = SCC at hne ⊢
    match SCC, hne with
    | Noun.atom m, _ => simp [nock_exec, flag]
    | Noun.cell n (Noun.atom m), _ => simp [nock_exec, flag]
    | Noun.cell n (Noun.cell l r), hne =>
      by_cases hl : l = A 0
      · subst hl
        have hr : r ≠ A 0 := fun hr => hne n (by rw [hr])
        simp [nock_exec, eqCode, Ne.symm hr, flag]
      · simp [nock_exec, eqCode, Ne.symm hl, flag]


/-! ## The whole at a miss -/

/-- The sample of `+compile-scc-in`: `[scc long-ska jets-hot cache]`, `long-ska` the triple `[code jets calls]`. -/
noncomputable def csiSamN (L : LongB FinMap) (sc : FinMap Bell Unit) (codeN jetsN jhN : Noun) (c : CacheX) : Noun :=
  C (FinMap.setNoun sc) (C (C codeN (C jetsN (callsNoun L))) (C jhN (Frame.cacheNoun c)))

/-- The context of the gate `member` in the compile of the class `sc` from the cache `c`. -/
noncomputable def memCtxP (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (F codeN jetsN jhN outC : Noun)
    (c : CacheX) : Noun :=
  memCtxN (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) F (csiSamN L sc codeN jetsN jhN c) outC

/-- **`+compile-scc-in` at a miss** (Hoon 3468 to 3655), up to the branch on `done`: a class alone is the body of
`final` on `[| ~ cache]`; any other class is the fixed point `csiFixF` on the subject with the two gates. -/
theorem csi_miss_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (L : LongB FinMap) (T : Drv.Tab)
    (hT : ∀ b, T.calls b = tapKeys (callsAt L b)) (sc : FinMap Bell Unit) (F codeN jetsN jhN : Noun) (c : CacheX)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) :
    nock (C F (C (csiSamN L sc codeN jetsN jhN c) outC)) csiSkel =
      if Drv.alone T (tapKeys sc) = true then
        nock (C csiFinBody (C (C (A 1) (C (A 0) (Frame.cacheNoun c)))
          (C (C csiMemBody (C csiMemBunt (memCtxP L T sc F codeN jetsN jhN outC c)))
            (memCtxP L T sc F codeN jetsN jhN outC c)))) csiFinBody
      else
        nock (C (C csiFinBody (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))
            (C (C csiMemBody (C csiMemBunt (memCtxP L T sc F codeN jetsN jhN outC c)))
              (memCtxP L T sc F codeN jetsN jhN outC c))))
          (C (C csiMemBody (C csiMemBunt (memCtxP L T sc F codeN jetsN jhN outC c)))
            (memCtxP L T sc F codeN jetsN jhN outC c))) csiFixF := by
  have hlevy := csiLevy_run hl2 sc c.nary F (C codeN (C jetsN (callsNoun L))) jhN
    (C (FinMap.toNoun Straight.toNoun c.mono) (C (FinMap.toNoun FinMap.setNoun c.sccs)
      (C (FinMap.toNoun Nomm.toNoun c.rest.inl) (FinMap.toNoun NeedOrd.toNoun c.rest.sure))))
  rw [hmiss] at hlevy
  have hlevy' : nock (C F (C (csiSamN L sc codeN jetsN jhN c) outC)) csiLevyF = some (A 1) := hlevy
  have hkids := csiKids_run hl2 L sc F codeN jetsN (C jhN (Frame.cacheNoun c))
  have hdone := csiDone_run hl2 L T hT sc (A 0) F (C (C codeN (C jetsN (callsNoun L))) (C jhN (Frame.cacheNoun c)))
  unfold memCtxP memCtxN
  unfold csiSamN at *
  unfold csiSkel csiMemMk csiFinMk csiAloneF
  generalize jugN (kidsJ L sc) = kdN at *
  generalize FinMap.setNoun sc = scN at *
  generalize Frame.cacheNoun c = cN at *
  generalize callsNoun L = callsN at *
  generalize csiMemBody = MB
  generalize csiMemBunt = MU
  generalize csiFinBody = FB
  generalize csiFixF = FX
  generalize csiHitF = HT
  cases hal : Drv.alone T (tapKeys sc) <;> rw [hal] at hdone <;>
    simp [nock_exec, hlevy', hkids, hdone, flag]


/-! ## The instance -/

/-- **The functions of the final pass on the pill**: the gate of its roll from the gate `member` (the battery
`csiMemBody` on the context `mc`) and what stands behind the roll.  The four functions of the fixed point are
parameters here (their formulas are in `csiFixF`, not opened yet). -/
noncomputable def classNP (mc : Noun) (mayG : Noun → Noun → Option Noun) (topG : Noun → Option Noun)
    (swG : Noun → Noun → Noun → Noun → Option Noun)
    (loopG : Noun → Noun → Noun → Noun → Noun → Nat → Option Noun) : ClassN where
  fin := fun keep => finG csiMemBody mc (flag keep)
  finK := finKG
  may := mayG
  top := topG
  sw := swG
  loop := loopG


/-- **The six functions at the compile of the class `sc` from the cache `c`**: the gate `member` on its context
there.  (The four functions of the fixed point are not opened yet: they return nowhere.) -/
noncomputable def classNX (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (codeN jetsN jhN outC : Noun)
    (c : CacheX) : ClassN :=
  classNP (memCtxP L T sc fol3 codeN jetsN jhN outC c) (fun _ _ => none) (fun _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ _ _ => none)

/-- **`ClassLaws.alone` of the pill** (Hoon 3655): at a miss, the Nock of `+compile-scc-in` on a class alone is
`finK` of the roll of the gate of `final` at `keep` `|` over the class, from `[~ cache]`. -/
theorem csi_alone {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b)) (sc : FinMap Bell Unit)
    (codeN jetsN jhN : Noun) (c : CacheX)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) (hal : Drv.alone T (tapKeys sc) = true) :
    nock (C fol3 (C (csiSamN L sc codeN jetsN jhN c) outC)) fol3 =
      (rollB ((classNX L T sc codeN jetsN jhN outC c).fin false) (tapKeys sc) (C (A 0) (Frame.cacheNoun c))).bind
        (classNX L T sc codeN jetsN jhN outC c).finK := by
  conv => lhs; arg 2; rw [fol3_skel]
  rw [csi_miss_run hl2 L T hT sc fol3 codeN jetsN jhN c hmiss, if_pos hal]
  exact finBody_run hl2 hbb sc csiFinBody (A 1) (A 0) (Frame.cacheNoun c) csiMemBody csiMemBunt
    (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) fol3 (C (C codeN (C jetsN (callsNoun L)))
      (C jhN (Frame.cacheNoun c)))

/-! ## At the pill's core -/

/-- The value of the bunt of `bell` on the core of the driver's arms. -/
noncomputable def csiBellV : Noun := (evalFuel 3000 drvK csiBellF).getD (A 0)

theorem csiBell_drvK : nock drvK csiBellF = some csiBellV := nock_of_evalFuel (fuel := 3000) (by kernel_rfl)


/-! ## `BodyOne` at a class alone, on the pill's formula -/

section AlonePill

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : FinMap Bell (FinMap Bell Unit)}
  {c0 U : Drv.Cache} {x : Bell}

/-- **`BodyOne` at a class alone, with the equations of the passes paid on the pill's formula**: what is left is
the member step of the final pass (`hF`: the Nock of `member` at `%done`).  The ties to the state: `long-ska` of
the sample is `[code jets calls]` with `calls` the noun of the state's (`callsNoun L`), and the table's `calls`
is the state's (`hT`).  Of the outer context: the library (`hl2`) and the bunt of `bell` (`hbb`). -/
theorem bodyOne_alone_pill {lib : Lib} {outC bb jhN fcc codeN jetsN : Noun} {D : Noun → Prop}
    {sc : FinMap Bell Unit} {L : LongB FinMap} {J : KX sccs0 → Prop}
    (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (hsc : Treap.get sccs0 x = some sc) (hmem : x ∈ tapKeys sc) (hS1 : (S x).1 = tapKeys sc)
    (hal : Drv.alone T (S x).1 = true)
    (hF : ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
      (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
      ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
        J c1 → needN V k = some nd →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeafX (StepQ T S n) lib fcc D (callsNoun L) outC (C codeN (C jetsN (callsNoun L))) jhN sccs0
              c1 k nd c' ∧
            ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
      ∀ p b q, (S x).1 = p ++ b :: q → ∀ y y' c1, finalOneE T (S x).1 false V y b = some y' →
        PX (coX sccs0) T S c0 U x c1 →
        IFX T S n sccs0 (classNX L T sc codeN jetsN jhN outC c.1)
          (nock (C fol3 (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN (callsNoun L)))
            (C jhN (Frame.cacheNoun c.1)))) outC)) fol3) x c false p y c1 →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C y => finalOneE T (S x).1 false C y b) y c1 y'
          (IFX T S n sccs0 (classNX L T sc codeN jetsN jhN outC c.1)
            (nock (C fol3 (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN (callsNoun L)))
              (C jhN (Frame.cacheNoun c.1)))) outC)) fol3) x c false (p ++ [b]) y')) :
    BodyOne (coX sccs0) T S c0 U x J
      (NSccX (StepQ T S n) lib fol3 (C codeN (C jetsN (callsNoun L))) jhN outC sccs0)
      (NLeafX (StepQ T S n) lib fcc D (callsNoun L) outC (C codeN (C jetsN (callsNoun L))) jhN sccs0) :=
  bodyOne_alone hsc hmem hS1 hal (fun c => classNX L T sc codeN jetsN jhN outC c.1)
    (fun c hPc => by
      have hx : Treap.get c.1.nary x = none := (get_tap c.1.nary x).symm.trans (hPc.2 x (hS1 ▸ hmem))
      have hmiss : ((tapKeys sc).all fun p => Treap.has c.1.nary p) = false :=
        List.all_eq_false.mpr ⟨x, hmem, by simp [Treap.has, hx]⟩
      rw [hS1]
      exact csi_alone hl2 hbb L T hT sc codeN jetsN jhN c.1 hmiss (hS1 ▸ hal))
    (fun c m c' => finKG_law m c') hF

end AlonePill


/-! ## The payers of the two ties -/

/-- **The state bridge writes `calls.long-ska` as `callsNoun L`** (`Frame.longNoun`, the fourth part of
`long-ska`): the payer of the tie of the sample's `long-ska` to the state. -/
theorem longNoun_calls (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 30 (Frame.longNoun L j pend) = some (callsNoun L) := by
  simp [Frame.longNoun, callsNoun, nock_exec]

theorem tap_emptyB : Treap.tap (Treap.empty : FinMap Bell Unit) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨k, v⟩ h
  have h' := (Treap.mem_tap _ k v).mp h
  rw [Treap.get_empty] at h'
  cases h'

/-- **The driver's table reads `calls.long-ska` of the state**: the payer of `hT`. -/
theorem tabX_calls {R : Type} (fS : SccFuel FinMap) (L : LongB FinMap) (j : JX FinMap R)
    (sccs : FinMap Bell (FinMap Bell Unit)) (scc : FinMap Bell Unit) (inl : FinMap Bell Nomm) (b : Bell) :
    (tabX fS L j sccs scc inl).calls b = tapKeys (callsAt L b) := by
  show ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD [] = _
  unfold callsAt tapKeys
  cases Treap.get L.code b with
  | some e => rfl
  | none =>
    show [] = (Treap.tap (Treap.empty : FinMap Bell Unit)).map Prod.fst
    rw [tap_emptyB]
    rfl

end Formalization.Link

#print axioms Formalization.Link.fol3_skel
#print axioms Formalization.Link.finGate_run
#print axioms Formalization.Link.finK_run
#print axioms Formalization.Link.finKG_law
#print axioms Formalization.Link.finBody_run
#print axioms Formalization.Link.csiLevy_run
#print axioms Formalization.Link.csiKids_run
#print axioms Formalization.Link.csiDone_run
#print axioms Formalization.Link.csi_miss_run
#print axioms Formalization.Link.csi_alone
#print axioms Formalization.Link.csiBell_drvK
#print axioms Formalization.Link.bodyOne_alone_pill
#print axioms Formalization.Link.longNoun_calls
#print axioms Formalization.Link.tabX_calls
