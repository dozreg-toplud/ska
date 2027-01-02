import proofs.generated.Link.Ev.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/ev/last/$ s15/xeb/$ s8/ev/bat/$ s8/ev/built/$/^0/$+ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$+ s8/ev/has/$ s8/ev/slot/$/^0/$+ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$+ s8/ev/wide/$ s8/ev/edit/$/^0/$+ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$+ s8/chain-cape/$/^0/$+ s8/chain-cape/$+ s8/ev/code/$/^0/$+ s8/ev/code/$+ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$+ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$+ s8/ev/jet/$/^1/$+ s8/ev/jet/$+ s8/ev/peak/$ s8/ev/sock-of/$+ s8/ev/spring-of/$+ s8/ev-bat/$ s8/ev/go/$+ s8/ev/eval/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Ev

open Nock

open SkaModel

/-- The row of `s8/ev/last/$`. -/
noncomputable abbrev «s8/ev/last/$».row : Row := row0

theorem «s8/ev/last/$».row_at : table.get 0 = some «s8/ev/last/$».row := by kernel_rfl

/-- The nomm of `s8/ev/last/$`, as the dump has it. -/
noncomputable def «s8/ev/last/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n3)

theorem «s8/ev/last/$».nomm_eq : nommOf store table «s8/ev/last/$».row.c = «s8/ev/last/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/last/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/last/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/last/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/last/$».row.f) = nommG lib gul t x «s8/ev/last/$».nomm :=
  «s8/ev/last/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/last/$».row_at row0_checked gul t hx

/-- the formula of row 0: s8/ev/last/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh2ccd3337bdf2 x396)))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 51: s16/peg/$ -/
noncomputable def formula51 : Noun := Pill.peg.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s15/xeb/$`. -/
noncomputable abbrev «s15/xeb/$».row : Row := row1

theorem «s15/xeb/$».row_at : table.get 1 = some «s15/xeb/$».row := by kernel_rfl

/-- The nomm of `s15/xeb/$`, as the dump has it. -/
noncomputable def «s15/xeb/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.met.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628141) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno))))))

theorem «s15/xeb/$».nomm_eq : nommOf store table «s15/xeb/$».row.c = «s15/xeb/$».nomm := by kernel_rfl

/-- **The first fact of `s15/xeb/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/xeb/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/xeb/$».row.k x) :
    minkR lib gul t x (store.env «s15/xeb/$».row.f) = nommG lib gul t x «s15/xeb/$».nomm :=
  «s15/xeb/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/xeb/$».row_at row1_checked gul t hx

/-- the formula of row 1: s15/xeb/$ -/
noncomputable def formula1 : Noun := Pill.nhe5a2e8970e93

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 52: s15/met/$ -/
noncomputable def formula52 : Noun := Pill.met.battery

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s8/ev/bat/$`. -/
noncomputable abbrev «s8/ev/bat/$».row : Row := row2

theorem «s8/ev/bat/$».row_at : table.get 2 = some «s8/ev/bat/$».row := by kernel_rfl

/-- The nomm of `s8/ev/bat/$`, as the dump has it. -/
noncomputable def «s8/ev/bat/$».nomm : Nomm := (Nomm.n7 n6 n11)

theorem «s8/ev/bat/$».nomm_eq : nommOf store table «s8/ev/bat/$».row.c = «s8/ev/bat/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/bat/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/bat/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/bat/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/bat/$».row.f) = nommG lib gul t x «s8/ev/bat/$».nomm :=
  «s8/ev/bat/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/bat/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/ev/bat/$ -/
noncomputable def formula2 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 262143)))) Pill.nhe182adb2ae09)) (C (A 8) x398)))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 50: s16/sub/$ -/
noncomputable def formula50 : Noun := Pill.sub.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- the formula of row 53: s16/lth/$ -/
noncomputable def formula53 : Noun := Pill.lth.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- the formula of row 54: s15/rsh/$ -/
noncomputable def formula54 : Noun := Pill.rsh.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s8/ev/built/$/^0/$`. -/
noncomputable abbrev «s8/ev/built/$/^0/$».row : Row := row3

theorem «s8/ev/built/$/^0/$».row_at : table.get 3 = some «s8/ev/built/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/built/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/built/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 14)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) x399)) (some (Prod.mk (bellAt store table 47) (Prod.mk (some (A 0)) Sock.dunno)))))))

theorem «s8/ev/built/$/^0/$».nomm_eq : nommOf store table «s8/ev/built/$/^0/$».row.c = «s8/ev/built/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/built/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/built/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/built/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/built/$/^0/$».row.f) = nommG lib gul t x «s8/ev/built/$/^0/$».nomm :=
  «s8/ev/built/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/built/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/ev/built/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) x399))))))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 47: None -/
noncomputable def formula47 : Noun := (C (A 6) x399)

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- The row of `s8/ev/built/$`. -/
noncomputable abbrev «s8/ev/built/$».row : Row := row4

theorem «s8/ev/built/$».row_at : table.get 4 = some «s8/ev/built/$».row := by kernel_rfl

/-- The nomm of `s8/ev/built/$`, as the dump has it. -/
noncomputable def «s8/ev/built/$».nomm : Nomm := (Nomm.n7 n15 n16)

theorem «s8/ev/built/$».nomm_eq : nommOf store table «s8/ev/built/$».row.c = «s8/ev/built/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/built/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/built/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/built/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/built/$».row.f) = nommG lib gul t x «s8/ev/built/$».nomm :=
  «s8/ev/built/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/built/$».row_at row4_checked gul t hx

/-- the formula of row 4: s8/ev/built/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh12cf0bcc04d4 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2014)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) x401))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 55: s10/pi/slot/$ -/
noncomputable def formula55 : Noun := Pill.pi.slot.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- the formula of row 56: s10/so/pull/$ -/
noncomputable def formula56 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s8/ev/get/$`. -/
noncomputable abbrev «s8/ev/get/$».row : Row := row5

theorem «s8/ev/get/$».row_at : table.get 5 = some «s8/ev/get/$».row := by kernel_rfl

/-- The nomm of `s8/ev/get/$`, as the dump has it. -/
noncomputable def «s8/ev/get/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 12)) n22)

theorem «s8/ev/get/$».nomm_eq : nommOf store table «s8/ev/get/$».row.c = «s8/ev/get/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/get/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/get/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/get/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/get/$».row.f) = nommG lib gul t x «s8/ev/get/$».nomm :=
  «s8/ev/get/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/get/$».row_at row5_checked gul t hx

/-- the formula of row 5: s8/ev/get/$ -/
noncomputable def formula5 : Noun := (C (A 6) x403)

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 57: s16/cap/$ -/
noncomputable def formula57 : Noun := Pill.cap.battery

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- the formula of row 58: s16/mas/$ -/
noncomputable def formula58 : Noun := Pill.mas.battery

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- The row of `s8/ev/has/$/^0/$`. -/
noncomputable abbrev «s8/ev/has/$/^0/$».row : Row := row6

theorem «s8/ev/has/$/^0/$».row_at : table.get 6 = some «s8/ev/has/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/has/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/has/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 30)) (Nomm.n1 (A 0)) n31)

theorem «s8/ev/has/$/^0/$».nomm_eq : nommOf store table «s8/ev/has/$/^0/$».row.c = «s8/ev/has/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/has/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/has/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/has/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/has/$/^0/$».row.f) = nommG lib gul t x «s8/ev/has/$/^0/$».nomm :=
  «s8/ev/has/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/has/$/^0/$».row_at row6_checked gul t hx

/-- the formula of row 6: s8/ev/has/$/^0/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhc636118663aa x405))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s8/ev/has/$`. -/
noncomputable abbrev «s8/ev/has/$».row : Row := row7

theorem «s8/ev/has/$».row_at : table.get 7 = some «s8/ev/has/$».row := by kernel_rfl

/-- The nomm of `s8/ev/has/$`, as the dump has it. -/
noncomputable def «s8/ev/has/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 60) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhc636118663aa x405))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))

theorem «s8/ev/has/$».nomm_eq : nommOf store table «s8/ev/has/$».row.c = «s8/ev/has/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/has/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/has/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/has/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/has/$».row.f) = nommG lib gul t x «s8/ev/has/$».nomm :=
  «s8/ev/has/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/has/$».row_at row7_checked gul t hx

/-- the formula of row 7: s8/ev/has/$ -/
noncomputable def formula7 : Noun := (C (A 8) (C (C (A 0) (A 60)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhc636118663aa x405))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

end Gen.Ev
end Link
end Formalization
