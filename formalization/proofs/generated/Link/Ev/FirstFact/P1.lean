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

/-- The row of `s8/ev/slot/$/^0/$`. -/
noncomputable abbrev «s8/ev/slot/$/^0/$».row : Row := row8

theorem «s8/ev/slot/$/^0/$».row_at : table.get 8 = some «s8/ev/slot/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/slot/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/slot/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 58)) (Nomm.cons (Nomm.n0 28) (Nomm.n0 59)) n44)

theorem «s8/ev/slot/$/^0/$».nomm_eq : nommOf store table «s8/ev/slot/$/^0/$».row.c = «s8/ev/slot/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/slot/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/slot/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/slot/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/slot/$/^0/$».row.f) = nommG lib gul t x «s8/ev/slot/$/^0/$».nomm :=
  «s8/ev/slot/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/slot/$/^0/$».row_at row8_checked gul t hx

/-- the formula of row 8: s8/ev/slot/$/^0/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) (C (C (C (A 0) (A 28)) (C (A 0) (A 59))) x410)))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 38: None -/
noncomputable def formula38 : Noun := Pill.in.put.battery

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- The row of `s8/ev/slot/$`. -/
noncomputable abbrev «s8/ev/slot/$».row : Row := row9

theorem «s8/ev/slot/$».row_at : table.get 9 = some «s8/ev/slot/$».row := by kernel_rfl

/-- The nomm of `s8/ev/slot/$`, as the dump has it. -/
noncomputable def «s8/ev/slot/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) (C (C (C (A 0) (A 28)) (C (A 0) (A 59))) x410)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))

theorem «s8/ev/slot/$».nomm_eq : nommOf store table «s8/ev/slot/$».row.c = «s8/ev/slot/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/slot/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/slot/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/slot/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/slot/$».row.f) = nommG lib gul t x «s8/ev/slot/$».nomm :=
  «s8/ev/slot/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/slot/$».row_at row9_checked gul t hx

/-- the formula of row 9: s8/ev/slot/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) (C (C (C (A 0) (A 28)) (C (A 0) (A 59))) x410)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s8/ev/shape/$`. -/
noncomputable abbrev «s8/ev/shape/$».row : Row := row10

theorem «s8/ev/shape/$».row_at : table.get 10 = some «s8/ev/shape/$».row := by kernel_rfl

/-- The nomm of `s8/ev/shape/$`, as the dump has it. -/
noncomputable def «s8/ev/shape/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n3 (Nomm.n0 13))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.n1 (C (A 0) (A 0))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 114)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh12cf0bcc04d4 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2014)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) x401))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (C (A 0) (A 0))) (Nomm.n1 (A 0))) (store.env 3683))))

theorem «s8/ev/shape/$».nomm_eq : nommOf store table «s8/ev/shape/$».row.c = «s8/ev/shape/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/shape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/shape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/shape/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/shape/$».row.f) = nommG lib gul t x «s8/ev/shape/$».nomm :=
  «s8/ev/shape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/shape/$».row_at row10_checked gul t hx

/-- the formula of row 10: s8/ev/shape/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 3) (C (A 0) (A 13)))) x411)))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- The row of `s8/ev/wide/$/^0/$`. -/
noncomputable abbrev «s8/ev/wide/$/^0/$».row : Row := row11

theorem «s8/ev/wide/$/^0/$».row_at : table.get 11 = some «s8/ev/wide/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/wide/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/wide/$/^0/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 60)))) (C (C (A 8) (C Pill.nhf601f42978e0 (C (A 6) x412))) (C (A 1) (A 0)))))) (some (Prod.mk (bellAt store table 46) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/ev/wide/$/^0/$».nomm_eq : nommOf store table «s8/ev/wide/$/^0/$».row.c = «s8/ev/wide/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/wide/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/wide/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/wide/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/wide/$/^0/$».row.f) = nommG lib gul t x «s8/ev/wide/$/^0/$».nomm :=
  «s8/ev/wide/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/wide/$/^0/$».row_at row11_checked gul t hx

/-- the formula of row 11: s8/ev/wide/$/^0/$ -/
noncomputable def formula11 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 60)))) (C (C (A 8) (C Pill.nhf601f42978e0 (C (A 6) x412))) (C (A 1) (A 0)))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 46: None -/
noncomputable def formula46 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 60)))) (C (C (A 8) (C Pill.nhf601f42978e0 (C (A 6) x412))) (C (A 1) (A 0)))))

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- The row of `s8/ev/wide/$`. -/
noncomputable abbrev «s8/ev/wide/$».row : Row := row12

theorem «s8/ev/wide/$».row_at : table.get 12 = some «s8/ev/wide/$».row := by kernel_rfl

/-- The nomm of `s8/ev/wide/$`, as the dump has it. -/
noncomputable def «s8/ev/wide/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 16777216)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 60)))) (C (C (A 8) (C Pill.nhf601f42978e0 (C (A 6) x412))) (C (A 1) (A 0)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648940) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 16777216))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 59).fol) (some (Prod.mk (bellAt store table 59) (Prod.mk none Sock.dunno))))))))

theorem «s8/ev/wide/$».nomm_eq : nommOf store table «s8/ev/wide/$».row.c = «s8/ev/wide/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/wide/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/wide/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/wide/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/wide/$».row.f) = nommG lib gul t x «s8/ev/wide/$».nomm :=
  «s8/ev/wide/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/wide/$».row_at row12_checked gul t hx

/-- the formula of row 12: s8/ev/wide/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 9) (C (A 87550) (C (A 0) (A 31)))) (C (A 8) x413)))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 59: s16/lte/$ -/
noncomputable def formula59 : Noun := Pill.lte.battery

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s8/ev/edit/$/^0/$`. -/
noncomputable abbrev «s8/ev/edit/$/^0/$».row : Row := row13

theorem «s8/ev/edit/$/^0/$».row_at : table.get 13 = some «s8/ev/edit/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/edit/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/edit/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 58)) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)) n64)

theorem «s8/ev/edit/$/^0/$».nomm_eq : nommOf store table «s8/ev/edit/$/^0/$».row.c = «s8/ev/edit/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/edit/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/edit/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/edit/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/edit/$/^0/$».row.f) = nommG lib gul t x «s8/ev/edit/$/^0/$».nomm :=
  «s8/ev/edit/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/edit/$/^0/$».row_at row13_checked gul t hx

/-- the formula of row 13: s8/ev/edit/$/^0/$ -/
noncomputable def formula13 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) x419))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s8/ev/edit/$`. -/
noncomputable abbrev «s8/ev/edit/$».row : Row := row14

theorem «s8/ev/edit/$».row_at : table.get 14 = some «s8/ev/edit/$».row := by kernel_rfl

/-- The nomm of `s8/ev/edit/$`, as the dump has it. -/
noncomputable def «s8/ev/edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n0 110) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) x419))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))))

theorem «s8/ev/edit/$».nomm_eq : nommOf store table «s8/ev/edit/$».row.c = «s8/ev/edit/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/edit/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/edit/$».row.f) = nommG lib gul t x «s8/ev/edit/$».nomm :=
  «s8/ev/edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/edit/$».row_at row14_checked gul t hx

/-- the formula of row 14: s8/ev/edit/$ -/
noncomputable def formula14 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 110)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 58)))) x419))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s8/chain-cape/$/^0/$/^0/$`. -/
noncomputable abbrev «s8/chain-cape/$/^0/$/^0/$».row : Row := row15

theorem «s8/chain-cape/$/^0/$/^0/$».row_at : table.get 15 = some «s8/chain-cape/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/chain-cape/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s8/chain-cape/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.huge.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701279080) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 4092)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 60).fol) (some (Prod.mk (bellAt store table 60) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))))))

theorem «s8/chain-cape/$/^0/$/^0/$».nomm_eq : nommOf store table «s8/chain-cape/$/^0/$/^0/$».row.c = «s8/chain-cape/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/chain-cape/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/chain-cape/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/chain-cape/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/chain-cape/$/^0/$/^0/$».row.f) = nommG lib gul t x «s8/chain-cape/$/^0/$/^0/$».nomm :=
  «s8/chain-cape/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/chain-cape/$/^0/$/^0/$».row_at row15_checked gul t hx

/-- the formula of row 15: s8/chain-cape/$/^0/$/^0/$ -/
noncomputable def formula15 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C Pill.nh16c56f0f7d9a (C (A 8) (C (C (A 0) (A 12)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x420)))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 16: s8/chain-cape/$/^0/$ -/
noncomputable def formula16 : Noun := (C (A 6) x422)

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 60: s10/so/huge/$ -/
noncomputable def formula60 : Noun := Pill.so.huge.battery

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

end Gen.Ev
end Link
end Formalization
