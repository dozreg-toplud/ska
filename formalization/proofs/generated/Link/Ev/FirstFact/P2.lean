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

/-- The row of `s8/chain-cape/$/^0/$`. -/
noncomputable abbrev «s8/chain-cape/$/^0/$».row : Row := row16

theorem «s8/chain-cape/$/^0/$».row_at : table.get 16 = some «s8/chain-cape/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/chain-cape/$/^0/$`, as the dump has it. -/
noncomputable def «s8/chain-cape/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2038) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 61).fol) (some (Prod.mk (bellAt store table 61) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C Pill.nh16c56f0f7d9a (C (A 8) (C (C (A 0) (A 12)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x420)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))))

theorem «s8/chain-cape/$/^0/$».nomm_eq : nommOf store table «s8/chain-cape/$/^0/$».row.c = «s8/chain-cape/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/chain-cape/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/chain-cape/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/chain-cape/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/chain-cape/$/^0/$».row.f) = nommG lib gul t x «s8/chain-cape/$/^0/$».nomm :=
  «s8/chain-cape/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/chain-cape/$/^0/$».row_at row16_checked gul t hx

/-- the formula of row 42: None -/
noncomputable def formula42 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 61: s15/by/tap -/
noncomputable def formula61 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- The row of `s8/chain-cape/$`. -/
noncomputable abbrev «s8/chain-cape/$».row : Row := row17

theorem «s8/chain-cape/$».row_at : table.get 17 = some «s8/chain-cape/$».row := by kernel_rfl

/-- The nomm of `s8/chain-cape/$`, as the dump has it. -/
noncomputable def «s8/chain-cape/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh5bf887817362 (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh4b89679e75e4 (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 1) (A 0)) x425)))))))))))) (some (Prod.mk (bellAt store table 44) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/chain-cape/$».nomm_eq : nommOf store table «s8/chain-cape/$».row.c = «s8/chain-cape/$».nomm := by kernel_rfl

/-- **The first fact of `s8/chain-cape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/chain-cape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/chain-cape/$».row.k x) :
    minkR lib gul t x (store.env «s8/chain-cape/$».row.f) = nommG lib gul t x «s8/chain-cape/$».nomm :=
  «s8/chain-cape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/chain-cape/$».row_at row17_checked gul t hx

/-- the formula of row 17: s8/chain-cape/$ -/
noncomputable def formula17 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh5bf887817362 (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh4b89679e75e4 (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 1) (A 0)) x425)))))))))))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh5bf887817362 (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh4b89679e75e4 (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 1) (A 0)) x425)))))))))))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s8/ev/code/$/^0/$`. -/
noncomputable abbrev «s8/ev/code/$/^0/$».row : Row := row18

theorem «s8/ev/code/$/^0/$».row_at : table.get 18 = some «s8/ev/code/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/code/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/code/$/^0/$».nomm : Nomm := (Nomm.n7 n76 n84)

theorem «s8/ev/code/$/^0/$».nomm_eq : nommOf store table «s8/ev/code/$/^0/$».row.c = «s8/ev/code/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/code/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/code/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/code/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/code/$/^0/$».row.f) = nommG lib gul t x «s8/ev/code/$/^0/$».nomm :=
  «s8/ev/code/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/code/$/^0/$».row_at row18_checked gul t hx

/-- the formula of row 18: s8/ev/code/$/^0/$ -/
noncomputable def formula18 : Noun := (C (A 8) (C x426 (C (A 6) x430)))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 19: s8/ev/code/$ -/
noncomputable def formula19 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 1) (C (A 8) (C x426 (C (A 6) x430)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 36: None -/
noncomputable def formula36 : Noun := Pill.in.has.battery

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 62: s10/ca/lot/$ -/
noncomputable def formula62 : Noun := Pill.ca.lot.battery

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- the formula of row 63: s10/ca/all/$ -/
noncomputable def formula63 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- The row of `s8/ev/code/$`. -/
noncomputable abbrev «s8/ev/code/$».row : Row := row19

theorem «s8/ev/code/$».row_at : table.get 19 = some «s8/ev/code/$».row := by kernel_rfl

/-- The nomm of `s8/ev/code/$`, as the dump has it. -/
noncomputable def «s8/ev/code/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 1) (C (A 8) (C x426 (C (A 6) x430)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) (some (Prod.mk (bellAt store table 43) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/ev/code/$».nomm_eq : nommOf store table «s8/ev/code/$».row.c = «s8/ev/code/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/code/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/code/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/code/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/code/$».row.f) = nommG lib gul t x «s8/ev/code/$».nomm :=
  «s8/ev/code/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/code/$».row_at row19_checked gul t hx

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 1) (C (A 8) (C x426 (C (A 6) x430)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s8/ev/real/$`. -/
noncomputable abbrev «s8/ev/real/$».row : Row := row20

theorem «s8/ev/real/$».row_at : table.get 20 = some «s8/ev/real/$».row := by kernel_rfl

/-- The nomm of `s8/ev/real/$`, as the dump has it. -/
noncomputable def «s8/ev/real/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 24)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 26)) n100)

theorem «s8/ev/real/$».nomm_eq : nommOf store table «s8/ev/real/$».row.c = «s8/ev/real/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/real/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/real/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/real/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/real/$».row.f) = nommG lib gul t x «s8/ev/real/$».nomm :=
  «s8/ev/real/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/real/$».row_at row20_checked gul t hx

/-- the formula of row 20: s8/ev/real/$ -/
noncomputable def formula20 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 24)))) (C (C (C (A 0) (A 25)) (C (A 0) (A 26))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 24)))) x436)))))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 64: s16/dec/$ -/
noncomputable def formula64 : Noun := Pill.dec.battery

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- the formula of row 65: s10/ca/pat/$ -/
noncomputable def formula65 : Noun := Pill.ca.pat.battery

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- the formula of row 66: s10/ca/uni/$ -/
noncomputable def formula66 : Noun := Pill.ca.uni.battery

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- The row of `s8/ev/flag/$`. -/
noncomputable abbrev «s8/ev/flag/$».row : Row := row21

theorem «s8/ev/flag/$».row_at : table.get 21 = some «s8/ev/flag/$».row := by kernel_rfl

/-- The nomm of `s8/ev/flag/$`, as the dump has it. -/
noncomputable def «s8/ev/flag/$».nomm : Nomm := (Nomm.n7 n107 n119)

theorem «s8/ev/flag/$».nomm_eq : nommOf store table «s8/ev/flag/$».row.c = «s8/ev/flag/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/flag/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/flag/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/flag/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/flag/$».row.f) = nommG lib gul t x «s8/ev/flag/$».nomm :=
  «s8/ev/flag/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/flag/$».row_at row21_checked gul t hx

/-- the formula of row 21: s8/ev/flag/$ -/
noncomputable def formula21 : Noun := (C (A 8) (C Pill.nhf91dc55c081f (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 114)) (C (A 0) (A 56)))) (C (C (A 6) x441) (C (A 0) (A 2))))) (C (A 0) (A 2)))))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s8/ev/cell/$`. -/
noncomputable abbrev «s8/ev/cell/$».row : Row := row22

theorem «s8/ev/cell/$».row_at : table.get 22 = some «s8/ev/cell/$».row := by kernel_rfl

/-- The nomm of `s8/ev/cell/$`, as the dump has it. -/
noncomputable def «s8/ev/cell/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 24)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n3 (Nomm.n0 25)) (Nomm.n0 13))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 24)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 13))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 114)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh12cf0bcc04d4 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2014)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) x401))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 13))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 107) (A 0)) (C (C (A 0) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 24)))) (C (C (C (A 0) (A 25)) (C (A 0) (A 26))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 24)))) x436)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n3 (Nomm.n0 4)) (Nomm.n0 5)))))) (store.env 3818))))

theorem «s8/ev/cell/$».nomm_eq : nommOf store table «s8/ev/cell/$».row.c = «s8/ev/cell/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/cell/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/cell/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/cell/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/cell/$».row.f) = nommG lib gul t x «s8/ev/cell/$».nomm :=
  «s8/ev/cell/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/cell/$».row_at row22_checked gul t hx

/-- the formula of row 22: s8/ev/cell/$ -/
noncomputable def formula22 : Noun := (C (A 6) x443)

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s8/ev/firm/$/^0/$`. -/
noncomputable abbrev «s8/ev/firm/$/^0/$».row : Row := row23

theorem «s8/ev/firm/$/^0/$».row_at : table.get 23 = some «s8/ev/firm/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/firm/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/firm/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6)) n138)

theorem «s8/ev/firm/$/^0/$».nomm_eq : nommOf store table «s8/ev/firm/$/^0/$».row.c = «s8/ev/firm/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/firm/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/firm/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/firm/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/firm/$/^0/$».row.f) = nommG lib gul t x «s8/ev/firm/$/^0/$».nomm :=
  «s8/ev/firm/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/firm/$/^0/$».row_at row23_checked gul t hx

/-- the formula of row 23: s8/ev/firm/$/^0/$ -/
noncomputable def formula23 : Noun := (C (A 6) x449)

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

end Gen.Ev
end Link
end Formalization
