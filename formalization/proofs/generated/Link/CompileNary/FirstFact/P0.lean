import proofs.generated.Link.CompileNary.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s3/compiled-mono/$+ s3/compiled-nary/$+ s3/compile-nary/$+ s3/compile-nary/$/^0/$+ s3/compile-nary/$/^0/$/^0/$+ s3/compile-nary/$/^0/$/^1/$+ s6/compile-body/$+ s6/compile-body/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CompileNary

open Nock

open SkaModel

/-- The row of `s3/compiled-mono/$`. -/
noncomputable abbrev «s3/compiled-mono/$».row : Row := row0

theorem «s3/compiled-mono/$».row_at : table.get 0 = some «s3/compiled-mono/$».row := by kernel_rfl

/-- The nomm of `s3/compiled-mono/$`, as the dump has it. -/
noncomputable def «s3/compiled-mono/$».nomm : Nomm := (Nomm.n7 n14 n24)

theorem «s3/compiled-mono/$».nomm_eq : nommOf store table «s3/compiled-mono/$».row.c = «s3/compiled-mono/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compiled-mono/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compiled-mono/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compiled-mono/$».row.k x) :
    minkR lib gul t x (store.env «s3/compiled-mono/$».row.f) = nommG lib gul t x «s3/compiled-mono/$».nomm :=
  «s3/compiled-mono/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compiled-mono/$».row_at row0_checked gul t hx

/-- the formula of row 0: s3/compiled-mono/$ -/
noncomputable def formula0 : Noun := (C (A 8) x4)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 2: s3/compile-nary/$ -/
noncomputable def formula2 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 126)))) Pill.nh96937a112107))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 6: s6/compile-body/$ -/
noncomputable def formula6 : Noun := (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) x561)) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 15: None -/
noncomputable def formula15 : Noun := Pill.by.put.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := Pill.by.get.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 20: s5/nary-edges/$ -/
noncomputable def formula20 : Noun := (C (A 8) (C (C (A 9) (C (A 1564410) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x565) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 24: s5/optimize-ssa/$ -/
noncomputable def formula24 : Noun := (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x562)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 64: s5/trim-inputs/$ -/
noncomputable def formula64 : Noun := (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) (C (A 8) x566)) (C (A 0) (A 1))))) (C (A 8) x572)))

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s3/compiled-nary/$`. -/
noncomputable abbrev «s3/compiled-nary/$».row : Row := row1

theorem «s3/compiled-nary/$».row_at : table.get 1 = some «s3/compiled-nary/$».row := by kernel_rfl

/-- The nomm of `s3/compiled-nary/$`, as the dump has it. -/
noncomputable def «s3/compiled-nary/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 247 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 126)))) Pill.nh96937a112107))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1006) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 247)))

theorem «s3/compiled-nary/$».nomm_eq : nommOf store table «s3/compiled-nary/$».row.c = «s3/compiled-nary/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compiled-nary/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compiled-nary/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compiled-nary/$».row.k x) :
    minkR lib gul t x (store.env «s3/compiled-nary/$».row.f) = nommG lib gul t x «s3/compiled-nary/$».nomm :=
  «s3/compiled-nary/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compiled-nary/$».row_at row1_checked gul t hx

/-- the formula of row 1: s3/compiled-nary/$ -/
noncomputable def formula1 : Noun := (C (A 7) x5)

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 12: None -/
noncomputable def formula12 : Noun := Pill.by.got.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s3/compile-nary/$`. -/
noncomputable abbrev «s3/compile-nary/$».row : Row := row2

theorem «s3/compile-nary/$».row_at : table.get 2 = some «s3/compile-nary/$».row := by kernel_rfl

/-- The nomm of `s3/compile-nary/$`, as the dump has it. -/
noncomputable def «s3/compile-nary/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 126)))) Pill.nh96937a112107))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))))

theorem «s3/compile-nary/$».nomm_eq : nommOf store table «s3/compile-nary/$».row.c = «s3/compile-nary/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compile-nary/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compile-nary/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compile-nary/$».row.k x) :
    minkR lib gul t x (store.env «s3/compile-nary/$».row.f) = nommG lib gul t x «s3/compile-nary/$».nomm :=
  «s3/compile-nary/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compile-nary/$».row_at row2_checked gul t hx

/-- the formula of row 3: s3/compile-nary/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 126)))) Pill.nh96937a112107))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s3/compile-nary/$/^0/$`. -/
noncomputable abbrev «s3/compile-nary/$/^0/$».row : Row := row3

theorem «s3/compile-nary/$/^0/$».row_at : table.get 3 = some «s3/compile-nary/$/^0/$».row := by kernel_rfl

/-- The nomm of `s3/compile-nary/$/^0/$`, as the dump has it. -/
noncomputable def «s3/compile-nary/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 126)) n32 n51)

theorem «s3/compile-nary/$/^0/$».nomm_eq : nommOf store table «s3/compile-nary/$/^0/$».row.c = «s3/compile-nary/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compile-nary/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compile-nary/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compile-nary/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s3/compile-nary/$/^0/$».row.f) = nommG lib gul t x «s3/compile-nary/$/^0/$».nomm :=
  «s3/compile-nary/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compile-nary/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 4: s3/compile-nary/$/^0/$/^0/$ -/
noncomputable def formula4 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) x579))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.by.has.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 18: s15/biff/$ -/
noncomputable def formula18 : Noun := Pill.biff.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 19: s15/silt/$ -/
noncomputable def formula19 : Noun := Pill.silt.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 21: s15/roll/$ -/
noncomputable def formula21 : Noun := Pill.roll.battery

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 22: s9/bell/$ -/
noncomputable def formula22 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- the formula of row 23: s15/weld/$ -/
noncomputable def formula23 : Noun := Pill.weld.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s3/compile-nary/$/^0/$/^0/$`. -/
noncomputable abbrev «s3/compile-nary/$/^0/$/^0/$».row : Row := row4

theorem «s3/compile-nary/$/^0/$/^0/$».row_at : table.get 4 = some «s3/compile-nary/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s3/compile-nary/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s3/compile-nary/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 32759) n68)

theorem «s3/compile-nary/$/^0/$/^0/$».nomm_eq : nommOf store table «s3/compile-nary/$/^0/$/^0/$».row.c = «s3/compile-nary/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compile-nary/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compile-nary/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compile-nary/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s3/compile-nary/$/^0/$/^0/$».row.f) = nommG lib gul t x «s3/compile-nary/$/^0/$/^0/$».nomm :=
  «s3/compile-nary/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compile-nary/$/^0/$/^0/$».row_at row4_checked gul t hx

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := Pill.in.dif.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 13: None -/
noncomputable def formula13 : Noun := Pill.in.del.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 14: None -/
noncomputable def formula14 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 65: s15/by/tap -/
noncomputable def formula65 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- The row of `s3/compile-nary/$/^0/$/^1/$`. -/
noncomputable abbrev «s3/compile-nary/$/^0/$/^1/$».row : Row := row5

theorem «s3/compile-nary/$/^0/$/^1/$».row_at : table.get 5 = some «s3/compile-nary/$/^0/$/^1/$».row := by kernel_rfl

/-- The nomm of `s3/compile-nary/$/^0/$/^1/$`, as the dump has it. -/
noncomputable def «s3/compile-nary/$/^0/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 254)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))

theorem «s3/compile-nary/$/^0/$/^1/$».nomm_eq : nommOf store table «s3/compile-nary/$/^0/$/^1/$».row.c = «s3/compile-nary/$/^0/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compile-nary/$/^0/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compile-nary/$/^0/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compile-nary/$/^0/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s3/compile-nary/$/^0/$/^1/$».row.f) = nommG lib gul t x «s3/compile-nary/$/^0/$/^1/$».nomm :=
  «s3/compile-nary/$/^0/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compile-nary/$/^0/$/^1/$».row_at row5_checked gul t hx

/-- the formula of row 5: s3/compile-nary/$/^0/$/^1/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 4294967295)))) Pill.nh55e64f917d5f)) Pill.nh0c62329cbf06))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := Pill.ju.put.battery

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/compile-body/$`. -/
noncomputable abbrev «s6/compile-body/$».row : Row := row6

theorem «s6/compile-body/$».row_at : table.get 6 = some «s6/compile-body/$».row := by kernel_rfl

/-- The nomm of `s6/compile-body/$`, as the dump has it. -/
noncomputable def «s6/compile-body/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2046) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) x561)) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))

theorem «s6/compile-body/$».nomm_eq : nommOf store table «s6/compile-body/$».row.c = «s6/compile-body/$».nomm := by kernel_rfl

/-- **The first fact of `s6/compile-body/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/compile-body/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-body/$».row.k x) :
    minkR lib gul t x (store.env «s6/compile-body/$».row.f) = nommG lib gul t x «s6/compile-body/$».nomm :=
  «s6/compile-body/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/compile-body/$».row_at row6_checked gul t hx

/-- the formula of row 8: None -/
noncomputable def formula8 : Noun := Pill.nh8ecbd769555d

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/compile-body/$/^0/$`. -/
noncomputable abbrev «s6/compile-body/$/^0/$».row : Row := row7

theorem «s6/compile-body/$/^0/$».row_at : table.get 7 = some «s6/compile-body/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/compile-body/$/^0/$`, as the dump has it. -/
noncomputable def «s6/compile-body/$/^0/$».nomm : Nomm := (Nomm.n7 n120 n161)

theorem «s6/compile-body/$/^0/$».nomm_eq : nommOf store table «s6/compile-body/$/^0/$».row.c = «s6/compile-body/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/compile-body/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/compile-body/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-body/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/compile-body/$/^0/$».row.f) = nommG lib gul t x «s6/compile-body/$/^0/$».nomm :=
  «s6/compile-body/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/compile-body/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/compile-body/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 8) x561)

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 25: s6/comp/$/add-ops/$ -/
noncomputable def formula25 : Noun := Pill.comp.add_ops.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 26: s6/comp/$/coerce-lazy/$ -/
noncomputable def formula26 : Noun := (C (A 7) x630)

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 27: s6/comp/$/run/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 1) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x596)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h3ea44bae6ade) (C (A 6) x600)))))) (C (A 9) (C (A 5) (C (A 0) (A 1))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- the formula of row 28: s6/comp/$/to-straight/$ -/
noncomputable def formula28 : Noun := (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x609)))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 29: s6/comp/$/need-ord-alloc-regs/$ -/
noncomputable def formula29 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x610 x618))))))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 30: s6/comp/$/soft-done -/
noncomputable def formula30 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x631))))))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 31: s6/bake-need/$ -/
noncomputable def formula31 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) x619)) x628))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 32: s6/shape-to-lay/$ -/
noncomputable def formula32 : Noun := (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 119)) Pill.nh5965d0df588d)))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- the formula of row 33: s6/inlined/$ -/
noncomputable def formula33 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x591))))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 34: s6/comp/$/kerf/$ -/
noncomputable def formula34 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x601) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x602))))))))))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 35: s15/turn/$ -/
noncomputable def formula35 : Noun := Pill.turn.battery

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 36: s6/comp/$/nary-shape/$ -/
noncomputable def formula36 : Noun := (C (A 8) x593)

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
