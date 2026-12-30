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

/-- The row of `row8/`. -/
noncomputable abbrev «row8/».row : Row := row8

theorem «row8/».row_at : table.get 8 = some «row8/».row := by kernel_rfl

/-- The nomm of `row8/`, as the dump has it. -/
noncomputable def «row8/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x632 (C (C (A 7) x633) (C (C (A 7) x634) (C (A 8) (C Pill.nh1294c914da39 x637)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 67).fol) (some (Prod.mk (bellAt store table 67) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 66).fol) (some (Prod.mk (bellAt store table 66) (Prod.mk none Sock.dunno)))))) (store.env 31156))))

theorem «row8/».nomm_eq : nommOf store table «row8/».row.c = «row8/».nomm := by kernel_rfl

/-- **The first fact of `row8/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row8/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row8/».row.k x) :
    minkR lib gul t x (store.env «row8/».row.f) = nommG lib gul t x «row8/».nomm :=
  «row8/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row8/».row_at row8_checked gul t hx

/-- the formula of row 66: s12/mean/$ -/
noncomputable def formula66 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 67: s13/mule/$ -/
noncomputable def formula67 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- The row of `row76/`. -/
noncomputable abbrev «row76/».row : Row := row76

theorem «row76/».row_at : table.get 76 = some «row76/».row := by kernel_rfl

/-- The nomm of `row76/`, as the dump has it. -/
noncomputable def «row76/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 225).fol) (some (Prod.mk (bellAt store table 225) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 76).fol) (some (Prod.mk (bellAt store table 76) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 76).fol) (some (Prod.mk (bellAt store table 76) (Prod.mk none Sock.dunno))))))))

theorem «row76/».nomm_eq : nommOf store table «row76/».row.c = «row76/».nomm := by kernel_rfl

/-- **The first fact of `row76/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row76/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row76/».row.k x) :
    minkR lib gul t x (store.env «row76/».row.f) = nommG lib gul t x «row76/».nomm :=
  «row76/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row76/».row_at row76_checked gul t hx

/-- the formula of row 76: None -/
noncomputable def formula76 : Noun := Pill.by.get.loop

@[link_gen] theorem bell76_formula : (bellAt store table 76).fol = formula76 := by kernel_rfl

/-- the formula of row 225: s15/gor/$ -/
noncomputable def formula225 : Noun := Pill.gor.battery

@[link_gen] theorem bell225_formula : (bellAt store table 225).fol = formula225 := by kernel_rfl

/-- The row of `row77/`. -/
noncomputable abbrev «row77/».row : Row := row77

theorem «row77/».row_at : table.get 77 = some «row77/».row := by kernel_rfl

/-- The nomm of `row77/`, as the dump has it. -/
noncomputable def «row77/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n173)

theorem «row77/».nomm_eq : nommOf store table «row77/».row.c = «row77/».nomm := by kernel_rfl

/-- **The first fact of `row77/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row77/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row77/».row.k x) :
    minkR lib gul t x (store.env «row77/».row.f) = nommG lib gul t x «row77/».nomm :=
  «row77/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row77/».row_at row77_checked gul t hx

/-- the formula of row 77: None -/
noncomputable def formula77 : Noun := Pill.by.put.loop

@[link_gen] theorem bell77_formula : (bellAt store table 77).fol = formula77 := by kernel_rfl

/-- the formula of row 226: s15/mor/$ -/
noncomputable def formula226 : Noun := Pill.mor.battery

@[link_gen] theorem bell226_formula : (bellAt store table 226).fol = formula226 := by kernel_rfl

/-- The row of `row93/`. -/
noncomputable abbrev «row93/».row : Row := row93

theorem «row93/».row_at : table.get 93 = some «row93/».row := by kernel_rfl

/-- The nomm of `row93/`, as the dump has it. -/
noncomputable def «row93/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row93/».nomm_eq : nommOf store table «row93/».row.c = «row93/».nomm := by kernel_rfl

/-- **The first fact of `row93/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row93/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row93/».row.k x) :
    minkR lib gul t x (store.env «row93/».row.f) = nommG lib gul t x «row93/».nomm :=
  «row93/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row93/».row_at row93_checked gul t hx

/-- the formula of row 93: None -/
noncomputable def formula93 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell93_formula : (bellAt store table 93).fol = formula93 := by kernel_rfl

/-- The row of `row112/`. -/
noncomputable abbrev «row112/».row : Row := row112

theorem «row112/».row_at : table.get 112 = some «row112/».row := by kernel_rfl

/-- The nomm of `row112/`, as the dump has it. -/
noncomputable def «row112/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))))

theorem «row112/».nomm_eq : nommOf store table «row112/».row.c = «row112/».nomm := by kernel_rfl

/-- **The first fact of `row112/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row112/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row112/».row.k x) :
    minkR lib gul t x (store.env «row112/».row.f) = nommG lib gul t x «row112/».nomm :=
  «row112/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row112/».row_at row112_checked gul t hx

/-- the formula of row 112: None -/
noncomputable def formula112 : Noun := (C (A 8) (C x638 (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell112_formula : (bellAt store table 112).fol = formula112 := by kernel_rfl

/-- the formula of row 260: None -/
noncomputable def formula260 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell260_formula : (bellAt store table 260).fol = formula260 := by kernel_rfl

/-- The row of `row158/`. -/
noncomputable abbrev «row158/».row : Row := row158

theorem «row158/».row_at : table.get 158 = some «row158/».row := by kernel_rfl

/-- The nomm of `row158/`, as the dump has it. -/
noncomputable def «row158/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row158/».nomm_eq : nommOf store table «row158/».row.c = «row158/».nomm := by kernel_rfl

/-- **The first fact of `row158/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row158/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row158/».row.k x) :
    minkR lib gul t x (store.env «row158/».row.f) = nommG lib gul t x «row158/».nomm :=
  «row158/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row158/».row_at row158_checked gul t hx

/-- the formula of row 158: None -/
noncomputable def formula158 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell158_formula : (bellAt store table 158).fol = formula158 := by kernel_rfl

/-- The row of `row212/`. -/
noncomputable abbrev «row212/».row : Row := row212

theorem «row212/».row_at : table.get 212 = some «row212/».row := by kernel_rfl

/-- The nomm of `row212/`, as the dump has it. -/
noncomputable def «row212/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.bif.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 384).fol) (some (Prod.mk (bellAt store table 384) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 212).fol) (some (Prod.mk (bellAt store table 212) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 212).fol) (some (Prod.mk (bellAt store table 212) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 385).fol) (some (Prod.mk (bellAt store table 385) (Prod.mk none Sock.dunno)))))))) (store.env 29378))))

theorem «row212/».nomm_eq : nommOf store table «row212/».row.c = «row212/».nomm := by kernel_rfl

/-- **The first fact of `row212/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row212/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row212/».row.k x) :
    minkR lib gul t x (store.env «row212/».row.f) = nommG lib gul t x «row212/».nomm :=
  «row212/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row212/».row_at row212_checked gul t hx

/-- the formula of row 212: None -/
noncomputable def formula212 : Noun := Pill.in.dif.loop1

@[link_gen] theorem bell212_formula : (bellAt store table 212).fol = formula212 := by kernel_rfl

/-- the formula of row 384: None -/
noncomputable def formula384 : Noun := Pill.in.bif.battery

@[link_gen] theorem bell384_formula : (bellAt store table 384).fol = formula384 := by kernel_rfl

/-- the formula of row 385: None -/
noncomputable def formula385 : Noun := Pill.in.dif.loop0

@[link_gen] theorem bell385_formula : (bellAt store table 385).fol = formula385 := by kernel_rfl

/-- The row of `row214/`. -/
noncomputable abbrev «row214/».row : Row := row214

theorem «row214/».row_at : table.get 214 = some «row214/».row := by kernel_rfl

/-- The nomm of `row214/`, as the dump has it. -/
noncomputable def «row214/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 124)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 386).fol) (some (Prod.mk (bellAt store table 386) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 252)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 225).fol) (some (Prod.mk (bellAt store table 225) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 214).fol) (some (Prod.mk (bellAt store table 214) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 214).fol) (some (Prod.mk (bellAt store table 214) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row214/».nomm_eq : nommOf store table «row214/».row.c = «row214/».nomm := by kernel_rfl

/-- **The first fact of `row214/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row214/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row214/».row.k x) :
    minkR lib gul t x (store.env «row214/».row.f) = nommG lib gul t x «row214/».nomm :=
  «row214/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row214/».row_at row214_checked gul t hx

/-- the formula of row 214: None -/
noncomputable def formula214 : Noun := Pill.in.del.loop1

@[link_gen] theorem bell214_formula : (bellAt store table 214).fol = formula214 := by kernel_rfl

/-- the formula of row 386: None -/
noncomputable def formula386 : Noun := Pill.in.del.loop0

@[link_gen] theorem bell386_formula : (bellAt store table 386).fol = formula386 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
