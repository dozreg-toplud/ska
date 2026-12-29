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

/-- The row of `row215/`. -/
noncomputable abbrev «row215/».row : Row := row215

theorem «row215/».row_at : table.get 215 = some «row215/».row := by kernel_rfl

/-- The nomm of `row215/`, as the dump has it. -/
noncomputable def «row215/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n173)

theorem «row215/».nomm_eq : nommOf store table «row215/».row.c = «row215/».nomm := by kernel_rfl

/-- **The first fact of `row215/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row215/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row215/».row.k x) :
    minkR lib gul t x (store.env «row215/».row.f) = nommG lib gul t x «row215/».nomm :=
  «row215/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row215/».row_at row215_checked gul t hx

/-- the formula of row 215: None -/
noncomputable def formula215 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell215_formula : (bellAt store table 215).fol = formula215 := by kernel_rfl

/-- The row of `row217/`. -/
noncomputable abbrev «row217/».row : Row := row217

theorem «row217/».row_at : table.get 217 = some «row217/».row := by kernel_rfl

/-- The nomm of `row217/`, as the dump has it. -/
noncomputable def «row217/».nomm : Nomm := (Nomm.n0 28)

theorem «row217/».nomm_eq : nommOf store table «row217/».row.c = «row217/».nomm := by kernel_rfl

/-- **The first fact of `row217/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row217/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row217/».row.k x) :
    minkR lib gul t x (store.env «row217/».row.f) = nommG lib gul t x «row217/».nomm :=
  «row217/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row217/».row_at row217_checked gul t hx

/-- the formula of row 217: None -/
noncomputable def formula217 : Noun := (C (A 0) (A 28))

@[link_gen] theorem bell217_formula : (bellAt store table 217).fol = formula217 := by kernel_rfl

/-- The row of `row218/`. -/
noncomputable abbrev «row218/».row : Row := row218

theorem «row218/».row_at : table.get 218 = some «row218/».row := by kernel_rfl

/-- The nomm of `row218/`, as the dump has it. -/
noncomputable def «row218/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) n178)

theorem «row218/».nomm_eq : nommOf store table «row218/».row.c = «row218/».nomm := by kernel_rfl

/-- **The first fact of `row218/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row218/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row218/».row.k x) :
    minkR lib gul t x (store.env «row218/».row.f) = nommG lib gul t x «row218/».nomm :=
  «row218/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row218/».row_at row218_checked gul t hx

/-- the formula of row 218: None -/
noncomputable def formula218 : Noun := (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) x628)))))))))

@[link_gen] theorem bell218_formula : (bellAt store table 218).fol = formula218 := by kernel_rfl

/-- the formula of row 388: s13/mock/$ -/
noncomputable def formula388 : Noun := Pill.mock.battery

@[link_gen] theorem bell388_formula : (bellAt store table 388).fol = formula388 := by kernel_rfl

/-- the formula of row 389: None -/
noncomputable def formula389 : Noun := Pill.soft.gate.battery

@[link_gen] theorem bell389_formula : (bellAt store table 389).fol = formula389 := by kernel_rfl

/-- the formula of row 390: s13/smyt/$ -/
noncomputable def formula390 : Noun := (C (C (A 1) (A 1702063986)) (C (C (A 1) (C (C (A 47) (A 0)) (C (C (A 47) (A 0)) (A 0)))) (C (A 8) x631)))

@[link_gen] theorem bell390_formula : (bellAt store table 390).fol = formula390 := by kernel_rfl

/-- The row of `row222/`. -/
noncomputable abbrev «row222/».row : Row := row222

theorem «row222/».row_at : table.get 222 = some «row222/».row := by kernel_rfl

/-- The nomm of `row222/`, as the dump has it. -/
noncomputable def «row222/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 216).fol) (some (Prod.mk (bellAt store table 216) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 222).fol) (some (Prod.mk (bellAt store table 222) (Prod.mk none Sock.dunno))))))

theorem «row222/».nomm_eq : nommOf store table «row222/».row.c = «row222/».nomm := by kernel_rfl

/-- **The first fact of `row222/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row222/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row222/».row.k x) :
    minkR lib gul t x (store.env «row222/».row.f) = nommG lib gul t x «row222/».nomm :=
  «row222/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row222/».row_at row222_checked gul t hx

/-- the formula of row 216: None -/
noncomputable def formula216 : Noun := Pill.in.put.battery

@[link_gen] theorem bell216_formula : (bellAt store table 216).fol = formula216 := by kernel_rfl

/-- the formula of row 222: None -/
noncomputable def formula222 : Noun := Pill.in.gas.loop

@[link_gen] theorem bell222_formula : (bellAt store table 222).fol = formula222 := by kernel_rfl

/-- The row of `row239/`. -/
noncomputable abbrev «row239/».row : Row := row239

theorem «row239/».row_at : table.get 239 = some «row239/».row := by kernel_rfl

/-- The nomm of `row239/`, as the dump has it. -/
noncomputable def «row239/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 409).fol) (some (Prod.mk (bellAt store table 409) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 225).fol) (some (Prod.mk (bellAt store table 225) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 239).fol) (some (Prod.mk (bellAt store table 239) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 239).fol) (some (Prod.mk (bellAt store table 239) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row239/».nomm_eq : nommOf store table «row239/».row.c = «row239/».nomm := by kernel_rfl

/-- **The first fact of `row239/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row239/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row239/».row.k x) :
    minkR lib gul t x (store.env «row239/».row.f) = nommG lib gul t x «row239/».nomm :=
  «row239/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row239/».row_at row239_checked gul t hx

/-- the formula of row 239: None -/
noncomputable def formula239 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell239_formula : (bellAt store table 239).fol = formula239 := by kernel_rfl

/-- the formula of row 409: None -/
noncomputable def formula409 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell409_formula : (bellAt store table 409).fol = formula409 := by kernel_rfl

/-- The row of `row246/`. -/
noncomputable abbrev «row246/».row : Row := row246

theorem «row246/».row_at : table.get 246 = some «row246/».row := by kernel_rfl

/-- The nomm of `row246/`, as the dump has it. -/
noncomputable def «row246/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row246/».nomm_eq : nommOf store table «row246/».row.c = «row246/».nomm := by kernel_rfl

/-- **The first fact of `row246/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row246/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row246/».row.k x) :
    minkR lib gul t x (store.env «row246/».row.f) = nommG lib gul t x «row246/».nomm :=
  «row246/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row246/».row_at row246_checked gul t hx

/-- the formula of row 246: None -/
noncomputable def formula246 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell246_formula : (bellAt store table 246).fol = formula246 := by kernel_rfl

/-- The row of `row247/`. -/
noncomputable abbrev «row247/».row : Row := row247

theorem «row247/».row_at : table.get 247 = some «row247/».row := by kernel_rfl

/-- The nomm of `row247/`, as the dump has it. -/
noncomputable def «row247/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row247/».nomm_eq : nommOf store table «row247/».row.c = «row247/».nomm := by kernel_rfl

/-- **The first fact of `row247/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row247/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row247/».row.k x) :
    minkR lib gul t x (store.env «row247/».row.f) = nommG lib gul t x «row247/».nomm :=
  «row247/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row247/».row_at row247_checked gul t hx

/-- the formula of row 247: None -/
noncomputable def formula247 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell247_formula : (bellAt store table 247).fol = formula247 := by kernel_rfl

/-- The row of `row248/`. -/
noncomputable abbrev «row248/».row : Row := row248

theorem «row248/».row_at : table.get 248 = some «row248/».row := by kernel_rfl

/-- The nomm of `row248/`, as the dump has it. -/
noncomputable def «row248/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 414).fol) (some (Prod.mk (bellAt store table 414) (Prod.mk none Sock.dunno)))))))

theorem «row248/».nomm_eq : nommOf store table «row248/».row.c = «row248/».nomm := by kernel_rfl

/-- **The first fact of `row248/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row248/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row248/».row.k x) :
    minkR lib gul t x (store.env «row248/».row.f) = nommG lib gul t x «row248/».nomm :=
  «row248/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row248/».row_at row248_checked gul t hx

/-- the formula of row 248: None -/
noncomputable def formula248 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell248_formula : (bellAt store table 248).fol = formula248 := by kernel_rfl

/-- the formula of row 414: s15/in/apt -/
noncomputable def formula414 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x272)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell414_formula : (bellAt store table 414).fol = formula414 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
