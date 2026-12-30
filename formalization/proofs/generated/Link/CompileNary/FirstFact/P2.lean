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

/-- The row of `row221/`. -/
noncomputable abbrev «row221/».row : Row := row221

theorem «row221/».row_at : table.get 221 = some «row221/».row := by kernel_rfl

/-- The nomm of `row221/`, as the dump has it. -/
noncomputable def «row221/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 216).fol) (some (Prod.mk (bellAt store table 216) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 221).fol) (some (Prod.mk (bellAt store table 221) (Prod.mk none Sock.dunno))))))

theorem «row221/».nomm_eq : nommOf store table «row221/».row.c = «row221/».nomm := by kernel_rfl

/-- **The first fact of `row221/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row221/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row221/».row.k x) :
    minkR lib gul t x (store.env «row221/».row.f) = nommG lib gul t x «row221/».nomm :=
  «row221/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row221/».row_at row221_checked gul t hx

/-- the formula of row 216: None -/
noncomputable def formula216 : Noun := Pill.in.put.battery

@[link_gen] theorem bell216_formula : (bellAt store table 216).fol = formula216 := by kernel_rfl

/-- the formula of row 221: None -/
noncomputable def formula221 : Noun := Pill.in.gas.loop

@[link_gen] theorem bell221_formula : (bellAt store table 221).fol = formula221 := by kernel_rfl

/-- The row of `row242/`. -/
noncomputable abbrev «row242/».row : Row := row242

theorem «row242/».row_at : table.get 242 = some «row242/».row := by kernel_rfl

/-- The nomm of `row242/`, as the dump has it. -/
noncomputable def «row242/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 410).fol) (some (Prod.mk (bellAt store table 410) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 225).fol) (some (Prod.mk (bellAt store table 225) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 242).fol) (some (Prod.mk (bellAt store table 242) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 242).fol) (some (Prod.mk (bellAt store table 242) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row242/».nomm_eq : nommOf store table «row242/».row.c = «row242/».nomm := by kernel_rfl

/-- **The first fact of `row242/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row242/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row242/».row.k x) :
    minkR lib gul t x (store.env «row242/».row.f) = nommG lib gul t x «row242/».nomm :=
  «row242/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row242/».row_at row242_checked gul t hx

/-- the formula of row 242: None -/
noncomputable def formula242 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell242_formula : (bellAt store table 242).fol = formula242 := by kernel_rfl

/-- the formula of row 410: None -/
noncomputable def formula410 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell410_formula : (bellAt store table 410).fol = formula410 := by kernel_rfl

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

/-- The row of `row251/`. -/
noncomputable abbrev «row251/».row : Row := row251

theorem «row251/».row_at : table.get 251 = some «row251/».row := by kernel_rfl

/-- The nomm of `row251/`, as the dump has it. -/
noncomputable def «row251/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row251/».nomm_eq : nommOf store table «row251/».row.c = «row251/».nomm := by kernel_rfl

/-- **The first fact of `row251/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row251/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row251/».row.k x) :
    minkR lib gul t x (store.env «row251/».row.f) = nommG lib gul t x «row251/».nomm :=
  «row251/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row251/».row_at row251_checked gul t hx

/-- the formula of row 251: None -/
noncomputable def formula251 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell251_formula : (bellAt store table 251).fol = formula251 := by kernel_rfl

/-- The row of `row252/`. -/
noncomputable abbrev «row252/».row : Row := row252

theorem «row252/».row_at : table.get 252 = some «row252/».row := by kernel_rfl

/-- The nomm of `row252/`, as the dump has it. -/
noncomputable def «row252/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row252/».nomm_eq : nommOf store table «row252/».row.c = «row252/».nomm := by kernel_rfl

/-- **The first fact of `row252/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row252/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row252/».row.k x) :
    minkR lib gul t x (store.env «row252/».row.f) = nommG lib gul t x «row252/».nomm :=
  «row252/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row252/».row_at row252_checked gul t hx

/-- the formula of row 252: None -/
noncomputable def formula252 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell252_formula : (bellAt store table 252).fol = formula252 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
