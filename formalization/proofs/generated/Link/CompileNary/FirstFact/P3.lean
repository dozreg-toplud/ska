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

/-- The row of `row253/`. -/
noncomputable abbrev «row253/».row : Row := row253

theorem «row253/».row_at : table.get 253 = some «row253/».row := by kernel_rfl

/-- The nomm of `row253/`, as the dump has it. -/
noncomputable def «row253/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row253/».nomm_eq : nommOf store table «row253/».row.c = «row253/».nomm := by kernel_rfl

/-- **The first fact of `row253/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row253/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row253/».row.k x) :
    minkR lib gul t x (store.env «row253/».row.f) = nommG lib gul t x «row253/».nomm :=
  «row253/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row253/».row_at row253_checked gul t hx

/-- the formula of row 253: None -/
noncomputable def formula253 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell253_formula : (bellAt store table 253).fol = formula253 := by kernel_rfl

/-- The row of `row260/`. -/
noncomputable abbrev «row260/».row : Row := row260

theorem «row260/».row_at : table.get 260 = some «row260/».row := by kernel_rfl

/-- The nomm of `row260/`, as the dump has it. -/
noncomputable def «row260/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 430).fol) (some (Prod.mk (bellAt store table 430) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row260/».nomm_eq : nommOf store table «row260/».row.c = «row260/».nomm := by kernel_rfl

/-- **The first fact of `row260/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row260/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row260/».row.k x) :
    minkR lib gul t x (store.env «row260/».row.f) = nommG lib gul t x «row260/».nomm :=
  «row260/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row260/».row_at row260_checked gul t hx

/-- the formula of row 430: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula430 : Noun := (C (A 8) x640)

@[link_gen] theorem bell430_formula : (bellAt store table 430).fol = formula430 := by kernel_rfl

/-- The row of `row261/`. -/
noncomputable abbrev «row261/».row : Row := row261

theorem «row261/».row_at : table.get 261 = some «row261/».row := by kernel_rfl

/-- The nomm of `row261/`, as the dump has it. -/
noncomputable def «row261/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n188 n201)

theorem «row261/».nomm_eq : nommOf store table «row261/».row.c = «row261/».nomm := by kernel_rfl

/-- **The first fact of `row261/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row261/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row261/».row.k x) :
    minkR lib gul t x (store.env «row261/».row.f) = nommG lib gul t x «row261/».nomm :=
  «row261/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row261/».row_at row261_checked gul t hx

/-- the formula of row 113: s6/hinted/$ -/
noncomputable def formula113 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x650))

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

/-- the formula of row 261: None -/
noncomputable def formula261 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x648)))))))

@[link_gen] theorem bell261_formula : (bellAt store table 261).fol = formula261 := by kernel_rfl

/-- The row of `row282/`. -/
noncomputable abbrev «row282/».row : Row := row282

theorem «row282/».row_at : table.get 282 = some «row282/».row := by kernel_rfl

/-- The nomm of `row282/`, as the dump has it. -/
noncomputable def «row282/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row282/».nomm_eq : nommOf store table «row282/».row.c = «row282/».nomm := by kernel_rfl

/-- **The first fact of `row282/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row282/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row282/».row.k x) :
    minkR lib gul t x (store.env «row282/».row.f) = nommG lib gul t x «row282/».nomm :=
  «row282/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row282/».row_at row282_checked gul t hx

/-- the formula of row 282: None -/
noncomputable def formula282 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell282_formula : (bellAt store table 282).fol = formula282 := by kernel_rfl

/-- The row of `row284/`. -/
noncomputable abbrev «row284/».row : Row := row284

theorem «row284/».row_at : table.get 284 = some «row284/».row := by kernel_rfl

/-- The nomm of `row284/`, as the dump has it. -/
noncomputable def «row284/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 347).fol) (some (Prod.mk (bellAt store table 347) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno))))))

theorem «row284/».nomm_eq : nommOf store table «row284/».row.c = «row284/».nomm := by kernel_rfl

/-- **The first fact of `row284/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row284/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row284/».row.k x) :
    minkR lib gul t x (store.env «row284/».row.f) = nommG lib gul t x «row284/».nomm :=
  «row284/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row284/».row_at row284_checked gul t hx

/-- the formula of row 284: None -/
noncomputable def formula284 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell284_formula : (bellAt store table 284).fol = formula284 := by kernel_rfl

/-- the formula of row 347: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula347 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x652))))))

@[link_gen] theorem bell347_formula : (bellAt store table 347).fol = formula347 := by kernel_rfl

/-- The row of `row285/`. -/
noncomputable abbrev «row285/».row : Row := row285

theorem «row285/».row_at : table.get 285 = some «row285/».row := by kernel_rfl

/-- The nomm of `row285/`, as the dump has it. -/
noncomputable def «row285/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 441).fol) (some (Prod.mk (bellAt store table 441) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 285).fol) (some (Prod.mk (bellAt store table 285) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 285).fol) (some (Prod.mk (bellAt store table 285) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 442).fol) (some (Prod.mk (bellAt store table 442) (Prod.mk none Sock.dunno)))))))) (store.env 29791))))

theorem «row285/».nomm_eq : nommOf store table «row285/».row.c = «row285/».nomm := by kernel_rfl

/-- **The first fact of `row285/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row285/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row285/».row.k x) :
    minkR lib gul t x (store.env «row285/».row.f) = nommG lib gul t x «row285/».nomm :=
  «row285/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row285/».row_at row285_checked gul t hx

/-- the formula of row 285: None -/
noncomputable def formula285 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell285_formula : (bellAt store table 285).fol = formula285 := by kernel_rfl

/-- the formula of row 441: None -/
noncomputable def formula441 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell441_formula : (bellAt store table 441).fol = formula441 := by kernel_rfl

/-- the formula of row 442: None -/
noncomputable def formula442 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell442_formula : (bellAt store table 442).fol = formula442 := by kernel_rfl

/-- The row of `row286/`. -/
noncomputable abbrev «row286/».row : Row := row286

theorem «row286/».row_at : table.get 286 = some «row286/».row := by kernel_rfl

/-- The nomm of `row286/`, as the dump has it. -/
noncomputable def «row286/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 348).fol) (some (Prod.mk (bellAt store table 348) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 286).fol) (some (Prod.mk (bellAt store table 286) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 286).fol) (some (Prod.mk (bellAt store table 286) (Prod.mk none Sock.dunno))))))

theorem «row286/».nomm_eq : nommOf store table «row286/».row.c = «row286/».nomm := by kernel_rfl

/-- **The first fact of `row286/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row286/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row286/».row.k x) :
    minkR lib gul t x (store.env «row286/».row.f) = nommG lib gul t x «row286/».nomm :=
  «row286/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row286/».row_at row286_checked gul t hx

/-- the formula of row 286: None -/
noncomputable def formula286 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell286_formula : (bellAt store table 286).fol = formula286 := by kernel_rfl

/-- the formula of row 348: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula348 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x654))))))

@[link_gen] theorem bell348_formula : (bellAt store table 348).fol = formula348 := by kernel_rfl

/-- The row of `row314/`. -/
noncomputable abbrev «row314/».row : Row := row314

theorem «row314/».row_at : table.get 314 = some «row314/».row := by kernel_rfl

/-- The nomm of `row314/`, as the dump has it. -/
noncomputable def «row314/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n218)

theorem «row314/».nomm_eq : nommOf store table «row314/».row.c = «row314/».nomm := by kernel_rfl

/-- **The first fact of `row314/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row314/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row314/».row.k x) :
    minkR lib gul t x (store.env «row314/».row.f) = nommG lib gul t x «row314/».nomm :=
  «row314/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row314/».row_at row314_checked gul t hx

/-- the formula of row 201: s6/need-to-ordered/$ -/
noncomputable def formula201 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x656)))))

@[link_gen] theorem bell201_formula : (bellAt store table 201).fol = formula201 := by kernel_rfl

/-- the formula of row 314: None -/
noncomputable def formula314 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x656)))

@[link_gen] theorem bell314_formula : (bellAt store table 314).fol = formula314 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
