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
noncomputable def «row253/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 419).fol) (some (Prod.mk (bellAt store table 419) (Prod.mk none Sock.dunno)))))))

theorem «row253/».nomm_eq : nommOf store table «row253/».row.c = «row253/».nomm := by kernel_rfl

/-- **The first fact of `row253/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row253/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row253/».row.k x) :
    minkR lib gul t x (store.env «row253/».row.f) = nommG lib gul t x «row253/».nomm :=
  «row253/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row253/».row_at row253_checked gul t hx

/-- the formula of row 253: None -/
noncomputable def formula253 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell253_formula : (bellAt store table 253).fol = formula253 := by kernel_rfl

/-- the formula of row 419: s15/in/apt -/
noncomputable def formula419 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x272)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell419_formula : (bellAt store table 419).fol = formula419 := by kernel_rfl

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
noncomputable def formula430 : Noun := (C (A 8) x632)

@[link_gen] theorem bell430_formula : (bellAt store table 430).fol = formula430 := by kernel_rfl

/-- The row of `row265/`. -/
noncomputable abbrev «row265/».row : Row := row265

theorem «row265/».row_at : table.get 265 = some «row265/».row := by kernel_rfl

/-- The nomm of `row265/`, as the dump has it. -/
noncomputable def «row265/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n180 n193)

theorem «row265/».nomm_eq : nommOf store table «row265/».row.c = «row265/».nomm := by kernel_rfl

/-- **The first fact of `row265/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row265/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row265/».row.k x) :
    minkR lib gul t x (store.env «row265/».row.f) = nommG lib gul t x «row265/».nomm :=
  «row265/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row265/».row_at row265_checked gul t hx

/-- the formula of row 123: s6/hinted/$ -/
noncomputable def formula123 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x642))

@[link_gen] theorem bell123_formula : (bellAt store table 123).fol = formula123 := by kernel_rfl

/-- the formula of row 265: None -/
noncomputable def formula265 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x640)))))))

@[link_gen] theorem bell265_formula : (bellAt store table 265).fol = formula265 := by kernel_rfl

/-- The row of `row280/`. -/
noncomputable abbrev «row280/».row : Row := row280

theorem «row280/».row_at : table.get 280 = some «row280/».row := by kernel_rfl

/-- The nomm of `row280/`, as the dump has it. -/
noncomputable def «row280/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row280/».nomm_eq : nommOf store table «row280/».row.c = «row280/».nomm := by kernel_rfl

/-- **The first fact of `row280/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row280/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row280/».row.k x) :
    minkR lib gul t x (store.env «row280/».row.f) = nommG lib gul t x «row280/».nomm :=
  «row280/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row280/».row_at row280_checked gul t hx

/-- the formula of row 280: None -/
noncomputable def formula280 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell280_formula : (bellAt store table 280).fol = formula280 := by kernel_rfl

/-- The row of `row294/`. -/
noncomputable abbrev «row294/».row : Row := row294

theorem «row294/».row_at : table.get 294 = some «row294/».row := by kernel_rfl

/-- The nomm of `row294/`, as the dump has it. -/
noncomputable def «row294/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 349).fol) (some (Prod.mk (bellAt store table 349) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 294).fol) (some (Prod.mk (bellAt store table 294) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 294).fol) (some (Prod.mk (bellAt store table 294) (Prod.mk none Sock.dunno))))))

theorem «row294/».nomm_eq : nommOf store table «row294/».row.c = «row294/».nomm := by kernel_rfl

/-- **The first fact of `row294/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row294/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row294/».row.k x) :
    minkR lib gul t x (store.env «row294/».row.f) = nommG lib gul t x «row294/».nomm :=
  «row294/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row294/».row_at row294_checked gul t hx

/-- the formula of row 294: None -/
noncomputable def formula294 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell294_formula : (bellAt store table 294).fol = formula294 := by kernel_rfl

/-- the formula of row 349: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula349 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x644))))))

@[link_gen] theorem bell349_formula : (bellAt store table 349).fol = formula349 := by kernel_rfl

/-- The row of `row295/`. -/
noncomputable abbrev «row295/».row : Row := row295

theorem «row295/».row_at : table.get 295 = some «row295/».row := by kernel_rfl

/-- The nomm of `row295/`, as the dump has it. -/
noncomputable def «row295/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 451).fol) (some (Prod.mk (bellAt store table 451) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 295).fol) (some (Prod.mk (bellAt store table 295) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 295).fol) (some (Prod.mk (bellAt store table 295) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 452).fol) (some (Prod.mk (bellAt store table 452) (Prod.mk none Sock.dunno)))))))) (store.env 29851))))

theorem «row295/».nomm_eq : nommOf store table «row295/».row.c = «row295/».nomm := by kernel_rfl

/-- **The first fact of `row295/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row295/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row295/».row.k x) :
    minkR lib gul t x (store.env «row295/».row.f) = nommG lib gul t x «row295/».nomm :=
  «row295/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row295/».row_at row295_checked gul t hx

/-- the formula of row 295: None -/
noncomputable def formula295 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell295_formula : (bellAt store table 295).fol = formula295 := by kernel_rfl

/-- the formula of row 451: None -/
noncomputable def formula451 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell451_formula : (bellAt store table 451).fol = formula451 := by kernel_rfl

/-- the formula of row 452: None -/
noncomputable def formula452 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell452_formula : (bellAt store table 452).fol = formula452 := by kernel_rfl

/-- The row of `row296/`. -/
noncomputable abbrev «row296/».row : Row := row296

theorem «row296/».row_at : table.get 296 = some «row296/».row := by kernel_rfl

/-- The nomm of `row296/`, as the dump has it. -/
noncomputable def «row296/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 350).fol) (some (Prod.mk (bellAt store table 350) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 296).fol) (some (Prod.mk (bellAt store table 296) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 296).fol) (some (Prod.mk (bellAt store table 296) (Prod.mk none Sock.dunno))))))

theorem «row296/».nomm_eq : nommOf store table «row296/».row.c = «row296/».nomm := by kernel_rfl

/-- **The first fact of `row296/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row296/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row296/».row.k x) :
    minkR lib gul t x (store.env «row296/».row.f) = nommG lib gul t x «row296/».nomm :=
  «row296/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row296/».row_at row296_checked gul t hx

/-- the formula of row 296: None -/
noncomputable def formula296 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell296_formula : (bellAt store table 296).fol = formula296 := by kernel_rfl

/-- the formula of row 350: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula350 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x646))))))

@[link_gen] theorem bell350_formula : (bellAt store table 350).fol = formula350 := by kernel_rfl

/-- The row of `row314/`. -/
noncomputable abbrev «row314/».row : Row := row314

theorem «row314/».row_at : table.get 314 = some «row314/».row := by kernel_rfl

/-- The nomm of `row314/`, as the dump has it. -/
noncomputable def «row314/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n210)

theorem «row314/».nomm_eq : nommOf store table «row314/».row.c = «row314/».nomm := by kernel_rfl

/-- **The first fact of `row314/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row314/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row314/».row.k x) :
    minkR lib gul t x (store.env «row314/».row.f) = nommG lib gul t x «row314/».nomm :=
  «row314/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row314/».row_at row314_checked gul t hx

/-- the formula of row 201: s6/need-to-ordered/$ -/
noncomputable def formula201 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x648)))))

@[link_gen] theorem bell201_formula : (bellAt store table 201).fol = formula201 := by kernel_rfl

/-- the formula of row 314: None -/
noncomputable def formula314 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x648)))

@[link_gen] theorem bell314_formula : (bellAt store table 314).fol = formula314 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
