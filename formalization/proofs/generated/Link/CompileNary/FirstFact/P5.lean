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

/-- The row of `row404/`. -/
noncomputable abbrev «row404/».row : Row := row404

theorem «row404/».row_at : table.get 404 = some «row404/».row := by kernel_rfl

/-- The nomm of `row404/`, as the dump has it. -/
noncomputable def «row404/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 538).fol) (some (Prod.mk (bellAt store table 538) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 404).fol) (some (Prod.mk (bellAt store table 404) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 404).fol) (some (Prod.mk (bellAt store table 404) (Prod.mk none Sock.dunno))))))

theorem «row404/».nomm_eq : nommOf store table «row404/».row.c = «row404/».nomm := by kernel_rfl

/-- **The first fact of `row404/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row404/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row404/».row.k x) :
    minkR lib gul t x (store.env «row404/».row.f) = nommG lib gul t x «row404/».nomm :=
  «row404/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row404/».row_at row404_checked gul t hx

/-- the formula of row 404: None -/
noncomputable def formula404 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell404_formula : (bellAt store table 404).fol = formula404 := by kernel_rfl

/-- the formula of row 538: None -/
noncomputable def formula538 : Noun := (C (A 7) x134)

@[link_gen] theorem bell538_formula : (bellAt store table 538).fol = formula538 := by kernel_rfl

/-- The row of `row406/`. -/
noncomputable abbrev «row406/».row : Row := row406

theorem «row406/».row_at : table.get 406 = some «row406/».row := by kernel_rfl

/-- The nomm of `row406/`, as the dump has it. -/
noncomputable def «row406/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 540).fol) (some (Prod.mk (bellAt store table 540) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 406).fol) (some (Prod.mk (bellAt store table 406) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 406).fol) (some (Prod.mk (bellAt store table 406) (Prod.mk none Sock.dunno))))))

theorem «row406/».nomm_eq : nommOf store table «row406/».row.c = «row406/».nomm := by kernel_rfl

/-- **The first fact of `row406/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row406/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row406/».row.k x) :
    minkR lib gul t x (store.env «row406/».row.f) = nommG lib gul t x «row406/».nomm :=
  «row406/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row406/».row_at row406_checked gul t hx

/-- the formula of row 406: None -/
noncomputable def formula406 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell406_formula : (bellAt store table 406).fol = formula406 := by kernel_rfl

/-- the formula of row 540: s6/comp/$/to-straight/$/^3/$/^0/$ -/
noncomputable def formula540 : Noun := (C (A 6) x130)

@[link_gen] theorem bell540_formula : (bellAt store table 540).fol = formula540 := by kernel_rfl

/-- The row of `row408/`. -/
noncomputable abbrev «row408/».row : Row := row408

theorem «row408/».row_at : table.get 408 = some «row408/».row := by kernel_rfl

/-- The nomm of `row408/`, as the dump has it. -/
noncomputable def «row408/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row408/».nomm_eq : nommOf store table «row408/».row.c = «row408/».nomm := by kernel_rfl

/-- **The first fact of `row408/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row408/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row408/».row.k x) :
    minkR lib gul t x (store.env «row408/».row.f) = nommG lib gul t x «row408/».nomm :=
  «row408/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row408/».row_at row408_checked gul t hx

/-- the formula of row 408: None -/
noncomputable def formula408 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell408_formula : (bellAt store table 408).fol = formula408 := by kernel_rfl

/-- The row of `row409/`. -/
noncomputable abbrev «row409/».row : Row := row409

theorem «row409/».row_at : table.get 409 = some «row409/».row := by kernel_rfl

/-- The nomm of `row409/`, as the dump has it. -/
noncomputable def «row409/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4072) (Nomm.n0 4076)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 409).fol) (some (Prod.mk (bellAt store table 409) (Prod.mk none Sock.dunno))))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 409).fol) (some (Prod.mk (bellAt store table 409) (Prod.mk none Sock.dunno))))) (Nomm.n0 507)))))

theorem «row409/».nomm_eq : nommOf store table «row409/».row.c = «row409/».nomm := by kernel_rfl

/-- **The first fact of `row409/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row409/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row409/».row.k x) :
    minkR lib gul t x (store.env «row409/».row.f) = nommG lib gul t x «row409/».nomm :=
  «row409/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row409/».row_at row409_checked gul t hx

/-- The row of `row410/`. -/
noncomputable abbrev «row410/».row : Row := row410

theorem «row410/».row_at : table.get 410 = some «row410/».row := by kernel_rfl

/-- The nomm of `row410/`, as the dump has it. -/
noncomputable def «row410/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 242).fol) (some (Prod.mk (bellAt store table 242) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 242).fol) (some (Prod.mk (bellAt store table 242) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row410/».nomm_eq : nommOf store table «row410/».row.c = «row410/».nomm := by kernel_rfl

/-- **The first fact of `row410/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row410/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row410/».row.k x) :
    minkR lib gul t x (store.env «row410/».row.f) = nommG lib gul t x «row410/».nomm :=
  «row410/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row410/».row_at row410_checked gul t hx

/-- the formula of row 242: s10/ca/all/$ -/
noncomputable def formula242 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell242_formula : (bellAt store table 242).fol = formula242 := by kernel_rfl

/-- the formula of row 410: None -/
noncomputable def formula410 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell410_formula : (bellAt store table 410).fol = formula410 := by kernel_rfl

/-- The row of `row419/`. -/
noncomputable abbrev «row419/».row : Row := row419

theorem «row419/».row_at : table.get 419 = some «row419/».row := by kernel_rfl

/-- The nomm of `row419/`, as the dump has it. -/
noncomputable def «row419/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0)))))))))))))))))))))

theorem «row419/».nomm_eq : nommOf store table «row419/».row.c = «row419/».nomm := by kernel_rfl

/-- **The first fact of `row419/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row419/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row419/».row.k x) :
    minkR lib gul t x (store.env «row419/».row.f) = nommG lib gul t x «row419/».nomm :=
  «row419/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row419/».row_at row419_checked gul t hx

/-- the formula of row 419: None -/
noncomputable def formula419 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell419_formula : (bellAt store table 419).fol = formula419 := by kernel_rfl

/-- The row of `row422/`. -/
noncomputable abbrev «row422/».row : Row := row422

theorem «row422/».row_at : table.get 422 = some «row422/».row := by kernel_rfl

/-- The nomm of `row422/`, as the dump has it. -/
noncomputable def «row422/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row422/».nomm_eq : nommOf store table «row422/».row.c = «row422/».nomm := by kernel_rfl

/-- **The first fact of `row422/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row422/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row422/».row.k x) :
    minkR lib gul t x (store.env «row422/».row.f) = nommG lib gul t x «row422/».nomm :=
  «row422/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row422/».row_at row422_checked gul t hx

/-- the formula of row 422: None -/
noncomputable def formula422 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell422_formula : (bellAt store table 422).fol = formula422 := by kernel_rfl

/-- The row of `row431/`. -/
noncomputable abbrev «row431/».row : Row := row431

theorem «row431/».row_at : table.get 431 = some «row431/».row := by kernel_rfl

/-- The nomm of `row431/`, as the dump has it. -/
noncomputable def «row431/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 558).fol) (some (Prod.mk (bellAt store table 558) (Prod.mk none Sock.dunno)))))))

theorem «row431/».nomm_eq : nommOf store table «row431/».row.c = «row431/».nomm := by kernel_rfl

/-- **The first fact of `row431/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row431/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row431/».row.k x) :
    minkR lib gul t x (store.env «row431/».row.f) = nommG lib gul t x «row431/».nomm :=
  «row431/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row431/».row_at row431_checked gul t hx

/-- the formula of row 431: None -/
noncomputable def formula431 : Noun := Pill.in.run.battery

@[link_gen] theorem bell431_formula : (bellAt store table 431).fol = formula431 := by kernel_rfl

/-- the formula of row 558: None -/
noncomputable def formula558 : Noun := Pill.in.run.loop

@[link_gen] theorem bell558_formula : (bellAt store table 558).fol = formula558 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
