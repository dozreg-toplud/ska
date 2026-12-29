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

/-- The row of `row249/`. -/
noncomputable abbrev «row249/».row : Row := row249

theorem «row249/».row_at : table.get 249 = some «row249/».row := by kernel_rfl

/-- The nomm of `row249/`, as the dump has it. -/
noncomputable def «row249/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row249/».nomm_eq : nommOf store table «row249/».row.c = «row249/».nomm := by kernel_rfl

/-- **The first fact of `row249/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row249/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row249/».row.k x) :
    minkR lib gul t x (store.env «row249/».row.f) = nommG lib gul t x «row249/».nomm :=
  «row249/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row249/».row_at row249_checked gul t hx

/-- the formula of row 249: None -/
noncomputable def formula249 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell249_formula : (bellAt store table 249).fol = formula249 := by kernel_rfl

/-- The row of `row260/`. -/
noncomputable abbrev «row260/».row : Row := row260

theorem «row260/».row_at : table.get 260 = some «row260/».row := by kernel_rfl

/-- The nomm of `row260/`, as the dump has it. -/
noncomputable def «row260/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 429).fol) (some (Prod.mk (bellAt store table 429) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row260/».nomm_eq : nommOf store table «row260/».row.c = «row260/».nomm := by kernel_rfl

/-- **The first fact of `row260/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row260/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row260/».row.k x) :
    minkR lib gul t x (store.env «row260/».row.f) = nommG lib gul t x «row260/».nomm :=
  «row260/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row260/».row_at row260_checked gul t hx

/-- the formula of row 429: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula429 : Noun := (C (A 8) x632)

@[link_gen] theorem bell429_formula : (bellAt store table 429).fol = formula429 := by kernel_rfl

/-- The row of `row276/`. -/
noncomputable abbrev «row276/».row : Row := row276

theorem «row276/».row_at : table.get 276 = some «row276/».row := by kernel_rfl

/-- The nomm of `row276/`, as the dump has it. -/
noncomputable def «row276/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n180 n193)

theorem «row276/».nomm_eq : nommOf store table «row276/».row.c = «row276/».nomm := by kernel_rfl

/-- **The first fact of `row276/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row276/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row276/».row.k x) :
    minkR lib gul t x (store.env «row276/».row.f) = nommG lib gul t x «row276/».nomm :=
  «row276/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row276/».row_at row276_checked gul t hx

/-- the formula of row 143: s6/hinted/$ -/
noncomputable def formula143 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x642))

@[link_gen] theorem bell143_formula : (bellAt store table 143).fol = formula143 := by kernel_rfl

/-- the formula of row 276: None -/
noncomputable def formula276 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x640)))))))

@[link_gen] theorem bell276_formula : (bellAt store table 276).fol = formula276 := by kernel_rfl

/-- The row of `row281/`. -/
noncomputable abbrev «row281/».row : Row := row281

theorem «row281/».row_at : table.get 281 = some «row281/».row := by kernel_rfl

/-- The nomm of `row281/`, as the dump has it. -/
noncomputable def «row281/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row281/».nomm_eq : nommOf store table «row281/».row.c = «row281/».nomm := by kernel_rfl

/-- **The first fact of `row281/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row281/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row281/».row.k x) :
    minkR lib gul t x (store.env «row281/».row.f) = nommG lib gul t x «row281/».nomm :=
  «row281/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row281/».row_at row281_checked gul t hx

/-- the formula of row 281: None -/
noncomputable def formula281 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell281_formula : (bellAt store table 281).fol = formula281 := by kernel_rfl

/-- The row of `row289/`. -/
noncomputable abbrev «row289/».row : Row := row289

theorem «row289/».row_at : table.get 289 = some «row289/».row := by kernel_rfl

/-- The nomm of `row289/`, as the dump has it. -/
noncomputable def «row289/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 347).fol) (some (Prod.mk (bellAt store table 347) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 289).fol) (some (Prod.mk (bellAt store table 289) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 289).fol) (some (Prod.mk (bellAt store table 289) (Prod.mk none Sock.dunno))))))

theorem «row289/».nomm_eq : nommOf store table «row289/».row.c = «row289/».nomm := by kernel_rfl

/-- **The first fact of `row289/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row289/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row289/».row.k x) :
    minkR lib gul t x (store.env «row289/».row.f) = nommG lib gul t x «row289/».nomm :=
  «row289/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row289/».row_at row289_checked gul t hx

/-- the formula of row 289: None -/
noncomputable def formula289 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell289_formula : (bellAt store table 289).fol = formula289 := by kernel_rfl

/-- the formula of row 347: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula347 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x644))))))

@[link_gen] theorem bell347_formula : (bellAt store table 347).fol = formula347 := by kernel_rfl

/-- The row of `row290/`. -/
noncomputable abbrev «row290/».row : Row := row290

theorem «row290/».row_at : table.get 290 = some «row290/».row := by kernel_rfl

/-- The nomm of `row290/`, as the dump has it. -/
noncomputable def «row290/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 348).fol) (some (Prod.mk (bellAt store table 348) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 290).fol) (some (Prod.mk (bellAt store table 290) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 290).fol) (some (Prod.mk (bellAt store table 290) (Prod.mk none Sock.dunno))))))

theorem «row290/».nomm_eq : nommOf store table «row290/».row.c = «row290/».nomm := by kernel_rfl

/-- **The first fact of `row290/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row290/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row290/».row.k x) :
    minkR lib gul t x (store.env «row290/».row.f) = nommG lib gul t x «row290/».nomm :=
  «row290/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row290/».row_at row290_checked gul t hx

/-- the formula of row 290: None -/
noncomputable def formula290 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell290_formula : (bellAt store table 290).fol = formula290 := by kernel_rfl

/-- the formula of row 348: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula348 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x646))))))

@[link_gen] theorem bell348_formula : (bellAt store table 348).fol = formula348 := by kernel_rfl

/-- The row of `row291/`. -/
noncomputable abbrev «row291/».row : Row := row291

theorem «row291/».row_at : table.get 291 = some «row291/».row := by kernel_rfl

/-- The nomm of `row291/`, as the dump has it. -/
noncomputable def «row291/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 447).fol) (some (Prod.mk (bellAt store table 447) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 291).fol) (some (Prod.mk (bellAt store table 291) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 291).fol) (some (Prod.mk (bellAt store table 291) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 448).fol) (some (Prod.mk (bellAt store table 448) (Prod.mk none Sock.dunno)))))))) (store.env 29677))))

theorem «row291/».nomm_eq : nommOf store table «row291/».row.c = «row291/».nomm := by kernel_rfl

/-- **The first fact of `row291/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row291/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row291/».row.k x) :
    minkR lib gul t x (store.env «row291/».row.f) = nommG lib gul t x «row291/».nomm :=
  «row291/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row291/».row_at row291_checked gul t hx

/-- the formula of row 291: None -/
noncomputable def formula291 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell291_formula : (bellAt store table 291).fol = formula291 := by kernel_rfl

/-- the formula of row 447: None -/
noncomputable def formula447 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell447_formula : (bellAt store table 447).fol = formula447 := by kernel_rfl

/-- the formula of row 448: None -/
noncomputable def formula448 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell448_formula : (bellAt store table 448).fol = formula448 := by kernel_rfl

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

/-- the formula of row 204: s6/need-to-ordered/$ -/
noncomputable def formula204 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x648)))))

@[link_gen] theorem bell204_formula : (bellAt store table 204).fol = formula204 := by kernel_rfl

/-- the formula of row 314: None -/
noncomputable def formula314 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x648)))

@[link_gen] theorem bell314_formula : (bellAt store table 314).fol = formula314 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
