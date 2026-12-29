import proofs.generated.Link.Workers.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s3/compiled-mono/$+ s3/compiled-nary/$+ s3/workers/$+ s3/workers/$/^0/$+ s3/workers/$/^0/$/^0/$+ s3/workers/$/^0/$/^1/$+ s6/compile-body/$+ s6/compile-body/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Workers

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
noncomputable def «row260/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 429).fol) (some (Prod.mk (bellAt store table 429) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 260).fol) (some (Prod.mk (bellAt store table 260) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row260/».nomm_eq : nommOf store table «row260/».row.c = «row260/».nomm := by kernel_rfl

/-- **The first fact of `row260/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row260/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row260/».row.k x) :
    minkR lib gul t x (store.env «row260/».row.f) = nommG lib gul t x «row260/».nomm :=
  «row260/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row260/».row_at row260_checked gul t hx

/-- the formula of row 429: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula429 : Noun := (C (A 8) x632)

@[link_gen] theorem bell429_formula : (bellAt store table 429).fol = formula429 := by kernel_rfl

/-- The row of `row268/`. -/
noncomputable abbrev «row268/».row : Row := row268

theorem «row268/».row_at : table.get 268 = some «row268/».row := by kernel_rfl

/-- The nomm of `row268/`, as the dump has it. -/
noncomputable def «row268/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n180 n193)

theorem «row268/».nomm_eq : nommOf store table «row268/».row.c = «row268/».nomm := by kernel_rfl

/-- **The first fact of `row268/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row268/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row268/».row.k x) :
    minkR lib gul t x (store.env «row268/».row.f) = nommG lib gul t x «row268/».nomm :=
  «row268/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row268/».row_at row268_checked gul t hx

/-- the formula of row 128: s6/hinted/$ -/
noncomputable def formula128 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x642))

@[link_gen] theorem bell128_formula : (bellAt store table 128).fol = formula128 := by kernel_rfl

/-- the formula of row 268: None -/
noncomputable def formula268 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x640)))))))

@[link_gen] theorem bell268_formula : (bellAt store table 268).fol = formula268 := by kernel_rfl

/-- The row of `row292/`. -/
noncomputable abbrev «row292/».row : Row := row292

theorem «row292/».row_at : table.get 292 = some «row292/».row := by kernel_rfl

/-- The nomm of `row292/`, as the dump has it. -/
noncomputable def «row292/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row292/».nomm_eq : nommOf store table «row292/».row.c = «row292/».nomm := by kernel_rfl

/-- **The first fact of `row292/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row292/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row292/».row.k x) :
    minkR lib gul t x (store.env «row292/».row.f) = nommG lib gul t x «row292/».nomm :=
  «row292/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row292/».row_at row292_checked gul t hx

/-- the formula of row 292: None -/
noncomputable def formula292 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell292_formula : (bellAt store table 292).fol = formula292 := by kernel_rfl

/-- The row of `row305/`. -/
noncomputable abbrev «row305/».row : Row := row305

theorem «row305/».row_at : table.get 305 = some «row305/».row := by kernel_rfl

/-- The nomm of `row305/`, as the dump has it. -/
noncomputable def «row305/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 350).fol) (some (Prod.mk (bellAt store table 350) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 305).fol) (some (Prod.mk (bellAt store table 305) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 305).fol) (some (Prod.mk (bellAt store table 305) (Prod.mk none Sock.dunno))))))

theorem «row305/».nomm_eq : nommOf store table «row305/».row.c = «row305/».nomm := by kernel_rfl

/-- **The first fact of `row305/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row305/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row305/».row.k x) :
    minkR lib gul t x (store.env «row305/».row.f) = nommG lib gul t x «row305/».nomm :=
  «row305/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row305/».row_at row305_checked gul t hx

/-- the formula of row 305: None -/
noncomputable def formula305 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell305_formula : (bellAt store table 305).fol = formula305 := by kernel_rfl

/-- the formula of row 350: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula350 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x644))))))

@[link_gen] theorem bell350_formula : (bellAt store table 350).fol = formula350 := by kernel_rfl

/-- The row of `row306/`. -/
noncomputable abbrev «row306/».row : Row := row306

theorem «row306/».row_at : table.get 306 = some «row306/».row := by kernel_rfl

/-- The nomm of `row306/`, as the dump has it. -/
noncomputable def «row306/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 351).fol) (some (Prod.mk (bellAt store table 351) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 306).fol) (some (Prod.mk (bellAt store table 306) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 306).fol) (some (Prod.mk (bellAt store table 306) (Prod.mk none Sock.dunno))))))

theorem «row306/».nomm_eq : nommOf store table «row306/».row.c = «row306/».nomm := by kernel_rfl

/-- **The first fact of `row306/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row306/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row306/».row.k x) :
    minkR lib gul t x (store.env «row306/».row.f) = nommG lib gul t x «row306/».nomm :=
  «row306/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row306/».row_at row306_checked gul t hx

/-- the formula of row 306: None -/
noncomputable def formula306 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell306_formula : (bellAt store table 306).fol = formula306 := by kernel_rfl

/-- the formula of row 351: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula351 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x646))))))

@[link_gen] theorem bell351_formula : (bellAt store table 351).fol = formula351 := by kernel_rfl

/-- The row of `row307/`. -/
noncomputable abbrev «row307/».row : Row := row307

theorem «row307/».row_at : table.get 307 = some «row307/».row := by kernel_rfl

/-- The nomm of `row307/`, as the dump has it. -/
noncomputable def «row307/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 452).fol) (some (Prod.mk (bellAt store table 452) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 307).fol) (some (Prod.mk (bellAt store table 307) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 307).fol) (some (Prod.mk (bellAt store table 307) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 453).fol) (some (Prod.mk (bellAt store table 453) (Prod.mk none Sock.dunno)))))))) (store.env 29678))))

theorem «row307/».nomm_eq : nommOf store table «row307/».row.c = «row307/».nomm := by kernel_rfl

/-- **The first fact of `row307/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row307/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row307/».row.k x) :
    minkR lib gul t x (store.env «row307/».row.f) = nommG lib gul t x «row307/».nomm :=
  «row307/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row307/».row_at row307_checked gul t hx

/-- the formula of row 307: None -/
noncomputable def formula307 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell307_formula : (bellAt store table 307).fol = formula307 := by kernel_rfl

/-- the formula of row 452: None -/
noncomputable def formula452 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x280)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell452_formula : (bellAt store table 452).fol = formula452 := by kernel_rfl

/-- the formula of row 453: None -/
noncomputable def formula453 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell453_formula : (bellAt store table 453).fol = formula453 := by kernel_rfl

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

/-- the formula of row 202: s6/need-to-ordered/$ -/
noncomputable def formula202 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x648)))))

@[link_gen] theorem bell202_formula : (bellAt store table 202).fol = formula202 := by kernel_rfl

/-- the formula of row 314: None -/
noncomputable def formula314 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x648)))

@[link_gen] theorem bell314_formula : (bellAt store table 314).fol = formula314 := by kernel_rfl

end Gen.Workers
end Link
end Formalization
