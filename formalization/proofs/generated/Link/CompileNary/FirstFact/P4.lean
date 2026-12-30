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

/-- The row of `row384/`. -/
noncomputable abbrev «row384/».row : Row := row384

theorem «row384/».row_at : table.get 384 = some «row384/».row := by kernel_rfl

/-- The nomm of `row384/`, as the dump has it. -/
noncomputable def «row384/».nomm : Nomm := (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) x265))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 527).fol) (some (Prod.mk (bellAt store table 527) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))

theorem «row384/».nomm_eq : nommOf store table «row384/».row.c = «row384/».nomm := by kernel_rfl

/-- **The first fact of `row384/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row384/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row384/».row.k x) :
    minkR lib gul t x (store.env «row384/».row.f) = nommG lib gul t x «row384/».nomm :=
  «row384/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row384/».row_at row384_checked gul t hx

/-- the formula of row 527: None -/
noncomputable def formula527 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) x265))

@[link_gen] theorem bell527_formula : (bellAt store table 527).fol = formula527 := by kernel_rfl

/-- The row of `row385/`. -/
noncomputable abbrev «row385/».row : Row := row385

theorem «row385/».row_at : table.get 385 = some «row385/».row := by kernel_rfl

/-- The nomm of `row385/`, as the dump has it. -/
noncomputable def «row385/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 385).fol) (some (Prod.mk (bellAt store table 385) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 385).fol) (some (Prod.mk (bellAt store table 385) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row385/».nomm_eq : nommOf store table «row385/».row.c = «row385/».nomm := by kernel_rfl

/-- **The first fact of `row385/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row385/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row385/».row.k x) :
    minkR lib gul t x (store.env «row385/».row.f) = nommG lib gul t x «row385/».nomm :=
  «row385/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row385/».row_at row385_checked gul t hx

/-- The row of `row386/`. -/
noncomputable abbrev «row386/».row : Row := row386

theorem «row386/».row_at : table.get 386 = some «row386/».row := by kernel_rfl

/-- The nomm of `row386/`, as the dump has it. -/
noncomputable def «row386/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2036) (Nomm.n0 2038)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 386).fol) (some (Prod.mk (bellAt store table 386) (Prod.mk none Sock.dunno))))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 386).fol) (some (Prod.mk (bellAt store table 386) (Prod.mk none Sock.dunno))))) (Nomm.n0 507)))))

theorem «row386/».nomm_eq : nommOf store table «row386/».row.c = «row386/».nomm := by kernel_rfl

/-- **The first fact of `row386/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row386/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row386/».row.k x) :
    minkR lib gul t x (store.env «row386/».row.f) = nommG lib gul t x «row386/».nomm :=
  «row386/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row386/».row_at row386_checked gul t hx

/-- The row of `row387/`. -/
noncomputable abbrev «row387/».row : Row := row387

theorem «row387/».row_at : table.get 387 = some «row387/».row := by kernel_rfl

/-- The nomm of `row387/`, as the dump has it. -/
noncomputable def «row387/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n225)

theorem «row387/».nomm_eq : nommOf store table «row387/».row.c = «row387/».nomm := by kernel_rfl

/-- **The first fact of `row387/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row387/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row387/».row.k x) :
    minkR lib gul t x (store.env «row387/».row.f) = nommG lib gul t x «row387/».nomm :=
  «row387/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row387/».row_at row387_checked gul t hx

/-- the formula of row 387: None -/
noncomputable def formula387 : Noun := Pill.in.put.loop

@[link_gen] theorem bell387_formula : (bellAt store table 387).fol = formula387 := by kernel_rfl

/-- The row of `row389/`. -/
noncomputable abbrev «row389/».row : Row := row389

theorem «row389/».row_at : table.get 389 = some «row389/».row := by kernel_rfl

/-- The nomm of `row389/`, as the dump has it. -/
noncomputable def «row389/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 509).fol) (some (Prod.mk (bellAt store table 509) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a))) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 508).fol) (some (Prod.mk (bellAt store table 508) (Prod.mk none Sock.dunno))))))

theorem «row389/».nomm_eq : nommOf store table «row389/».row.c = «row389/».nomm := by kernel_rfl

/-- **The first fact of `row389/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row389/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row389/».row.k x) :
    minkR lib gul t x (store.env «row389/».row.f) = nommG lib gul t x «row389/».nomm :=
  «row389/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row389/».row_at row389_checked gul t hx

/-- the formula of row 508: s13/mole/$ -/
noncomputable def formula508 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) Pill.nhaf95c33bf956)))))

@[link_gen] theorem bell508_formula : (bellAt store table 508).fol = formula508 := by kernel_rfl

/-- the formula of row 509: s13/mole -/
noncomputable def formula509 : Noun := (C (A 7) (C (C (A 9) (C (A 22526) (C (A 0) (A 1)))) (C (A 9) (C (A 22) (C (A 0) (A 1))))))

@[link_gen] theorem bell509_formula : (bellAt store table 509).fol = formula509 := by kernel_rfl

/-- The row of `row395/`. -/
noncomputable abbrev «row395/».row : Row := row395

theorem «row395/».row_at : table.get 395 = some «row395/».row := by kernel_rfl

/-- The nomm of `row395/`, as the dump has it. -/
noncomputable def «row395/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 534).fol) (some (Prod.mk (bellAt store table 534) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 395).fol) (some (Prod.mk (bellAt store table 395) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 395).fol) (some (Prod.mk (bellAt store table 395) (Prod.mk none Sock.dunno))))))

theorem «row395/».nomm_eq : nommOf store table «row395/».row.c = «row395/».nomm := by kernel_rfl

/-- **The first fact of `row395/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row395/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row395/».row.k x) :
    minkR lib gul t x (store.env «row395/».row.f) = nommG lib gul t x «row395/».nomm :=
  «row395/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row395/».row_at row395_checked gul t hx

/-- the formula of row 395: None -/
noncomputable def formula395 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell395_formula : (bellAt store table 395).fol = formula395 := by kernel_rfl

/-- the formula of row 534: s6/comp/$/to-straight/$/^3/$/^0/$ -/
noncomputable def formula534 : Noun := (C (A 6) x130)

@[link_gen] theorem bell534_formula : (bellAt store table 534).fol = formula534 := by kernel_rfl

/-- The row of `row396/`. -/
noncomputable abbrev «row396/».row : Row := row396

theorem «row396/».row_at : table.get 396 = some «row396/».row := by kernel_rfl

/-- The nomm of `row396/`, as the dump has it. -/
noncomputable def «row396/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 535).fol) (some (Prod.mk (bellAt store table 535) (Prod.mk none Sock.dunno)))))))

theorem «row396/».nomm_eq : nommOf store table «row396/».row.c = «row396/».nomm := by kernel_rfl

/-- **The first fact of `row396/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row396/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row396/».row.k x) :
    minkR lib gul t x (store.env «row396/».row.f) = nommG lib gul t x «row396/».nomm :=
  «row396/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row396/».row_at row396_checked gul t hx

/-- the formula of row 396: None -/
noncomputable def formula396 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell396_formula : (bellAt store table 396).fol = formula396 := by kernel_rfl

/-- the formula of row 535: s15/by/apt -/
noncomputable def formula535 : Noun := Pill.by.apt.arm

@[link_gen] theorem bell535_formula : (bellAt store table 535).fol = formula535 := by kernel_rfl

/-- The row of `row397/`. -/
noncomputable abbrev «row397/».row : Row := row397

theorem «row397/».row_at : table.get 397 = some «row397/».row := by kernel_rfl

/-- The nomm of `row397/`, as the dump has it. -/
noncomputable def «row397/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row397/».nomm_eq : nommOf store table «row397/».row.c = «row397/».nomm := by kernel_rfl

/-- **The first fact of `row397/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row397/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row397/».row.k x) :
    minkR lib gul t x (store.env «row397/».row.f) = nommG lib gul t x «row397/».nomm :=
  «row397/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row397/».row_at row397_checked gul t hx

/-- the formula of row 397: None -/
noncomputable def formula397 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell397_formula : (bellAt store table 397).fol = formula397 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
