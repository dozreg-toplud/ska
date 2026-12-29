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
noncomputable def «row384/».nomm : Nomm := (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) x265))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 526).fol) (some (Prod.mk (bellAt store table 526) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))

theorem «row384/».nomm_eq : nommOf store table «row384/».row.c = «row384/».nomm := by kernel_rfl

/-- **The first fact of `row384/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row384/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row384/».row.k x) :
    minkR lib gul t x (store.env «row384/».row.f) = nommG lib gul t x «row384/».nomm :=
  «row384/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row384/».row_at row384_checked gul t hx

/-- the formula of row 526: None -/
noncomputable def formula526 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) x265))

@[link_gen] theorem bell526_formula : (bellAt store table 526).fol = formula526 := by kernel_rfl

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
noncomputable def «row387/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n217)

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
noncomputable def «row389/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 508).fol) (some (Prod.mk (bellAt store table 508) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a))) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 507).fol) (some (Prod.mk (bellAt store table 507) (Prod.mk none Sock.dunno))))))

theorem «row389/».nomm_eq : nommOf store table «row389/».row.c = «row389/».nomm := by kernel_rfl

/-- **The first fact of `row389/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row389/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row389/».row.k x) :
    minkR lib gul t x (store.env «row389/».row.f) = nommG lib gul t x «row389/».nomm :=
  «row389/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row389/».row_at row389_checked gul t hx

/-- the formula of row 507: s13/mole/$ -/
noncomputable def formula507 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) Pill.nhaf95c33bf956)))))

@[link_gen] theorem bell507_formula : (bellAt store table 507).fol = formula507 := by kernel_rfl

/-- the formula of row 508: s13/mole -/
noncomputable def formula508 : Noun := (C (A 7) (C (C (A 9) (C (A 22526) (C (A 0) (A 1)))) (C (A 9) (C (A 22) (C (A 0) (A 1))))))

@[link_gen] theorem bell508_formula : (bellAt store table 508).fol = formula508 := by kernel_rfl

/-- The row of `row395/`. -/
noncomputable abbrev «row395/».row : Row := row395

theorem «row395/».row_at : table.get 395 = some «row395/».row := by kernel_rfl

/-- The nomm of `row395/`, as the dump has it. -/
noncomputable def «row395/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 533).fol) (some (Prod.mk (bellAt store table 533) (Prod.mk none Sock.dunno)))))))

theorem «row395/».nomm_eq : nommOf store table «row395/».row.c = «row395/».nomm := by kernel_rfl

/-- **The first fact of `row395/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row395/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row395/».row.k x) :
    minkR lib gul t x (store.env «row395/».row.f) = nommG lib gul t x «row395/».nomm :=
  «row395/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row395/».row_at row395_checked gul t hx

/-- the formula of row 395: None -/
noncomputable def formula395 : Noun := Pill.in.has.gate

@[link_gen] theorem bell395_formula : (bellAt store table 395).fol = formula395 := by kernel_rfl

/-- the formula of row 533: None -/
noncomputable def formula533 : Noun := Pill.in.has.loop

@[link_gen] theorem bell533_formula : (bellAt store table 533).fol = formula533 := by kernel_rfl

/-- The row of `row402/`. -/
noncomputable abbrev «row402/».row : Row := row402

theorem «row402/».row_at : table.get 402 = some «row402/».row := by kernel_rfl

/-- The nomm of `row402/`, as the dump has it. -/
noncomputable def «row402/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 537).fol) (some (Prod.mk (bellAt store table 537) (Prod.mk none Sock.dunno)))))))

theorem «row402/».nomm_eq : nommOf store table «row402/».row.c = «row402/».nomm := by kernel_rfl

/-- **The first fact of `row402/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row402/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row402/».row.k x) :
    minkR lib gul t x (store.env «row402/».row.f) = nommG lib gul t x «row402/».nomm :=
  «row402/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row402/».row_at row402_checked gul t hx

/-- the formula of row 402: None -/
noncomputable def formula402 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell402_formula : (bellAt store table 402).fol = formula402 := by kernel_rfl

/-- the formula of row 537: s15/by/apt -/
noncomputable def formula537 : Noun := Pill.by.apt.arm

@[link_gen] theorem bell537_formula : (bellAt store table 537).fol = formula537 := by kernel_rfl

/-- The row of `row403/`. -/
noncomputable abbrev «row403/».row : Row := row403

theorem «row403/».row_at : table.get 403 = some «row403/».row := by kernel_rfl

/-- The nomm of `row403/`, as the dump has it. -/
noncomputable def «row403/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row403/».nomm_eq : nommOf store table «row403/».row.c = «row403/».nomm := by kernel_rfl

/-- **The first fact of `row403/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row403/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row403/».row.k x) :
    minkR lib gul t x (store.env «row403/».row.f) = nommG lib gul t x «row403/».nomm :=
  «row403/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row403/».row_at row403_checked gul t hx

/-- the formula of row 403: None -/
noncomputable def formula403 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell403_formula : (bellAt store table 403).fol = formula403 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
