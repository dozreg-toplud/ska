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

/-- The row of `row437/`. -/
noncomputable abbrev «row437/».row : Row := row437

theorem «row437/».row_at : table.get 437 = some «row437/».row := by kernel_rfl

/-- The nomm of `row437/`, as the dump has it. -/
noncomputable def «row437/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 563).fol) (some (Prod.mk (bellAt store table 563) (Prod.mk none Sock.dunno)))))))

theorem «row437/».nomm_eq : nommOf store table «row437/».row.c = «row437/».nomm := by kernel_rfl

/-- **The first fact of `row437/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row437/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row437/».row.k x) :
    minkR lib gul t x (store.env «row437/».row.f) = nommG lib gul t x «row437/».nomm :=
  «row437/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row437/».row_at row437_checked gul t hx

/-- the formula of row 437: None -/
noncomputable def formula437 : Noun := Pill.in.run.battery

@[link_gen] theorem bell437_formula : (bellAt store table 437).fol = formula437 := by kernel_rfl

/-- the formula of row 563: None -/
noncomputable def formula563 : Noun := Pill.in.run.loop

@[link_gen] theorem bell563_formula : (bellAt store table 563).fol = formula563 := by kernel_rfl

/-- The row of `row442/`. -/
noncomputable abbrev «row442/».row : Row := row442

theorem «row442/».row_at : table.get 442 = some «row442/».row := by kernel_rfl

/-- The nomm of `row442/`, as the dump has it. -/
noncomputable def «row442/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row442/».nomm_eq : nommOf store table «row442/».row.c = «row442/».nomm := by kernel_rfl

/-- **The first fact of `row442/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row442/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row442/».row.k x) :
    minkR lib gul t x (store.env «row442/».row.f) = nommG lib gul t x «row442/».nomm :=
  «row442/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row442/».row_at row442_checked gul t hx

/-- the formula of row 284: s6/uni-need-ord/$ -/
noncomputable def formula284 : Noun := (C (A 6) x666)

@[link_gen] theorem bell284_formula : (bellAt store table 284).fol = formula284 := by kernel_rfl

/-- the formula of row 442: None -/
noncomputable def formula442 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell442_formula : (bellAt store table 442).fol = formula442 := by kernel_rfl

/-- The row of `row443/`. -/
noncomputable abbrev «row443/».row : Row := row443

theorem «row443/».row_at : table.get 443 = some «row443/».row := by kernel_rfl

/-- The nomm of `row443/`, as the dump has it. -/
noncomputable def «row443/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row443/».nomm_eq : nommOf store table «row443/».row.c = «row443/».nomm := by kernel_rfl

/-- **The first fact of `row443/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row443/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row443/».row.k x) :
    minkR lib gul t x (store.env «row443/».row.f) = nommG lib gul t x «row443/».nomm :=
  «row443/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row443/».row_at row443_checked gul t hx

/-- the formula of row 443: None -/
noncomputable def formula443 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x659)))

@[link_gen] theorem bell443_formula : (bellAt store table 443).fol = formula443 := by kernel_rfl

/-- The row of `row444/`. -/
noncomputable abbrev «row444/».row : Row := row444

theorem «row444/».row_at : table.get 444 = some «row444/».row := by kernel_rfl

/-- The nomm of `row444/`, as the dump has it. -/
noncomputable def «row444/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row444/».nomm_eq : nommOf store table «row444/».row.c = «row444/».nomm := by kernel_rfl

/-- **The first fact of `row444/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row444/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row444/».row.k x) :
    minkR lib gul t x (store.env «row444/».row.f) = nommG lib gul t x «row444/».nomm :=
  «row444/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row444/».row_at row444_checked gul t hx

/-- the formula of row 444: None -/
noncomputable def formula444 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell444_formula : (bellAt store table 444).fol = formula444 := by kernel_rfl

/-- The row of `row445/`. -/
noncomputable abbrev «row445/».row : Row := row445

theorem «row445/».row_at : table.get 445 = some «row445/».row := by kernel_rfl

/-- The nomm of `row445/`, as the dump has it. -/
noncomputable def «row445/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno)))))))

theorem «row445/».nomm_eq : nommOf store table «row445/».row.c = «row445/».nomm := by kernel_rfl

/-- **The first fact of `row445/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row445/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row445/».row.k x) :
    minkR lib gul t x (store.env «row445/».row.f) = nommG lib gul t x «row445/».nomm :=
  «row445/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row445/».row_at row445_checked gul t hx

/-- the formula of row 445: None -/
noncomputable def formula445 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell445_formula : (bellAt store table 445).fol = formula445 := by kernel_rfl

/-- The row of `row451/`. -/
noncomputable abbrev «row451/».row : Row := row451

theorem «row451/».row_at : table.get 451 = some «row451/».row := by kernel_rfl

/-- The nomm of `row451/`, as the dump has it. -/
noncomputable def «row451/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x280)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 571).fol) (some (Prod.mk (bellAt store table 571) (Prod.mk none Sock.dunno))))))

theorem «row451/».nomm_eq : nommOf store table «row451/».row.c = «row451/».nomm := by kernel_rfl

/-- **The first fact of `row451/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row451/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row451/».row.k x) :
    minkR lib gul t x (store.env «row451/».row.f) = nommG lib gul t x «row451/».nomm :=
  «row451/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row451/».row_at row451_checked gul t hx

/-- the formula of row 571: None -/
noncomputable def formula571 : Noun := (C (A 6) x280)

@[link_gen] theorem bell571_formula : (bellAt store table 571).fol = formula571 := by kernel_rfl

/-- The row of `row452/`. -/
noncomputable abbrev «row452/».row : Row := row452

theorem «row452/».row_at : table.get 452 = some «row452/».row := by kernel_rfl

/-- The nomm of `row452/`, as the dump has it. -/
noncomputable def «row452/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 56)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 452).fol) (some (Prod.mk (bellAt store table 452) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 452).fol) (some (Prod.mk (bellAt store table 452) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row452/».nomm_eq : nommOf store table «row452/».row.c = «row452/».nomm := by kernel_rfl

/-- **The first fact of `row452/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row452/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row452/».row.k x) :
    minkR lib gul t x (store.env «row452/».row.f) = nommG lib gul t x «row452/».nomm :=
  «row452/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row452/».row_at row452_checked gul t hx

/-- The row of `row460/`. -/
noncomputable abbrev «row460/».row : Row := row460

theorem «row460/».row_at : table.get 460 = some «row460/».row := by kernel_rfl

/-- The nomm of `row460/`, as the dump has it. -/
noncomputable def «row460/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 460).fol) (some (Prod.mk (bellAt store table 460) (Prod.mk none Sock.dunno))))))

theorem «row460/».nomm_eq : nommOf store table «row460/».row.c = «row460/».nomm := by kernel_rfl

/-- **The first fact of `row460/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row460/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row460/».row.k x) :
    minkR lib gul t x (store.env «row460/».row.f) = nommG lib gul t x «row460/».nomm :=
  «row460/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row460/».row_at row460_checked gul t hx

/-- the formula of row 460: None -/
noncomputable def formula460 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell460_formula : (bellAt store table 460).fol = formula460 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
