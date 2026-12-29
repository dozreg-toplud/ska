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

/-- The row of `row435/`. -/
noncomputable abbrev «row435/».row : Row := row435

theorem «row435/».row_at : table.get 435 = some «row435/».row := by kernel_rfl

/-- The nomm of `row435/`, as the dump has it. -/
noncomputable def «row435/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 555).fol) (some (Prod.mk (bellAt store table 555) (Prod.mk none Sock.dunno)))))))

theorem «row435/».nomm_eq : nommOf store table «row435/».row.c = «row435/».nomm := by kernel_rfl

/-- **The first fact of `row435/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row435/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row435/».row.k x) :
    minkR lib gul t x (store.env «row435/».row.f) = nommG lib gul t x «row435/».nomm :=
  «row435/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row435/».row_at row435_checked gul t hx

/-- the formula of row 435: None -/
noncomputable def formula435 : Noun := Pill.in.run.battery

@[link_gen] theorem bell435_formula : (bellAt store table 435).fol = formula435 := by kernel_rfl

/-- the formula of row 555: None -/
noncomputable def formula555 : Noun := Pill.in.run.loop

@[link_gen] theorem bell555_formula : (bellAt store table 555).fol = formula555 := by kernel_rfl

/-- The row of `row445/`. -/
noncomputable abbrev «row445/».row : Row := row445

theorem «row445/».row_at : table.get 445 = some «row445/».row := by kernel_rfl

/-- The nomm of `row445/`, as the dump has it. -/
noncomputable def «row445/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row445/».nomm_eq : nommOf store table «row445/».row.c = «row445/».nomm := by kernel_rfl

/-- **The first fact of `row445/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row445/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row445/».row.k x) :
    minkR lib gul t x (store.env «row445/».row.f) = nommG lib gul t x «row445/».nomm :=
  «row445/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row445/».row_at row445_checked gul t hx

/-- the formula of row 300: s6/uni-need-ord/$ -/
noncomputable def formula300 : Noun := (C (A 6) x666)

@[link_gen] theorem bell300_formula : (bellAt store table 300).fol = formula300 := by kernel_rfl

/-- the formula of row 445: None -/
noncomputable def formula445 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x659)))

@[link_gen] theorem bell445_formula : (bellAt store table 445).fol = formula445 := by kernel_rfl

/-- The row of `row446/`. -/
noncomputable abbrev «row446/».row : Row := row446

theorem «row446/».row_at : table.get 446 = some «row446/».row := by kernel_rfl

/-- The nomm of `row446/`, as the dump has it. -/
noncomputable def «row446/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row446/».nomm_eq : nommOf store table «row446/».row.c = «row446/».nomm := by kernel_rfl

/-- **The first fact of `row446/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row446/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row446/».row.k x) :
    minkR lib gul t x (store.env «row446/».row.f) = nommG lib gul t x «row446/».nomm :=
  «row446/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row446/».row_at row446_checked gul t hx

/-- the formula of row 446: None -/
noncomputable def formula446 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell446_formula : (bellAt store table 446).fol = formula446 := by kernel_rfl

/-- The row of `row447/`. -/
noncomputable abbrev «row447/».row : Row := row447

theorem «row447/».row_at : table.get 447 = some «row447/».row := by kernel_rfl

/-- The nomm of `row447/`, as the dump has it. -/
noncomputable def «row447/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno)))))))

theorem «row447/».nomm_eq : nommOf store table «row447/».row.c = «row447/».nomm := by kernel_rfl

/-- **The first fact of `row447/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row447/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row447/».row.k x) :
    minkR lib gul t x (store.env «row447/».row.f) = nommG lib gul t x «row447/».nomm :=
  «row447/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row447/».row_at row447_checked gul t hx

/-- the formula of row 447: None -/
noncomputable def formula447 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell447_formula : (bellAt store table 447).fol = formula447 := by kernel_rfl

/-- The row of `row448/`. -/
noncomputable abbrev «row448/».row : Row := row448

theorem «row448/».row_at : table.get 448 = some «row448/».row := by kernel_rfl

/-- The nomm of `row448/`, as the dump has it. -/
noncomputable def «row448/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row448/».nomm_eq : nommOf store table «row448/».row.c = «row448/».nomm := by kernel_rfl

/-- **The first fact of `row448/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row448/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row448/».row.k x) :
    minkR lib gul t x (store.env «row448/».row.f) = nommG lib gul t x «row448/».nomm :=
  «row448/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row448/».row_at row448_checked gul t hx

/-- the formula of row 448: None -/
noncomputable def formula448 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell448_formula : (bellAt store table 448).fol = formula448 := by kernel_rfl

/-- The row of `row452/`. -/
noncomputable abbrev «row452/».row : Row := row452

theorem «row452/».row_at : table.get 452 = some «row452/».row := by kernel_rfl

/-- The nomm of `row452/`, as the dump has it. -/
noncomputable def «row452/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x280)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 571).fol) (some (Prod.mk (bellAt store table 571) (Prod.mk none Sock.dunno))))))

theorem «row452/».nomm_eq : nommOf store table «row452/».row.c = «row452/».nomm := by kernel_rfl

/-- **The first fact of `row452/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row452/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row452/».row.k x) :
    minkR lib gul t x (store.env «row452/».row.f) = nommG lib gul t x «row452/».nomm :=
  «row452/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row452/».row_at row452_checked gul t hx

/-- the formula of row 571: None -/
noncomputable def formula571 : Noun := (C (A 6) x280)

@[link_gen] theorem bell571_formula : (bellAt store table 571).fol = formula571 := by kernel_rfl

/-- The row of `row453/`. -/
noncomputable abbrev «row453/».row : Row := row453

theorem «row453/».row_at : table.get 453 = some «row453/».row := by kernel_rfl

/-- The nomm of `row453/`, as the dump has it. -/
noncomputable def «row453/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 56)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 453).fol) (some (Prod.mk (bellAt store table 453) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 453).fol) (some (Prod.mk (bellAt store table 453) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row453/».nomm_eq : nommOf store table «row453/».row.c = «row453/».nomm := by kernel_rfl

/-- **The first fact of `row453/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row453/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row453/».row.k x) :
    minkR lib gul t x (store.env «row453/».row.f) = nommG lib gul t x «row453/».nomm :=
  «row453/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row453/».row_at row453_checked gul t hx

/-- The row of `row459/`. -/
noncomputable abbrev «row459/».row : Row := row459

theorem «row459/».row_at : table.get 459 = some «row459/».row := by kernel_rfl

/-- The nomm of `row459/`, as the dump has it. -/
noncomputable def «row459/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 459).fol) (some (Prod.mk (bellAt store table 459) (Prod.mk none Sock.dunno))))))

theorem «row459/».nomm_eq : nommOf store table «row459/».row.c = «row459/».nomm := by kernel_rfl

/-- **The first fact of `row459/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row459/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row459/».row.k x) :
    minkR lib gul t x (store.env «row459/».row.f) = nommG lib gul t x «row459/».nomm :=
  «row459/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row459/».row_at row459_checked gul t hx

/-- the formula of row 459: None -/
noncomputable def formula459 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell459_formula : (bellAt store table 459).fol = formula459 := by kernel_rfl

end Gen.Workers
end Link
end Formalization
