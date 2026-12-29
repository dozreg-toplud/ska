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

/-- The row of `row438/`. -/
noncomputable abbrev «row438/».row : Row := row438

theorem «row438/».row_at : table.get 438 = some «row438/».row := by kernel_rfl

/-- The nomm of `row438/`, as the dump has it. -/
noncomputable def «row438/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n228)

theorem «row438/».nomm_eq : nommOf store table «row438/».row.c = «row438/».nomm := by kernel_rfl

/-- **The first fact of `row438/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row438/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row438/».row.k x) :
    minkR lib gul t x (store.env «row438/».row.f) = nommG lib gul t x «row438/».nomm :=
  «row438/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row438/».row_at row438_checked gul t hx

/-- the formula of row 256: s16/dec/$ -/
noncomputable def formula256 : Noun := Pill.dec.battery

@[link_gen] theorem bell256_formula : (bellAt store table 256).fol = formula256 := by kernel_rfl

/-- the formula of row 279: s6/sound-far/$ -/
noncomputable def formula279 : Noun := (C (A 6) x657)

@[link_gen] theorem bell279_formula : (bellAt store table 279).fol = formula279 := by kernel_rfl

/-- the formula of row 438: None -/
noncomputable def formula438 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x656))))

@[link_gen] theorem bell438_formula : (bellAt store table 438).fol = formula438 := by kernel_rfl

/-- the formula of row 563: s6/need-ord-edit/$ -/
noncomputable def formula563 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x180))

@[link_gen] theorem bell563_formula : (bellAt store table 563).fol = formula563 := by kernel_rfl

/-- The row of `row443/`. -/
noncomputable abbrev «row443/».row : Row := row443

theorem «row443/».row_at : table.get 443 = some «row443/».row := by kernel_rfl

/-- The nomm of `row443/`, as the dump has it. -/
noncomputable def «row443/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno)))))))

theorem «row443/».nomm_eq : nommOf store table «row443/».row.c = «row443/».nomm := by kernel_rfl

/-- **The first fact of `row443/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row443/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row443/».row.k x) :
    minkR lib gul t x (store.env «row443/».row.f) = nommG lib gul t x «row443/».nomm :=
  «row443/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row443/».row_at row443_checked gul t hx

/-- the formula of row 288: s6/uni-need-ord/$ -/
noncomputable def formula288 : Noun := (C (A 6) x666)

@[link_gen] theorem bell288_formula : (bellAt store table 288).fol = formula288 := by kernel_rfl

/-- the formula of row 443: None -/
noncomputable def formula443 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell443_formula : (bellAt store table 443).fol = formula443 := by kernel_rfl

/-- The row of `row444/`. -/
noncomputable abbrev «row444/».row : Row := row444

theorem «row444/».row_at : table.get 444 = some «row444/».row := by kernel_rfl

/-- The nomm of `row444/`, as the dump has it. -/
noncomputable def «row444/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row444/».nomm_eq : nommOf store table «row444/».row.c = «row444/».nomm := by kernel_rfl

/-- **The first fact of `row444/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row444/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row444/».row.k x) :
    minkR lib gul t x (store.env «row444/».row.f) = nommG lib gul t x «row444/».nomm :=
  «row444/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row444/».row_at row444_checked gul t hx

/-- the formula of row 444: None -/
noncomputable def formula444 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell444_formula : (bellAt store table 444).fol = formula444 := by kernel_rfl

/-- The row of `row445/`. -/
noncomputable abbrev «row445/».row : Row := row445

theorem «row445/».row_at : table.get 445 = some «row445/».row := by kernel_rfl

/-- The nomm of `row445/`, as the dump has it. -/
noncomputable def «row445/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row445/».nomm_eq : nommOf store table «row445/».row.c = «row445/».nomm := by kernel_rfl

/-- **The first fact of `row445/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row445/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row445/».row.k x) :
    minkR lib gul t x (store.env «row445/».row.f) = nommG lib gul t x «row445/».nomm :=
  «row445/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row445/».row_at row445_checked gul t hx

/-- the formula of row 445: None -/
noncomputable def formula445 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x659)))

@[link_gen] theorem bell445_formula : (bellAt store table 445).fol = formula445 := by kernel_rfl

/-- The row of `row446/`. -/
noncomputable abbrev «row446/».row : Row := row446

theorem «row446/».row_at : table.get 446 = some «row446/».row := by kernel_rfl

/-- The nomm of `row446/`, as the dump has it. -/
noncomputable def «row446/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 288).fol) (some (Prod.mk (bellAt store table 288) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row446/».nomm_eq : nommOf store table «row446/».row.c = «row446/».nomm := by kernel_rfl

/-- **The first fact of `row446/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row446/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row446/».row.k x) :
    minkR lib gul t x (store.env «row446/».row.f) = nommG lib gul t x «row446/».nomm :=
  «row446/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row446/».row_at row446_checked gul t hx

/-- the formula of row 446: None -/
noncomputable def formula446 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell446_formula : (bellAt store table 446).fol = formula446 := by kernel_rfl

/-- The row of `row447/`. -/
noncomputable abbrev «row447/».row : Row := row447

theorem «row447/».row_at : table.get 447 = some «row447/».row := by kernel_rfl

/-- The nomm of `row447/`, as the dump has it. -/
noncomputable def «row447/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x280)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 568).fol) (some (Prod.mk (bellAt store table 568) (Prod.mk none Sock.dunno))))))

theorem «row447/».nomm_eq : nommOf store table «row447/».row.c = «row447/».nomm := by kernel_rfl

/-- **The first fact of `row447/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row447/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row447/».row.k x) :
    minkR lib gul t x (store.env «row447/».row.f) = nommG lib gul t x «row447/».nomm :=
  «row447/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row447/».row_at row447_checked gul t hx

/-- the formula of row 568: None -/
noncomputable def formula568 : Noun := (C (A 6) x280)

@[link_gen] theorem bell568_formula : (bellAt store table 568).fol = formula568 := by kernel_rfl

/-- The row of `row448/`. -/
noncomputable abbrev «row448/».row : Row := row448

theorem «row448/».row_at : table.get 448 = some «row448/».row := by kernel_rfl

/-- The nomm of `row448/`, as the dump has it. -/
noncomputable def «row448/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 56)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 448).fol) (some (Prod.mk (bellAt store table 448) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 448).fol) (some (Prod.mk (bellAt store table 448) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row448/».nomm_eq : nommOf store table «row448/».row.c = «row448/».nomm := by kernel_rfl

/-- **The first fact of `row448/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row448/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row448/».row.k x) :
    minkR lib gul t x (store.env «row448/».row.f) = nommG lib gul t x «row448/».nomm :=
  «row448/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row448/».row_at row448_checked gul t hx

/-- The row of `row459/`. -/
noncomputable abbrev «row459/».row : Row := row459

theorem «row459/».row_at : table.get 459 = some «row459/».row := by kernel_rfl

/-- The nomm of `row459/`, as the dump has it. -/
noncomputable def «row459/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 459).fol) (some (Prod.mk (bellAt store table 459) (Prod.mk none Sock.dunno))))))

theorem «row459/».nomm_eq : nommOf store table «row459/».row.c = «row459/».nomm := by kernel_rfl

/-- **The first fact of `row459/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row459/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row459/».row.k x) :
    minkR lib gul t x (store.env «row459/».row.f) = nommG lib gul t x «row459/».nomm :=
  «row459/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row459/».row_at row459_checked gul t hx

/-- the formula of row 459: None -/
noncomputable def formula459 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell459_formula : (bellAt store table 459).fol = formula459 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
