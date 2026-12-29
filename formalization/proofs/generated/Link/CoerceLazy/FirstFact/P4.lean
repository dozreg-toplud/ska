import proofs.generated.Link.CoerceLazy.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$ s7/sure/$ s7/lazy-ent/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/uses-up/$ s6/looks/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/comp/$/sure-require-look/$+ s6/comp/$/soft-rel/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-ask/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/axe-in-need/$/^0/$ s6/axe-in-need/$ s6/comp/$/lax-open/$/^0/$/^0/$ s6/comp/$/lax-open/$/^0/$ s6/comp/$/lax-open/$ s6/comp/$/coerce-sure/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^1/$ s6/comp/$/coerce-sure/$/^1/$ s6/comp/$/coerce-sure/$ s6/comp/$/coerce-lazy/$/^0/$ s6/comp/$/coerce-lazy/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceLazy

open Nock

open SkaModel

/-- The row of `s6/comp/$/coerce-sure/$/^1/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^1/$/^0/$».row : Row := row32

theorem «s6/comp/$/coerce-sure/$/^1/$/^0/$».row_at : table.get 32 = some «s6/comp/$/coerce-sure/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 250) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1014) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 40).fol) (some (Prod.mk (bellAt store table 40) (Prod.mk none Sock.dunno)))))) (Nomm.n0 503)))))

theorem «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.c = «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm :=
  «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^1/$/^0/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/coerce-sure/$/^1/$/^0/$ -/
noncomputable def formula32 : Noun := x642

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^1/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^1/$/^1/$».row : Row := row33

theorem «s6/comp/$/coerce-sure/$/^1/$/^1/$».row_at : table.get 33 = some «s6/comp/$/coerce-sure/$/^1/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^1/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 6)) (Nomm.n0 508) n150)

theorem «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^1/$/^1/$».row.c = «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^1/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^1/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^1/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm :=
  «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^1/$/^1/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/coerce-sure/$/^1/$/^1/$ -/
noncomputable def formula33 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 0) (A 508)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 8589934591)))) Pill.comp.hc5808a113229)) (C (A 6) x643))))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^1/$».row : Row := row34

theorem «s6/comp/$/coerce-sure/$/^1/$».row_at : table.get 34 = some «s6/comp/$/coerce-sure/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n201)

theorem «s6/comp/$/coerce-sure/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^1/$».row.c = «s6/comp/$/coerce-sure/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$».nomm :=
  «s6/comp/$/coerce-sure/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^1/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/comp/$/coerce-sure/$/^1/$ -/
noncomputable def formula34 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x650)))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 41: s6/comp/$/soft-cons/$ -/
noncomputable def formula41 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) Pill.comp.h12c0e137f152) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$».row : Row := row35

theorem «s6/comp/$/coerce-sure/$».row_at : table.get 35 = some «s6/comp/$/coerce-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$».nomm : Nomm := (Nomm.n7 n209 n223)

theorem «s6/comp/$/coerce-sure/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$».row.c = «s6/comp/$/coerce-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$».nomm :=
  «s6/comp/$/coerce-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/coerce-sure/$ -/
noncomputable def formula35 : Noun := (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h718d5d81c994)) (C (A 6) x655)))

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 43: s15/roll/$ -/
noncomputable def formula43 : Noun := Pill.roll.battery

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := Pill.by.get.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-lazy/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-lazy/$/^0/$».row : Row := row36

theorem «s6/comp/$/coerce-lazy/$/^0/$».row_at : table.get 36 = some «s6/comp/$/coerce-lazy/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-lazy/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-lazy/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h718d5d81c994)) (C (A 6) x655)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 124) (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 115) (Nomm.n0 503)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/coerce-lazy/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-lazy/$/^0/$».row.c = «s6/comp/$/coerce-lazy/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-lazy/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-lazy/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-lazy/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-lazy/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-lazy/$/^0/$».nomm :=
  «s6/comp/$/coerce-lazy/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-lazy/$/^0/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/coerce-lazy/$/^0/$ -/
noncomputable def formula36 : Noun := (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 12251119) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 503)))))) (C (A 0) (A 2))))))))))

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-lazy/$`. -/
noncomputable abbrev «s6/comp/$/coerce-lazy/$».row : Row := row37

theorem «s6/comp/$/coerce-lazy/$».row_at : table.get 37 = some «s6/comp/$/coerce-lazy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-lazy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-lazy/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h718d5d81c994)) (C (A 6) x655)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 236) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 237) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 12251119) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 503)))))) (C (A 0) (A 2))))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/coerce-lazy/$».nomm_eq : nommOf store table «s6/comp/$/coerce-lazy/$».row.c = «s6/comp/$/coerce-lazy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-lazy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-lazy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-lazy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-lazy/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-lazy/$».nomm :=
  «s6/comp/$/coerce-lazy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-lazy/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/comp/$/coerce-lazy/$ -/
noncomputable def formula37 : Noun := (C (A 7) x657)

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- the formula of row 45: s15/roll/$ -/
noncomputable def formula45 : Noun := Pill.roll.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- The row of `row38/`. -/
noncomputable abbrev «row38/».row : Row := row38

theorem «row38/».row_at : table.get 38 = some «row38/».row := by kernel_rfl

/-- The nomm of `row38/`, as the dump has it. -/
noncomputable def «row38/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row38/».nomm_eq : nommOf store table «row38/».row.c = «row38/».nomm := by kernel_rfl

/-- **The first fact of `row38/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row38/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row38/».row.k x) :
    minkR lib gul t x (store.env «row38/».row.f) = nommG lib gul t x «row38/».nomm :=
  «row38/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row38/».row_at row38_checked gul t hx

/-- The row of `row39/`. -/
noncomputable abbrev «row39/».row : Row := row39

theorem «row39/».row_at : table.get 39 = some «row39/».row := by kernel_rfl

/-- The nomm of `row39/`, as the dump has it. -/
noncomputable def «row39/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row39/».nomm_eq : nommOf store table «row39/».row.c = «row39/».nomm := by kernel_rfl

/-- **The first fact of `row39/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row39/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row39/».row.k x) :
    minkR lib gul t x (store.env «row39/».row.f) = nommG lib gul t x «row39/».nomm :=
  «row39/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row39/».row_at row39_checked gul t hx

end Gen.CoerceLazy
end Link
end Formalization
