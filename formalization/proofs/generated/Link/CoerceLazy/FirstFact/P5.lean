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

/-- The row of `row54/`. -/
noncomputable abbrev «row54/».row : Row := row54

theorem «row54/».row_at : table.get 54 = some «row54/».row := by kernel_rfl

/-- The nomm of `row54/`, as the dump has it. -/
noncomputable def «row54/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno))))))

theorem «row54/».nomm_eq : nommOf store table «row54/».row.c = «row54/».nomm := by kernel_rfl

/-- **The first fact of `row54/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row54/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row54/».row.k x) :
    minkR lib gul t x (store.env «row54/».row.f) = nommG lib gul t x «row54/».nomm :=
  «row54/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row54/».row_at row54_checked gul t hx

/-- the formula of row 89: None -/
noncomputable def formula89 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell89_formula : (bellAt store table 89).fol = formula89 := by kernel_rfl

/-- The row of `row55/`. -/
noncomputable abbrev «row55/».row : Row := row55

theorem «row55/».row_at : table.get 55 = some «row55/».row := by kernel_rfl

/-- The nomm of `row55/`, as the dump has it. -/
noncomputable def «row55/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 90).fol) (some (Prod.mk (bellAt store table 90) (Prod.mk none Sock.dunno)))))))

theorem «row55/».nomm_eq : nommOf store table «row55/».row.c = «row55/».nomm := by kernel_rfl

/-- **The first fact of `row55/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row55/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row55/».row.k x) :
    minkR lib gul t x (store.env «row55/».row.f) = nommG lib gul t x «row55/».nomm :=
  «row55/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row55/».row_at row55_checked gul t hx

/-- the formula of row 90: s15/in/apt -/
noncomputable def formula90 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x331)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- The row of `row56/`. -/
noncomputable abbrev «row56/».row : Row := row56

theorem «row56/».row_at : table.get 56 = some «row56/».row := by kernel_rfl

/-- The nomm of `row56/`, as the dump has it. -/
noncomputable def «row56/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row56/».nomm_eq : nommOf store table «row56/».row.c = «row56/».nomm := by kernel_rfl

/-- **The first fact of `row56/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row56/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row56/».row.k x) :
    minkR lib gul t x (store.env «row56/».row.f) = nommG lib gul t x «row56/».nomm :=
  «row56/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row56/».row_at row56_checked gul t hx

/-- The row of `row57/`. -/
noncomputable abbrev «row57/».row : Row := row57

theorem «row57/».row_at : table.get 57 = some «row57/».row := by kernel_rfl

/-- The nomm of `row57/`, as the dump has it. -/
noncomputable def «row57/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row57/».nomm_eq : nommOf store table «row57/».row.c = «row57/».nomm := by kernel_rfl

/-- **The first fact of `row57/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row57/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row57/».row.k x) :
    minkR lib gul t x (store.env «row57/».row.f) = nommG lib gul t x «row57/».nomm :=
  «row57/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row57/».row_at row57_checked gul t hx

/-- The row of `row58/`. -/
noncomputable abbrev «row58/».row : Row := row58

theorem «row58/».row_at : table.get 58 = some «row58/».row := by kernel_rfl

/-- The nomm of `row58/`, as the dump has it. -/
noncomputable def «row58/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row58/».nomm_eq : nommOf store table «row58/».row.c = «row58/».nomm := by kernel_rfl

/-- **The first fact of `row58/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row58/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row58/».row.k x) :
    minkR lib gul t x (store.env «row58/».row.f) = nommG lib gul t x «row58/».nomm :=
  «row58/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row58/».row_at row58_checked gul t hx

/-- The row of `row59/`. -/
noncomputable abbrev «row59/».row : Row := row59

theorem «row59/».row_at : table.get 59 = some «row59/».row := by kernel_rfl

/-- The nomm of `row59/`, as the dump has it. -/
noncomputable def «row59/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row59/».nomm_eq : nommOf store table «row59/».row.c = «row59/».nomm := by kernel_rfl

/-- **The first fact of `row59/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row59/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row59/».row.k x) :
    minkR lib gul t x (store.env «row59/».row.f) = nommG lib gul t x «row59/».nomm :=
  «row59/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row59/».row_at row59_checked gul t hx

/-- The row of `row60/`. -/
noncomputable abbrev «row60/».row : Row := row60

theorem «row60/».row_at : table.get 60 = some «row60/».row := by kernel_rfl

/-- The nomm of `row60/`, as the dump has it. -/
noncomputable def «row60/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row60/».nomm_eq : nommOf store table «row60/».row.c = «row60/».nomm := by kernel_rfl

/-- **The first fact of `row60/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row60/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row60/».row.k x) :
    minkR lib gul t x (store.env «row60/».row.f) = nommG lib gul t x «row60/».nomm :=
  «row60/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row60/».row_at row60_checked gul t hx

/-- The row of `row79/`. -/
noncomputable abbrev «row79/».row : Row := row79

theorem «row79/».row_at : table.get 79 = some «row79/».row := by kernel_rfl

/-- The nomm of `row79/`, as the dump has it. -/
noncomputable def «row79/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 96).fol) (some (Prod.mk (bellAt store table 96) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 79).fol) (some (Prod.mk (bellAt store table 79) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 79).fol) (some (Prod.mk (bellAt store table 79) (Prod.mk none Sock.dunno))))))))

theorem «row79/».nomm_eq : nommOf store table «row79/».row.c = «row79/».nomm := by kernel_rfl

/-- **The first fact of `row79/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row79/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row79/».row.k x) :
    minkR lib gul t x (store.env «row79/».row.f) = nommG lib gul t x «row79/».nomm :=
  «row79/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row79/».row_at row79_checked gul t hx

/-- the formula of row 79: None -/
noncomputable def formula79 : Noun := Pill.by.get.loop

@[link_gen] theorem bell79_formula : (bellAt store table 79).fol = formula79 := by kernel_rfl

/-- the formula of row 96: s15/gor/$ -/
noncomputable def formula96 : Noun := Pill.gor.battery

@[link_gen] theorem bell96_formula : (bellAt store table 96).fol = formula96 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
