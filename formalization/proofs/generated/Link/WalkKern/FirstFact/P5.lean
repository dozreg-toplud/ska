import proofs.generated.Link.WalkKern.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$+ s7/need-lazy/$+ s6/comp/$/add-ops/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.WalkKern

open Nock

open SkaModel

/-- The row of `row42/`. -/
noncomputable abbrev «row42/».row : Row := row42

theorem «row42/».row_at : table.get 42 = some «row42/».row := by kernel_rfl

/-- The nomm of `row42/`, as the dump has it. -/
noncomputable def «row42/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row42/».nomm_eq : nommOf store table «row42/».row.c = «row42/».nomm := by kernel_rfl

/-- **The first fact of `row42/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row42/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row42/».row.k x) :
    minkR lib gul t x (store.env «row42/».row.f) = nommG lib gul t x «row42/».nomm :=
  «row42/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row42/».row_at row42_checked gul t hx

/-- The row of `row43/`. -/
noncomputable abbrev «row43/».row : Row := row43

theorem «row43/».row_at : table.get 43 = some «row43/».row := by kernel_rfl

/-- The nomm of `row43/`, as the dump has it. -/
noncomputable def «row43/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno)))))))

theorem «row43/».nomm_eq : nommOf store table «row43/».row.c = «row43/».nomm := by kernel_rfl

/-- **The first fact of `row43/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row43/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x (store.env «row43/».row.f) = nommG lib gul t x «row43/».nomm :=
  «row43/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row43/».row_at row43_checked gul t hx

/-- the formula of row 89: s15/in/apt -/
noncomputable def formula89 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x703)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell89_formula : (bellAt store table 89).fol = formula89 := by kernel_rfl

/-- The row of `row44/`. -/
noncomputable abbrev «row44/».row : Row := row44

theorem «row44/».row_at : table.get 44 = some «row44/».row := by kernel_rfl

/-- The nomm of `row44/`, as the dump has it. -/
noncomputable def «row44/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row44/».nomm_eq : nommOf store table «row44/».row.c = «row44/».nomm := by kernel_rfl

/-- **The first fact of `row44/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row44/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row44/».row.k x) :
    minkR lib gul t x (store.env «row44/».row.f) = nommG lib gul t x «row44/».nomm :=
  «row44/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row44/».row_at row44_checked gul t hx

/-- The row of `row45/`. -/
noncomputable abbrev «row45/».row : Row := row45

theorem «row45/».row_at : table.get 45 = some «row45/».row := by kernel_rfl

/-- The nomm of `row45/`, as the dump has it. -/
noncomputable def «row45/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row45/».nomm_eq : nommOf store table «row45/».row.c = «row45/».nomm := by kernel_rfl

/-- **The first fact of `row45/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row45/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row45/».row.k x) :
    minkR lib gul t x (store.env «row45/».row.f) = nommG lib gul t x «row45/».nomm :=
  «row45/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row45/».row_at row45_checked gul t hx

/-- The row of `row46/`. -/
noncomputable abbrev «row46/».row : Row := row46

theorem «row46/».row_at : table.get 46 = some «row46/».row := by kernel_rfl

/-- The nomm of `row46/`, as the dump has it. -/
noncomputable def «row46/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row46/».nomm_eq : nommOf store table «row46/».row.c = «row46/».nomm := by kernel_rfl

/-- **The first fact of `row46/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row46/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row46/».row.k x) :
    minkR lib gul t x (store.env «row46/».row.f) = nommG lib gul t x «row46/».nomm :=
  «row46/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row46/».row_at row46_checked gul t hx

/-- The row of `row47/`. -/
noncomputable abbrev «row47/».row : Row := row47

theorem «row47/».row_at : table.get 47 = some «row47/».row := by kernel_rfl

/-- The nomm of `row47/`, as the dump has it. -/
noncomputable def «row47/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row47/».nomm_eq : nommOf store table «row47/».row.c = «row47/».nomm := by kernel_rfl

/-- **The first fact of `row47/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row47/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x (store.env «row47/».row.f) = nommG lib gul t x «row47/».nomm :=
  «row47/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row47/».row_at row47_checked gul t hx

/-- The row of `row48/`. -/
noncomputable abbrev «row48/».row : Row := row48

theorem «row48/».row_at : table.get 48 = some «row48/».row := by kernel_rfl

/-- The nomm of `row48/`, as the dump has it. -/
noncomputable def «row48/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row48/».nomm_eq : nommOf store table «row48/».row.c = «row48/».nomm := by kernel_rfl

/-- **The first fact of `row48/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row48/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row48/».row.k x) :
    minkR lib gul t x (store.env «row48/».row.f) = nommG lib gul t x «row48/».nomm :=
  «row48/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row48/».row_at row48_checked gul t hx

/-- The row of `row78/`. -/
noncomputable abbrev «row78/».row : Row := row78

theorem «row78/».row_at : table.get 78 = some «row78/».row := by kernel_rfl

/-- The nomm of `row78/`, as the dump has it. -/
noncomputable def «row78/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 113).fol) (some (Prod.mk (bellAt store table 113) (Prod.mk none Sock.dunno))))))

theorem «row78/».nomm_eq : nommOf store table «row78/».row.c = «row78/».nomm := by kernel_rfl

/-- **The first fact of `row78/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row78/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row78/».row.k x) :
    minkR lib gul t x (store.env «row78/».row.f) = nommG lib gul t x «row78/».nomm :=
  «row78/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row78/».row_at row78_checked gul t hx

/-- the formula of row 113: None -/
noncomputable def formula113 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

end Gen.WalkKern
end Link
end Formalization
