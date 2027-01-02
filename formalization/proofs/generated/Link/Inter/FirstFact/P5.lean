import proofs.generated.Link.Inter.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/movable/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/lax-out/$ s6/inter1-to-inter2/$ s6/sure-of/$ s6/need-to-ordered/$+ s6/uni-need-ord/$+ s6/ways-to-inter1/$+ s6/lazy-to-inter1/$ s6/laze-to-inter1/$ s6/hed-lore/$ s6/tel-lore/$ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s7/need-ordered/$ s6/need-inter2/$+ s6/inter2-fix-round/$/^0/$/^0/$ s6/inter2-fix-round/$/^0/$/^1/$ s6/inter2-fix-round/$/^0/$ s6/inter2-fix-round/$ s6/inter2-orig/$/^0/$+ s6/inter2-orig/$+ s6/inter2-collapse/$/^0/$ s6/inter2-collapse/$ s6/full-ord/$ s6/held-out/$ s6/shape-collapse/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/collapse-shape/$+ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/laze-collapse/$ s6/laze-may/$/^0/$/^0/$ s6/laze-may/$/^0/$ s6/laze-may/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Inter

open Nock

open SkaModel

/-- The row of `row40/`. -/
noncomputable abbrev «row40/».row : Row := row40

theorem «row40/».row_at : table.get 40 = some «row40/».row := by kernel_rfl

/-- The nomm of `row40/`, as the dump has it. -/
noncomputable def «row40/».nomm : Nomm := (Nomm.n7 n139 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row40/».nomm_eq : nommOf store table «row40/».row.c = «row40/».nomm := by kernel_rfl

/-- **The first fact of `row40/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row40/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row40/».row.k x) :
    minkR lib gul t x (store.env «row40/».row.f) = nommG lib gul t x «row40/».nomm :=
  «row40/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row40/».row_at row40_checked gul t hx

/-- the formula of row 41: None -/
noncomputable def formula41 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `row41/`. -/
noncomputable abbrev «row41/».row : Row := row41

theorem «row41/».row_at : table.get 41 = some «row41/».row := by kernel_rfl

/-- The nomm of `row41/`, as the dump has it. -/
noncomputable def «row41/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row41/».nomm_eq : nommOf store table «row41/».row.c = «row41/».nomm := by kernel_rfl

/-- **The first fact of `row41/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row41/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row41/».row.k x) :
    minkR lib gul t x (store.env «row41/».row.f) = nommG lib gul t x «row41/».nomm :=
  «row41/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row41/».row_at row41_checked gul t hx

/-- The row of `row42/`. -/
noncomputable abbrev «row42/».row : Row := row42

theorem «row42/».row_at : table.get 42 = some «row42/».row := by kernel_rfl

/-- The nomm of `row42/`, as the dump has it. -/
noncomputable def «row42/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n180)

theorem «row42/».nomm_eq : nommOf store table «row42/».row.c = «row42/».nomm := by kernel_rfl

/-- **The first fact of `row42/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row42/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row42/».row.k x) :
    minkR lib gul t x (store.env «row42/».row.f) = nommG lib gul t x «row42/».nomm :=
  «row42/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row42/».row_at row42_checked gul t hx

/-- The row of `row43/`. -/
noncomputable abbrev «row43/».row : Row := row43

theorem «row43/».row_at : table.get 43 = some «row43/».row := by kernel_rfl

/-- The nomm of `row43/`, as the dump has it. -/
noncomputable def «row43/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n185 n207)

theorem «row43/».nomm_eq : nommOf store table «row43/».row.c = «row43/».nomm := by kernel_rfl

/-- **The first fact of `row43/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row43/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x (store.env «row43/».row.f) = nommG lib gul t x «row43/».nomm :=
  «row43/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row43/».row_at row43_checked gul t hx

/-- The row of `row44/`. -/
noncomputable abbrev «row44/».row : Row := row44

theorem «row44/».row_at : table.get 44 = some «row44/».row := by kernel_rfl

/-- The nomm of `row44/`, as the dump has it. -/
noncomputable def «row44/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))))

theorem «row44/».nomm_eq : nommOf store table «row44/».row.c = «row44/».nomm := by kernel_rfl

/-- **The first fact of `row44/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row44/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row44/».row.k x) :
    minkR lib gul t x (store.env «row44/».row.f) = nommG lib gul t x «row44/».nomm :=
  «row44/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row44/».row_at row44_checked gul t hx

/-- The row of `row45/`. -/
noncomputable abbrev «row45/».row : Row := row45

theorem «row45/».row_at : table.get 45 = some «row45/».row := by kernel_rfl

/-- The nomm of `row45/`, as the dump has it. -/
noncomputable def «row45/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row45/».nomm_eq : nommOf store table «row45/».row.c = «row45/».nomm := by kernel_rfl

/-- **The first fact of `row45/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row45/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row45/».row.k x) :
    minkR lib gul t x (store.env «row45/».row.f) = nommG lib gul t x «row45/».nomm :=
  «row45/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row45/».row_at row45_checked gul t hx

/-- The row of `row46/`. -/
noncomputable abbrev «row46/».row : Row := row46

theorem «row46/».row_at : table.get 46 = some «row46/».row := by kernel_rfl

/-- The nomm of `row46/`, as the dump has it. -/
noncomputable def «row46/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row46/».nomm_eq : nommOf store table «row46/».row.c = «row46/».nomm := by kernel_rfl

/-- **The first fact of `row46/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row46/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row46/».row.k x) :
    minkR lib gul t x (store.env «row46/».row.f) = nommG lib gul t x «row46/».nomm :=
  «row46/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row46/».row_at row46_checked gul t hx

/-- The row of `row47/`. -/
noncomputable abbrev «row47/».row : Row := row47

theorem «row47/».row_at : table.get 47 = some «row47/».row := by kernel_rfl

/-- The nomm of `row47/`, as the dump has it. -/
noncomputable def «row47/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row47/».nomm_eq : nommOf store table «row47/».row.c = «row47/».nomm := by kernel_rfl

/-- **The first fact of `row47/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row47/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x (store.env «row47/».row.f) = nommG lib gul t x «row47/».nomm :=
  «row47/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row47/».row_at row47_checked gul t hx

end Gen.Inter
end Link
end Formalization
