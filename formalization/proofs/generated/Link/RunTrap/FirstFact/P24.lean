import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row314/`. -/
noncomputable abbrev «row314/».row : Row := row314

theorem «row314/».row_at : table.get 314 = some «row314/».row := by kernel_rfl

/-- The nomm of `row314/`, as the dump has it. -/
noncomputable def «row314/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n1970)

theorem «row314/».nomm_eq : nommOf store table «row314/».row.c = «row314/».nomm := by kernel_rfl

/-- **The first fact of `row314/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row314/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row314/».row.k x) :
    minkR lib gul t x (store.env «row314/».row.f) = nommG lib gul t x «row314/».nomm :=
  «row314/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row314/».row_at row314_checked gul t hx

/-- The row of `row318/`. -/
noncomputable abbrev «row318/».row : Row := row318

theorem «row318/».row_at : table.get 318 = some «row318/».row := by kernel_rfl

/-- The nomm of `row318/`, as the dump has it. -/
noncomputable def «row318/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 190).fol) (some (Prod.mk (bellAt store table 190) none))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 318).fol) (some (Prod.mk (bellAt store table 318) none)))))

theorem «row318/».nomm_eq : nommOf store table «row318/».row.c = «row318/».nomm := by kernel_rfl

/-- **The first fact of `row318/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row318/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row318/».row.k x) :
    minkR lib gul t x (store.env «row318/».row.f) = nommG lib gul t x «row318/».nomm :=
  «row318/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row318/».row_at row318_checked gul t hx

/-- the formula of row 318: None -/
noncomputable def formula318 : Noun := Pill.in.gas.loop

@[link_gen] theorem bell318_formula : (bellAt store table 318).fol = formula318 := by kernel_rfl

/-- The row of `row319/`. -/
noncomputable abbrev «row319/».row : Row := row319

theorem «row319/».row_at : table.get 319 = some «row319/».row := by kernel_rfl

/-- The nomm of `row319/`, as the dump has it. -/
noncomputable def «row319/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 237).fol) (some (Prod.mk (bellAt store table 237) none)))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 237).fol) (some (Prod.mk (bellAt store table 237) none)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row319/».nomm_eq : nommOf store table «row319/».row.c = «row319/».nomm := by kernel_rfl

/-- **The first fact of `row319/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row319/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x (store.env «row319/».row.f) = nommG lib gul t x «row319/».nomm :=
  «row319/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row319/».row_at row319_checked gul t hx

/-- the formula of row 319: None -/
noncomputable def formula319 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell319_formula : (bellAt store table 319).fol = formula319 := by kernel_rfl

/-- The row of `row323/`. -/
noncomputable abbrev «row323/».row : Row := row323

theorem «row323/».row_at : table.get 323 = some «row323/».row := by kernel_rfl

/-- The nomm of `row323/`, as the dump has it. -/
noncomputable def «row323/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row323/».nomm_eq : nommOf store table «row323/».row.c = «row323/».nomm := by kernel_rfl

/-- **The first fact of `row323/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row323/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row323/».row.k x) :
    minkR lib gul t x (store.env «row323/».row.f) = nommG lib gul t x «row323/».nomm :=
  «row323/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row323/».row_at row323_checked gul t hx

/-- The row of `row324/`. -/
noncomputable abbrev «row324/».row : Row := row324

theorem «row324/».row_at : table.get 324 = some «row324/».row := by kernel_rfl

/-- The nomm of `row324/`, as the dump has it. -/
noncomputable def «row324/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none)))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none))))))

theorem «row324/».nomm_eq : nommOf store table «row324/».row.c = «row324/».nomm := by kernel_rfl

/-- **The first fact of `row324/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row324/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row324/».row.k x) :
    minkR lib gul t x (store.env «row324/».row.f) = nommG lib gul t x «row324/».nomm :=
  «row324/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row324/».row_at row324_checked gul t hx

/-- The row of `row325/`. -/
noncomputable abbrev «row325/».row : Row := row325

theorem «row325/».row_at : table.get 325 = some «row325/».row := by kernel_rfl

/-- The nomm of `row325/`, as the dump has it. -/
noncomputable def «row325/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row325/».nomm_eq : nommOf store table «row325/».row.c = «row325/».nomm := by kernel_rfl

/-- **The first fact of `row325/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row325/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row325/».row.k x) :
    minkR lib gul t x (store.env «row325/».row.f) = nommG lib gul t x «row325/».nomm :=
  «row325/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row325/».row_at row325_checked gul t hx

/-- The row of `row326/`. -/
noncomputable abbrev «row326/».row : Row := row326

theorem «row326/».row_at : table.get 326 = some «row326/».row := by kernel_rfl

/-- The nomm of `row326/`, as the dump has it. -/
noncomputable def «row326/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row326/».nomm_eq : nommOf store table «row326/».row.c = «row326/».nomm := by kernel_rfl

/-- **The first fact of `row326/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row326/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row326/».row.k x) :
    minkR lib gul t x (store.env «row326/».row.f) = nommG lib gul t x «row326/».nomm :=
  «row326/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row326/».row_at row326_checked gul t hx

/-- The row of `row327/`. -/
noncomputable abbrev «row327/».row : Row := row327

theorem «row327/».row_at : table.get 327 = some «row327/».row := by kernel_rfl

/-- The nomm of `row327/`, as the dump has it. -/
noncomputable def «row327/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) none)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row327/».nomm_eq : nommOf store table «row327/».row.c = «row327/».nomm := by kernel_rfl

/-- **The first fact of `row327/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row327/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row327/».row.k x) :
    minkR lib gul t x (store.env «row327/».row.f) = nommG lib gul t x «row327/».nomm :=
  «row327/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row327/».row_at row327_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
