import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row309/`. -/
noncomputable abbrev «row309/».row : Row := row309

theorem «row309/».row_at : table.get 309 = some «row309/».row := by kernel_rfl

/-- The nomm of `row309/`, as the dump has it. -/
noncomputable def «row309/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 365).fol) (some (Prod.mk (bellAt store table 365) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 309).fol) (some (Prod.mk (bellAt store table 309) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 309).fol) (some (Prod.mk (bellAt store table 309) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row309/».nomm_eq : nommOf store table «row309/».row.c = «row309/».nomm := by kernel_rfl

/-- **The first fact of `row309/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row309/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row309/».row.k x) :
    minkR lib gul t x (store.env «row309/».row.f) = nommG lib gul t x «row309/».nomm :=
  «row309/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row309/».row_at row309_checked gul t hx

/-- the formula of row 365: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula365 : Noun := (C (A 8) x712)

@[link_gen] theorem bell365_formula : (bellAt store table 365).fol = formula365 := by kernel_rfl

/-- The row of `row313/`. -/
noncomputable abbrev «row313/».row : Row := row313

theorem «row313/».row_at : table.get 313 = some «row313/».row := by kernel_rfl

/-- The nomm of `row313/`, as the dump has it. -/
noncomputable def «row313/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2048)

theorem «row313/».nomm_eq : nommOf store table «row313/».row.c = «row313/».nomm := by kernel_rfl

/-- **The first fact of `row313/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row313/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row313/».row.k x) :
    minkR lib gul t x (store.env «row313/».row.f) = nommG lib gul t x «row313/».nomm :=
  «row313/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row313/».row_at row313_checked gul t hx

/-- The row of `row319/`. -/
noncomputable abbrev «row319/».row : Row := row319

theorem «row319/».row_at : table.get 319 = some «row319/».row := by kernel_rfl

/-- The nomm of `row319/`, as the dump has it. -/
noncomputable def «row319/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 191).fol) (some (Prod.mk (bellAt store table 191) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 319).fol) (some (Prod.mk (bellAt store table 319) (Prod.mk none Sock.dunno))))))

theorem «row319/».nomm_eq : nommOf store table «row319/».row.c = «row319/».nomm := by kernel_rfl

/-- **The first fact of `row319/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row319/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x (store.env «row319/».row.f) = nommG lib gul t x «row319/».nomm :=
  «row319/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row319/».row_at row319_checked gul t hx

/-- the formula of row 319: None -/
noncomputable def formula319 : Noun := Pill.in.gas.loop

@[link_gen] theorem bell319_formula : (bellAt store table 319).fol = formula319 := by kernel_rfl

/-- The row of `row320/`. -/
noncomputable abbrev «row320/».row : Row := row320

theorem «row320/».row_at : table.get 320 = some «row320/».row := by kernel_rfl

/-- The nomm of `row320/`, as the dump has it. -/
noncomputable def «row320/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 238).fol) (some (Prod.mk (bellAt store table 238) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 238).fol) (some (Prod.mk (bellAt store table 238) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row320/».nomm_eq : nommOf store table «row320/».row.c = «row320/».nomm := by kernel_rfl

/-- **The first fact of `row320/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row320/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row320/».row.k x) :
    minkR lib gul t x (store.env «row320/».row.f) = nommG lib gul t x «row320/».nomm :=
  «row320/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row320/».row_at row320_checked gul t hx

/-- the formula of row 320: None -/
noncomputable def formula320 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell320_formula : (bellAt store table 320).fol = formula320 := by kernel_rfl

/-- The row of `row328/`. -/
noncomputable abbrev «row328/».row : Row := row328

theorem «row328/».row_at : table.get 328 = some «row328/».row := by kernel_rfl

/-- The nomm of `row328/`, as the dump has it. -/
noncomputable def «row328/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x956)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 381).fol) (some (Prod.mk (bellAt store table 381) (Prod.mk none Sock.dunno))))))

theorem «row328/».nomm_eq : nommOf store table «row328/».row.c = «row328/».nomm := by kernel_rfl

/-- **The first fact of `row328/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row328/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row328/».row.k x) :
    minkR lib gul t x (store.env «row328/».row.f) = nommG lib gul t x «row328/».nomm :=
  «row328/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row328/».row_at row328_checked gul t hx

/-- the formula of row 381: None -/
noncomputable def formula381 : Noun := (C (A 6) x956)

@[link_gen] theorem bell381_formula : (bellAt store table 381).fol = formula381 := by kernel_rfl

/-- The row of `row329/`. -/
noncomputable abbrev «row329/».row : Row := row329

theorem «row329/».row_at : table.get 329 = some «row329/».row := by kernel_rfl

/-- The nomm of `row329/`, as the dump has it. -/
noncomputable def «row329/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 56)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 318).fol) (some (Prod.mk (bellAt store table 318) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 329).fol) (some (Prod.mk (bellAt store table 329) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 329).fol) (some (Prod.mk (bellAt store table 329) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row329/».nomm_eq : nommOf store table «row329/».row.c = «row329/».nomm := by kernel_rfl

/-- **The first fact of `row329/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row329/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row329/».row.k x) :
    minkR lib gul t x (store.env «row329/».row.f) = nommG lib gul t x «row329/».nomm :=
  «row329/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row329/».row_at row329_checked gul t hx

/-- The row of `row330/`. -/
noncomputable abbrev «row330/».row : Row := row330

theorem «row330/».row_at : table.get 330 = some «row330/».row := by kernel_rfl

/-- The nomm of `row330/`, as the dump has it. -/
noncomputable def «row330/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row330/».nomm_eq : nommOf store table «row330/».row.c = «row330/».nomm := by kernel_rfl

/-- **The first fact of `row330/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row330/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row330/».row.k x) :
    minkR lib gul t x (store.env «row330/».row.f) = nommG lib gul t x «row330/».nomm :=
  «row330/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row330/».row_at row330_checked gul t hx

/-- The row of `row333/`. -/
noncomputable abbrev «row333/».row : Row := row333

theorem «row333/».row_at : table.get 333 = some «row333/».row := by kernel_rfl

/-- The nomm of `row333/`, as the dump has it. -/
noncomputable def «row333/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row333/».nomm_eq : nommOf store table «row333/».row.c = «row333/».nomm := by kernel_rfl

/-- **The first fact of `row333/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row333/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row333/».row.k x) :
    minkR lib gul t x (store.env «row333/».row.f) = nommG lib gul t x «row333/».nomm :=
  «row333/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row333/».row_at row333_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
