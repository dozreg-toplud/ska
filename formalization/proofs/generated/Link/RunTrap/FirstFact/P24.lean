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

/-- The row of `row317/`. -/
noncomputable abbrev «row317/».row : Row := row317

theorem «row317/».row_at : table.get 317 = some «row317/».row := by kernel_rfl

/-- The nomm of `row317/`, as the dump has it. -/
noncomputable def «row317/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2048)

theorem «row317/».nomm_eq : nommOf store table «row317/».row.c = «row317/».nomm := by kernel_rfl

/-- **The first fact of `row317/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row317/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row317/».row.k x) :
    minkR lib gul t x (store.env «row317/».row.f) = nommG lib gul t x «row317/».nomm :=
  «row317/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row317/».row_at row317_checked gul t hx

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

/-- The row of `row321/`. -/
noncomputable abbrev «row321/».row : Row := row321

theorem «row321/».row_at : table.get 321 = some «row321/».row := by kernel_rfl

/-- The nomm of `row321/`, as the dump has it. -/
noncomputable def «row321/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 239).fol) (some (Prod.mk (bellAt store table 239) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 239).fol) (some (Prod.mk (bellAt store table 239) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row321/».nomm_eq : nommOf store table «row321/».row.c = «row321/».nomm := by kernel_rfl

/-- **The first fact of `row321/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row321/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row321/».row.k x) :
    minkR lib gul t x (store.env «row321/».row.f) = nommG lib gul t x «row321/».nomm :=
  «row321/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row321/».row_at row321_checked gul t hx

/-- the formula of row 321: None -/
noncomputable def formula321 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell321_formula : (bellAt store table 321).fol = formula321 := by kernel_rfl

/-- The row of `row324/`. -/
noncomputable abbrev «row324/».row : Row := row324

theorem «row324/».row_at : table.get 324 = some «row324/».row := by kernel_rfl

/-- The nomm of `row324/`, as the dump has it. -/
noncomputable def «row324/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row324/».nomm_eq : nommOf store table «row324/».row.c = «row324/».nomm := by kernel_rfl

/-- **The first fact of `row324/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row324/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row324/».row.k x) :
    minkR lib gul t x (store.env «row324/».row.f) = nommG lib gul t x «row324/».nomm :=
  «row324/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row324/».row_at row324_checked gul t hx

/-- The row of `row330/`. -/
noncomputable abbrev «row330/».row : Row := row330

theorem «row330/».row_at : table.get 330 = some «row330/».row := by kernel_rfl

/-- The nomm of `row330/`, as the dump has it. -/
noncomputable def «row330/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row330/».nomm_eq : nommOf store table «row330/».row.c = «row330/».nomm := by kernel_rfl

/-- **The first fact of `row330/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row330/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row330/».row.k x) :
    minkR lib gul t x (store.env «row330/».row.f) = nommG lib gul t x «row330/».nomm :=
  «row330/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row330/».row_at row330_checked gul t hx

/-- The row of `row331/`. -/
noncomputable abbrev «row331/».row : Row := row331

theorem «row331/».row_at : table.get 331 = some «row331/».row := by kernel_rfl

/-- The nomm of `row331/`, as the dump has it. -/
noncomputable def «row331/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno)))))))

theorem «row331/».nomm_eq : nommOf store table «row331/».row.c = «row331/».nomm := by kernel_rfl

/-- **The first fact of `row331/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row331/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row331/».row.k x) :
    minkR lib gul t x (store.env «row331/».row.f) = nommG lib gul t x «row331/».nomm :=
  «row331/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row331/».row_at row331_checked gul t hx

/-- The row of `row332/`. -/
noncomputable abbrev «row332/».row : Row := row332

theorem «row332/».row_at : table.get 332 = some «row332/».row := by kernel_rfl

/-- The nomm of `row332/`, as the dump has it. -/
noncomputable def «row332/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row332/».nomm_eq : nommOf store table «row332/».row.c = «row332/».nomm := by kernel_rfl

/-- **The first fact of `row332/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row332/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row332/».row.k x) :
    minkR lib gul t x (store.env «row332/».row.f) = nommG lib gul t x «row332/».nomm :=
  «row332/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row332/».row_at row332_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
