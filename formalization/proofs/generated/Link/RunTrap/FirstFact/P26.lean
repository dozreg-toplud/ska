import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/rets-need/$ s6/comp/$/run/$/^0/mine s6/comp/$/run/$/^0/done-next s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/spread/$ s6/comp/$/whole-of/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row360/`. -/
noncomputable abbrev «row360/».row : Row := row360

theorem «row360/».row_at : table.get 360 = some «row360/».row := by kernel_rfl

/-- The nomm of `row360/`, as the dump has it. -/
noncomputable def «row360/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 261).fol) (some (Prod.mk (bellAt store table 261) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 261).fol) (some (Prod.mk (bellAt store table 261) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 120)) (Nomm.n6 (Nomm.n5 (Nomm.n0 4) (Nomm.n0 121)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 30) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 5))))) (Nomm.n0 0))))

theorem «row360/».nomm_eq : nommOf store table «row360/».row.c = «row360/».nomm := by kernel_rfl

/-- **The first fact of `row360/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row360/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row360/».row.k x) :
    minkR lib gul t x (store.env «row360/».row.f) = nommG lib gul t x «row360/».nomm :=
  «row360/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row360/».row_at row360_checked gul t hx

/-- the formula of row 360: None -/
noncomputable def formula360 : Noun := (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef (C (A 6) (C Pill.nh3c8e7557d37d (C (C (A 6) (C Pill.nhbbcaca505966 x1011)) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell360_formula : (bellAt store table 360).fol = formula360 := by kernel_rfl

/-- The row of `row362/`. -/
noncomputable abbrev «row362/».row : Row := row362

theorem «row362/».row_at : table.get 362 = some «row362/».row := by kernel_rfl

/-- The nomm of `row362/`, as the dump has it. -/
noncomputable def «row362/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 263).fol) (some (Prod.mk (bellAt store table 263) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 263).fol) (some (Prod.mk (bellAt store table 263) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row362/».nomm_eq : nommOf store table «row362/».row.c = «row362/».nomm := by kernel_rfl

/-- **The first fact of `row362/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row362/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row362/».row.k x) :
    minkR lib gul t x (store.env «row362/».row.f) = nommG lib gul t x «row362/».nomm :=
  «row362/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row362/».row_at row362_checked gul t hx

/-- the formula of row 362: None -/
noncomputable def formula362 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell362_formula : (bellAt store table 362).fol = formula362 := by kernel_rfl

/-- The row of `row371/`. -/
noncomputable abbrev «row371/».row : Row := row371

theorem «row371/».row_at : table.get 371 = some «row371/».row := by kernel_rfl

/-- The nomm of `row371/`, as the dump has it. -/
noncomputable def «row371/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 234).fol) (some (Prod.mk (bellAt store table 234) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 371).fol) (some (Prod.mk (bellAt store table 371) (Prod.mk none Sock.dunno))))))

theorem «row371/».nomm_eq : nommOf store table «row371/».row.c = «row371/».nomm := by kernel_rfl

/-- **The first fact of `row371/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row371/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row371/».row.k x) :
    minkR lib gul t x (store.env «row371/».row.f) = nommG lib gul t x «row371/».nomm :=
  «row371/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row371/».row_at row371_checked gul t hx

/-- the formula of row 371: None -/
noncomputable def formula371 : Noun := Pill.in.gas.loop

@[link_gen] theorem bell371_formula : (bellAt store table 371).fol = formula371 := by kernel_rfl

/-- The row of `row373/`. -/
noncomputable abbrev «row373/».row : Row := row373

theorem «row373/».row_at : table.get 373 = some «row373/».row := by kernel_rfl

/-- The nomm of `row373/`, as the dump has it. -/
noncomputable def «row373/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 56)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 372).fol) (some (Prod.mk (bellAt store table 372) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 373).fol) (some (Prod.mk (bellAt store table 373) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 373).fol) (some (Prod.mk (bellAt store table 373) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row373/».nomm_eq : nommOf store table «row373/».row.c = «row373/».nomm := by kernel_rfl

/-- **The first fact of `row373/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row373/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row373/».row.k x) :
    minkR lib gul t x (store.env «row373/».row.f) = nommG lib gul t x «row373/».nomm :=
  «row373/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row373/».row_at row373_checked gul t hx

/-- The row of `row374/`. -/
noncomputable abbrev «row374/».row : Row := row374

theorem «row374/».row_at : table.get 374 = some «row374/».row := by kernel_rfl

/-- The nomm of `row374/`, as the dump has it. -/
noncomputable def «row374/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x432)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 410).fol) (some (Prod.mk (bellAt store table 410) (Prod.mk none Sock.dunno))))))

theorem «row374/».nomm_eq : nommOf store table «row374/».row.c = «row374/».nomm := by kernel_rfl

/-- **The first fact of `row374/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row374/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row374/».row.k x) :
    minkR lib gul t x (store.env «row374/».row.f) = nommG lib gul t x «row374/».nomm :=
  «row374/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row374/».row_at row374_checked gul t hx

/-- the formula of row 410: None -/
noncomputable def formula410 : Noun := (C (A 6) x432)

@[link_gen] theorem bell410_formula : (bellAt store table 410).fol = formula410 := by kernel_rfl

/-- The row of `row377/`. -/
noncomputable abbrev «row377/».row : Row := row377

theorem «row377/».row_at : table.get 377 = some «row377/».row := by kernel_rfl

/-- The nomm of `row377/`, as the dump has it. -/
noncomputable def «row377/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 412).fol) (some (Prod.mk (bellAt store table 412) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 377).fol) (some (Prod.mk (bellAt store table 377) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 377).fol) (some (Prod.mk (bellAt store table 377) (Prod.mk none Sock.dunno))))))

theorem «row377/».nomm_eq : nommOf store table «row377/».row.c = «row377/».nomm := by kernel_rfl

/-- **The first fact of `row377/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row377/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row377/».row.k x) :
    minkR lib gul t x (store.env «row377/».row.f) = nommG lib gul t x «row377/».nomm :=
  «row377/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row377/».row_at row377_checked gul t hx

/-- the formula of row 377: None -/
noncomputable def formula377 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell377_formula : (bellAt store table 377).fol = formula377 := by kernel_rfl

/-- the formula of row 412: None -/
noncomputable def formula412 : Noun := (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) Pill.nh842033b18d94) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3)))))))

@[link_gen] theorem bell412_formula : (bellAt store table 412).fol = formula412 := by kernel_rfl

/-- The row of `row378/`. -/
noncomputable abbrev «row378/».row : Row := row378

theorem «row378/».row_at : table.get 378 = some «row378/».row := by kernel_rfl

/-- The nomm of `row378/`, as the dump has it. -/
noncomputable def «row378/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row378/».nomm_eq : nommOf store table «row378/».row.c = «row378/».nomm := by kernel_rfl

/-- **The first fact of `row378/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row378/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row378/».row.k x) :
    minkR lib gul t x (store.env «row378/».row.f) = nommG lib gul t x «row378/».nomm :=
  «row378/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row378/».row_at row378_checked gul t hx

/-- The row of `row380/`. -/
noncomputable abbrev «row380/».row : Row := row380

theorem «row380/».row_at : table.get 380 = some «row380/».row := by kernel_rfl

/-- The nomm of `row380/`, as the dump has it. -/
noncomputable def «row380/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row380/».nomm_eq : nommOf store table «row380/».row.c = «row380/».nomm := by kernel_rfl

/-- **The first fact of `row380/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row380/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row380/».row.k x) :
    minkR lib gul t x (store.env «row380/».row.f) = nommG lib gul t x «row380/».nomm :=
  «row380/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row380/».row_at row380_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
