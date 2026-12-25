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

/-- The row of `row418/`. -/
noncomputable abbrev «row418/».row : Row := row418

theorem «row418/».row_at : table.get 418 = some «row418/».row := by kernel_rfl

/-- The nomm of `row418/`, as the dump has it. -/
noncomputable def «row418/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 468).fol) (some (Prod.mk (bellAt store table 468) none)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a))) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 467).fol) (some (Prod.mk (bellAt store table 467) none)))))

theorem «row418/».nomm_eq : nommOf store table «row418/».row.c = «row418/».nomm := by kernel_rfl

/-- **The first fact of `row418/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row418/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row418/».row.k x) :
    minkR lib gul t x (store.env «row418/».row.f) = nommG lib gul t x «row418/».nomm :=
  «row418/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row418/».row_at row418_checked gul t hx

/-- the formula of row 467: s13/mole/$ -/
noncomputable def formula467 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) Pill.nhaf95c33bf956)))))

@[link_gen] theorem bell467_formula : (bellAt store table 467).fol = formula467 := by kernel_rfl

/-- the formula of row 468: s13/mole -/
noncomputable def formula468 : Noun := (C (A 7) (C (C (A 9) (C (A 22526) (C (A 0) (A 1)))) (C (A 9) (C (A 22) (C (A 0) (A 1))))))

@[link_gen] theorem bell468_formula : (bellAt store table 468).fol = formula468 := by kernel_rfl

/-- The row of `row421/`. -/
noncomputable abbrev «row421/».row : Row := row421

theorem «row421/».row_at : table.get 421 = some «row421/».row := by kernel_rfl

/-- The nomm of `row421/`, as the dump has it. -/
noncomputable def «row421/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0)))))))))))))))))))))

theorem «row421/».nomm_eq : nommOf store table «row421/».row.c = «row421/».nomm := by kernel_rfl

/-- **The first fact of `row421/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row421/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row421/».row.k x) :
    minkR lib gul t x (store.env «row421/».row.f) = nommG lib gul t x «row421/».nomm :=
  «row421/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row421/».row_at row421_checked gul t hx

/-- the formula of row 421: None -/
noncomputable def formula421 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell421_formula : (bellAt store table 421).fol = formula421 := by kernel_rfl

/-- The row of `row424/`. -/
noncomputable abbrev «row424/».row : Row := row424

theorem «row424/».row_at : table.get 424 = some «row424/».row := by kernel_rfl

/-- The nomm of `row424/`, as the dump has it. -/
noncomputable def «row424/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n1 (A 0)) n2018)

theorem «row424/».nomm_eq : nommOf store table «row424/».row.c = «row424/».nomm := by kernel_rfl

/-- **The first fact of `row424/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row424/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row424/».row.k x) :
    minkR lib gul t x (store.env «row424/».row.f) = nommG lib gul t x «row424/».nomm :=
  «row424/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row424/».row_at row424_checked gul t hx

/-- The row of `row425/`. -/
noncomputable abbrev «row425/».row : Row := row425

theorem «row425/».row_at : table.get 425 = some «row425/».row := by kernel_rfl

/-- The nomm of `row425/`, as the dump has it. -/
noncomputable def «row425/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n2034 (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.purr.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 495).fol) (some (Prod.mk (bellAt store table 495) none))))))

theorem «row425/».nomm_eq : nommOf store table «row425/».row.c = «row425/».nomm := by kernel_rfl

/-- **The first fact of `row425/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row425/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row425/».row.k x) :
    minkR lib gul t x (store.env «row425/».row.f) = nommG lib gul t x «row425/».nomm :=
  «row425/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row425/».row_at row425_checked gul t hx

/-- the formula of row 425: None -/
noncomputable def formula425 : Noun := (C (A 6) x981)

@[link_gen] theorem bell425_formula : (bellAt store table 425).fol = formula425 := by kernel_rfl

/-- the formula of row 495: s10/so/purr/$/^0/$ -/
noncomputable def formula495 : Noun := Pill.so.purr.loop

@[link_gen] theorem bell495_formula : (bellAt store table 495).fol = formula495 := by kernel_rfl

/-- The row of `row429/`. -/
noncomputable abbrev «row429/».row : Row := row429

theorem «row429/».row_at : table.get 429 = some «row429/».row := by kernel_rfl

/-- The nomm of `row429/`, as the dump has it. -/
noncomputable def «row429/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 497).fol) (some (Prod.mk (bellAt store table 497) none))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 429).fol) (some (Prod.mk (bellAt store table 429) none)))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 429).fol) (some (Prod.mk (bellAt store table 429) none)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))

theorem «row429/».nomm_eq : nommOf store table «row429/».row.c = «row429/».nomm := by kernel_rfl

/-- **The first fact of `row429/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row429/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row429/».row.k x) :
    minkR lib gul t x (store.env «row429/».row.f) = nommG lib gul t x «row429/».nomm :=
  «row429/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row429/».row_at row429_checked gul t hx

/-- the formula of row 497: s6/compile-scc-in/$/^7/$/^0/$/^0/$ -/
noncomputable def formula497 : Noun := (C (A 8) x982)

@[link_gen] theorem bell497_formula : (bellAt store table 497).fol = formula497 := by kernel_rfl

/-- The row of `row434/`. -/
noncomputable abbrev «row434/».row : Row := row434

theorem «row434/».row_at : table.get 434 = some «row434/».row := by kernel_rfl

/-- The nomm of `row434/`, as the dump has it. -/
noncomputable def «row434/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n2049)

theorem «row434/».nomm_eq : nommOf store table «row434/».row.c = «row434/».nomm := by kernel_rfl

/-- **The first fact of `row434/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row434/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row434/».row.k x) :
    minkR lib gul t x (store.env «row434/».row.f) = nommG lib gul t x «row434/».nomm :=
  «row434/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row434/».row_at row434_checked gul t hx

/-- the formula of row 501: None -/
noncomputable def formula501 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell501_formula : (bellAt store table 501).fol = formula501 := by kernel_rfl

/-- the formula of row 502: None -/
noncomputable def formula502 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4078)))) (C (C (A 0) (A 0)) (C (A 0) (A 4078))))))) (C (A 7) (C (C (A 10) (C (C (A 8174) (C (A 0) (A 5))) (C (A 0) (A 1)))) x984))))))))

@[link_gen] theorem bell502_formula : (bellAt store table 502).fol = formula502 := by kernel_rfl

/-- The row of `row448/`. -/
noncomputable abbrev «row448/».row : Row := row448

theorem «row448/».row_at : table.get 448 = some «row448/».row := by kernel_rfl

/-- The nomm of `row448/`, as the dump has it. -/
noncomputable def «row448/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) n2058 n2070)

theorem «row448/».nomm_eq : nommOf store table «row448/».row.c = «row448/».nomm := by kernel_rfl

/-- **The first fact of `row448/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row448/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row448/».row.k x) :
    minkR lib gul t x (store.env «row448/».row.f) = nommG lib gul t x «row448/».nomm :=
  «row448/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row448/».row_at row448_checked gul t hx

/-- the formula of row 399: s6/msg-need-ord-kept/$ -/
noncomputable def formula399 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x986)))

@[link_gen] theorem bell399_formula : (bellAt store table 399).fol = formula399 := by kernel_rfl

/-- the formula of row 448: None -/
noncomputable def formula448 : Noun := Pill.nh9633b01e5f36

@[link_gen] theorem bell448_formula : (bellAt store table 448).fol = formula448 := by kernel_rfl

/-- The row of `row490/`. -/
noncomputable abbrev «row490/».row : Row := row490

theorem «row490/».row_at : table.get 490 = some «row490/».row := by kernel_rfl

/-- The nomm of `row490/`, as the dump has it. -/
noncomputable def «row490/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 555).fol) (some (Prod.mk (bellAt store table 555) none))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 490).fol) (some (Prod.mk (bellAt store table 490) none)))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 490).fol) (some (Prod.mk (bellAt store table 490) none)))))

theorem «row490/».nomm_eq : nommOf store table «row490/».row.c = «row490/».nomm := by kernel_rfl

/-- **The first fact of `row490/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row490/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row490/».row.k x) :
    minkR lib gul t x (store.env «row490/».row.f) = nommG lib gul t x «row490/».nomm :=
  «row490/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row490/».row_at row490_checked gul t hx

/-- the formula of row 490: None -/
noncomputable def formula490 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell490_formula : (bellAt store table 490).fol = formula490 := by kernel_rfl

/-- the formula of row 555: s6/scc-of/$/^1/$/^0/$ -/
noncomputable def formula555 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 124)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell555_formula : (bellAt store table 555).fol = formula555 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
