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

/-- The row of `s6/comp/$/soft-split/$`. -/
noncomputable abbrev «s6/comp/$/soft-split/$».row : Row := row345

theorem «s6/comp/$/soft-split/$».row_at : table.get 345 = some «s6/comp/$/soft-split/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-split/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-split/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 76).fol) (some (Prod.mk (bellAt store table 76) (Prod.mk none Sock.dunno)))))) n1321 (Nomm.n0 0))

theorem «s6/comp/$/soft-split/$».nomm_eq : nommOf store table «s6/comp/$/soft-split/$».row.c = «s6/comp/$/soft-split/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-split/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-split/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-split/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-split/$».row.f) = nommG lib gul t x «s6/comp/$/soft-split/$».nomm :=
  «s6/comp/$/soft-split/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-split/$».row_at row345_checked gul t hx

/-- the formula of row 345: s6/comp/$/soft-split/$ -/
noncomputable def formula345 : Noun := (C (A 6) x797)

@[link_gen] theorem bell345_formula : (bellAt store table 345).fol = formula345 := by kernel_rfl

/-- The row of `s6/comp/$/split/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/split/$/^0/$».row : Row := row272

theorem «s6/comp/$/split/$/^0/$».row_at : table.get 272 = some «s6/comp/$/split/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n1329)

theorem «s6/comp/$/split/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/split/$/^0/$».row.c = «s6/comp/$/split/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/split/$/^0/$».nomm :=
  «s6/comp/$/split/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split/$/^0/$».row_at row272_checked gul t hx

/-- the formula of row 272: s6/comp/$/split/$/^0/$ -/
noncomputable def formula272 : Noun := (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x799)))

@[link_gen] theorem bell272_formula : (bellAt store table 272).fol = formula272 := by kernel_rfl

/-- The row of `s6/comp/$/split/$`. -/
noncomputable abbrev «s6/comp/$/split/$».row : Row := row138

theorem «s6/comp/$/split/$».row_at : table.get 138 = some «s6/comp/$/split/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1349)

theorem «s6/comp/$/split/$».nomm_eq : nommOf store table «s6/comp/$/split/$».row.c = «s6/comp/$/split/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split/$».row.f) = nommG lib gul t x «s6/comp/$/split/$».nomm :=
  «s6/comp/$/split/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split/$».row_at row138_checked gul t hx

/-- the formula of row 144: s15/zing/$ -/
noncomputable def formula144 : Noun := Pill.zing.battery

@[link_gen] theorem bell144_formula : (bellAt store table 144).fol = formula144 := by kernel_rfl

/-- the formula of row 146: s6/spin-split -/
noncomputable def formula146 : Noun := (C (A 8) x802)

@[link_gen] theorem bell146_formula : (bellAt store table 146).fol = formula146 := by kernel_rfl

/-- the formula of row 161: s6/spin-split/$ -/
noncomputable def formula161 : Noun := (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x801))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell161_formula : (bellAt store table 161).fol = formula161 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$/^0/$/^0/$».row : Row := row499

theorem «s6/comp/$/into-need/$/^0/$/^0/$».row_at : table.get 499 = some «s6/comp/$/into-need/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n0 24) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))))

theorem «s6/comp/$/into-need/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$/^0/$/^0/$».row.c = «s6/comp/$/into-need/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$/^0/$/^0/$».nomm :=
  «s6/comp/$/into-need/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$/^0/$/^0/$».row_at row499_checked gul t hx

/-- the formula of row 499: s6/comp/$/into-need/$/^0/$/^0/$ -/
noncomputable def formula499 : Noun := (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) Pill.comp.ha96cc1666cc0)))))

@[link_gen] theorem bell499_formula : (bellAt store table 499).fol = formula499 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$/^0/$».row : Row := row325

theorem «s6/comp/$/into-need/$/^0/$».row_at : table.get 325 = some «s6/comp/$/into-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 124)) n1353 n1366)

theorem «s6/comp/$/into-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$/^0/$».row.c = «s6/comp/$/into-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$/^0/$».nomm :=
  «s6/comp/$/into-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$/^0/$».row_at row325_checked gul t hx

/-- the formula of row 325: s6/comp/$/into-need/$/^0/$ -/
noncomputable def formula325 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x804) (C (A 8) Pill.comp.h0751514f6fa1))))

@[link_gen] theorem bell325_formula : (bellAt store table 325).fol = formula325 := by kernel_rfl

/-- the formula of row 379: s15/roll/$ -/
noncomputable def formula379 : Noun := Pill.roll.battery

@[link_gen] theorem bell379_formula : (bellAt store table 379).fol = formula379 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$».row : Row := row246

theorem «s6/comp/$/into-need/$».row_at : table.get 246 = some «s6/comp/$/into-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.n0 30)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x804) (C (A 8) Pill.comp.h0751514f6fa1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 325).fol) (some (Prod.mk (bellAt store table 325) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/into-need/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$».row.c = «s6/comp/$/into-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$».nomm :=
  «s6/comp/$/into-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$».row_at row246_checked gul t hx

/-- the formula of row 246: s6/comp/$/into-need/$ -/
noncomputable def formula246 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x805)))))

@[link_gen] theorem bell246_formula : (bellAt store table 246).fol = formula246 := by kernel_rfl

/-- The row of `s6/comp/$/into-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-sure/$/^0/$».row : Row := row378

theorem «s6/comp/$/into-sure/$/^0/$».row_at : table.get 378 = some «s6/comp/$/into-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 60)) (Nomm.n0 0) n1373)

theorem «s6/comp/$/into-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-sure/$/^0/$».row.c = «s6/comp/$/into-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-sure/$/^0/$».nomm :=
  «s6/comp/$/into-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-sure/$/^0/$».row_at row378_checked gul t hx

/-- the formula of row 378: s6/comp/$/into-sure/$/^0/$ -/
noncomputable def formula378 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.h91fd02383e0a)))

@[link_gen] theorem bell378_formula : (bellAt store table 378).fol = formula378 := by kernel_rfl

/-- The row of `s6/comp/$/into-sure/$`. -/
noncomputable abbrev «s6/comp/$/into-sure/$».row : Row := row145

theorem «s6/comp/$/into-sure/$».row_at : table.get 145 = some «s6/comp/$/into-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-sure/$».nomm : Nomm := (Nomm.n7 n1377 n1378)

theorem «s6/comp/$/into-sure/$».nomm_eq : nommOf store table «s6/comp/$/into-sure/$».row.c = «s6/comp/$/into-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-sure/$».row.f) = nommG lib gul t x «s6/comp/$/into-sure/$».nomm :=
  «s6/comp/$/into-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-sure/$».row_at row145_checked gul t hx

/-- the formula of row 145: s6/comp/$/into-sure/$ -/
noncomputable def formula145 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x806) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x807)))))

@[link_gen] theorem bell145_formula : (bellAt store table 145).fol = formula145 := by kernel_rfl

/-- the formula of row 245: s15/roll/$ -/
noncomputable def formula245 : Noun := Pill.roll.battery

@[link_gen] theorem bell245_formula : (bellAt store table 245).fol = formula245 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
