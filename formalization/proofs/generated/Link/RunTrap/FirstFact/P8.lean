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

/-- The row of `s6/comp/$/soft-axes/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$/^0/$».row : Row := row64

theorem «s6/comp/$/soft-axes/$/^0/$».row_at : table.get 64 = some «s6/comp/$/soft-axes/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 124)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n465)

theorem «s6/comp/$/soft-axes/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$/^0/$».row.c = «s6/comp/$/soft-axes/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$/^0/$».nomm :=
  «s6/comp/$/soft-axes/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$/^0/$».row_at row64_checked gul t hx

/-- the formula of row 64: s6/comp/$/soft-axes/$/^0/$ -/
noncomputable def formula64 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x677))))

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$».row : Row := row65

theorem «s6/comp/$/soft-axes/$».row_at : table.get 65 = some «s6/comp/$/soft-axes/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x677))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 64).fol) (some (Prod.mk (bellAt store table 64) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-axes/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$».row.c = «s6/comp/$/soft-axes/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$».nomm :=
  «s6/comp/$/soft-axes/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$».row_at row65_checked gul t hx

/-- the formula of row 65: s6/comp/$/soft-axes/$ -/
noncomputable def formula65 : Noun := x678

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- The row of `s6/hinted/$`. -/
noncomputable abbrev «s6/hinted/$».row : Row := row66

theorem «s6/hinted/$».row_at : table.get 66 = some «s6/hinted/$».row := by kernel_rfl

/-- The nomm of `s6/hinted/$`, as the dump has it. -/
noncomputable def «s6/hinted/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)) n479)

theorem «s6/hinted/$».nomm_eq : nommOf store table «s6/hinted/$».row.c = «s6/hinted/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hinted/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hinted/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hinted/$».row.k x) :
    minkR lib gul t x (store.env «s6/hinted/$».row.f) = nommG lib gul t x «s6/hinted/$».nomm :=
  «s6/hinted/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hinted/$».row_at row66_checked gul t hx

/-- the formula of row 66: s6/hinted/$ -/
noncomputable def formula66 : Noun := (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 1) (A 1)) x688))))))

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 94: None -/
noncomputable def formula94 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) (C Pill.nh9250d6a469a5 x684))))))))

@[link_gen] theorem bell94_formula : (bellAt store table 94).fol = formula94 := by kernel_rfl

/-- The row of `s6/comp/$/laze-past/$`. -/
noncomputable abbrev «s6/comp/$/laze-past/$».row : Row := row67

theorem «s6/comp/$/laze-past/$».row_at : table.get 67 = some «s6/comp/$/laze-past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past/$».nomm : Nomm := (Nomm.n6 n484 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n485)

theorem «s6/comp/$/laze-past/$».nomm_eq : nommOf store table «s6/comp/$/laze-past/$».row.c = «s6/comp/$/laze-past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past/$».nomm :=
  «s6/comp/$/laze-past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past/$».row_at row67_checked gul t hx

/-- the formula of row 67: s6/comp/$/laze-past/$ -/
noncomputable def formula67 : Noun := (C (A 6) x690)

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row68

theorem «s6/sure-at/$».row_at : table.get 68 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n491 n511)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row68_checked gul t hx

/-- the formula of row 68: s6/sure-at/$ -/
noncomputable def formula68 : Noun := (C (A 6) x696)

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- The row of `s6/need-soft/$`. -/
noncomputable abbrev «s6/need-soft/$».row : Row := row69

theorem «s6/need-soft/$».row_at : table.get 69 = some «s6/need-soft/$».row := by kernel_rfl

/-- The nomm of `s6/need-soft/$`, as the dump has it. -/
noncomputable def «s6/need-soft/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)))) (Nomm.n1 (A 1)) n531)

theorem «s6/need-soft/$».nomm_eq : nommOf store table «s6/need-soft/$».row.c = «s6/need-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-soft/$».row.f) = nommG lib gul t x «s6/need-soft/$».nomm :=
  «s6/need-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-soft/$».row_at row69_checked gul t hx

/-- the formula of row 69: s6/need-soft/$ -/
noncomputable def formula69 : Noun := (C (A 6) x699)

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `s6/none-equivalent/$`. -/
noncomputable abbrev «s6/none-equivalent/$».row : Row := row70

theorem «s6/none-equivalent/$».row_at : table.get 70 = some «s6/none-equivalent/$».row := by kernel_rfl

/-- The nomm of `s6/none-equivalent/$`, as the dump has it. -/
noncomputable def «s6/none-equivalent/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x590)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 31)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 207).fol) (some (Prod.mk (bellAt store table 207) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/none-equivalent/$».nomm_eq : nommOf store table «s6/none-equivalent/$».row.c = «s6/none-equivalent/$».nomm := by kernel_rfl

/-- **The first fact of `s6/none-equivalent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/none-equivalent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/none-equivalent/$».row.k x) :
    minkR lib gul t x (store.env «s6/none-equivalent/$».row.f) = nommG lib gul t x «s6/none-equivalent/$».nomm :=
  «s6/none-equivalent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/none-equivalent/$».row_at row70_checked gul t hx

/-- the formula of row 70: s6/none-equivalent/$ -/
noncomputable def formula70 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x700) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- the formula of row 207: s15/levy/$ -/
noncomputable def formula207 : Noun := Pill.levy.battery

@[link_gen] theorem bell207_formula : (bellAt store table 207).fol = formula207 := by kernel_rfl

/-- The row of `s6/comp/$/laze-none-equivalent/$`. -/
noncomputable abbrev «s6/comp/$/laze-none-equivalent/$».row : Row := row71

theorem «s6/comp/$/laze-none-equivalent/$».row_at : table.get 71 = some «s6/comp/$/laze-none-equivalent/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-none-equivalent/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-none-equivalent/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x590)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 511)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 208).fol) (some (Prod.mk (bellAt store table 208) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/comp/$/laze-none-equivalent/$».nomm_eq : nommOf store table «s6/comp/$/laze-none-equivalent/$».row.c = «s6/comp/$/laze-none-equivalent/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-none-equivalent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-none-equivalent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-none-equivalent/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-none-equivalent/$».row.f) = nommG lib gul t x «s6/comp/$/laze-none-equivalent/$».nomm :=
  «s6/comp/$/laze-none-equivalent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-none-equivalent/$».row_at row71_checked gul t hx

/-- the formula of row 71: s6/comp/$/laze-none-equivalent/$ -/
noncomputable def formula71 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x701) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- the formula of row 208: s15/levy/$ -/
noncomputable def formula208 : Noun := Pill.levy.battery

@[link_gen] theorem bell208_formula : (bellAt store table 208).fol = formula208 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
