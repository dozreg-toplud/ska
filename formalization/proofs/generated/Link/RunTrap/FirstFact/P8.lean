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

/-- The row of `s6/comp/$/laze-sect/$`. -/
noncomputable abbrev «s6/comp/$/laze-sect/$».row : Row := row64

theorem «s6/comp/$/laze-sect/$».row_at : table.get 64 = some «s6/comp/$/laze-sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-sect/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n436)

theorem «s6/comp/$/laze-sect/$».nomm_eq : nommOf store table «s6/comp/$/laze-sect/$».row.c = «s6/comp/$/laze-sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-sect/$».row.f) = nommG lib gul t x «s6/comp/$/laze-sect/$».nomm :=
  «s6/comp/$/laze-sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-sect/$».row_at row64_checked gul t hx

/-- the formula of row 64: s6/comp/$/laze-sect/$ -/
noncomputable def formula64 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x250)))

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s6/comp/$/soft-name/$`. -/
noncomputable abbrev «s6/comp/$/soft-name/$».row : Row := row65

theorem «s6/comp/$/soft-name/$».row_at : table.get 65 = some «s6/comp/$/soft-name/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-name/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-name/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 130046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 102).fol) (some (Prod.mk (bellAt store table 102) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62)))))))

theorem «s6/comp/$/soft-name/$».nomm_eq : nommOf store table «s6/comp/$/soft-name/$».row.c = «s6/comp/$/soft-name/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-name/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-name/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-name/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-name/$».row.f) = nommG lib gul t x «s6/comp/$/soft-name/$».nomm :=
  «s6/comp/$/soft-name/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-name/$».row_at row65_checked gul t hx

/-- the formula of row 65: s6/comp/$/soft-name/$ -/
noncomputable def formula65 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x910)))))

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- The row of `s6/comp/$/soft-new/$`. -/
noncomputable abbrev «s6/comp/$/soft-new/$».row : Row := row66

theorem «s6/comp/$/soft-new/$».row_at : table.get 66 = some «s6/comp/$/soft-new/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-new/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-new/$».nomm : Nomm := (Nomm.n10 1022 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.cons (Nomm.n0 110) (Nomm.cons (Nomm.n0 222) (Nomm.cons (Nomm.n0 446) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 894) (Nomm.cons (Nomm.n0 1790) (Nomm.cons (Nomm.n0 3582) (Nomm.cons (Nomm.n0 7166) (Nomm.cons (Nomm.n0 7167) (Nomm.n1 (A 0))))))))))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 102).fol) (some (Prod.mk (bellAt store table 102) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30))

theorem «s6/comp/$/soft-new/$».nomm_eq : nommOf store table «s6/comp/$/soft-new/$».row.c = «s6/comp/$/soft-new/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-new/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-new/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-new/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-new/$».row.f) = nommG lib gul t x «s6/comp/$/soft-new/$».nomm :=
  «s6/comp/$/soft-new/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-new/$».row_at row66_checked gul t hx

/-- the formula of row 66: s6/comp/$/soft-new/$ -/
noncomputable def formula66 : Noun := (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) x911))) (C (A 0) (A 2))))))))) (C (A 0) (A 30))))

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$/^0/$».row : Row := row67

theorem «s6/comp/$/soft-axes/$/^0/$».row_at : table.get 67 = some «s6/comp/$/soft-axes/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 124)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n447)

theorem «s6/comp/$/soft-axes/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$/^0/$».row.c = «s6/comp/$/soft-axes/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$/^0/$».nomm :=
  «s6/comp/$/soft-axes/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$/^0/$».row_at row67_checked gul t hx

/-- the formula of row 67: s6/comp/$/soft-axes/$/^0/$ -/
noncomputable def formula67 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x196))))

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$».row : Row := row68

theorem «s6/comp/$/soft-axes/$».row_at : table.get 68 = some «s6/comp/$/soft-axes/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x196))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 67).fol) (some (Prod.mk (bellAt store table 67) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-axes/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$».row.c = «s6/comp/$/soft-axes/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$».nomm :=
  «s6/comp/$/soft-axes/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$».row_at row68_checked gul t hx

/-- the formula of row 68: s6/comp/$/soft-axes/$ -/
noncomputable def formula68 : Noun := x197

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- The row of `s6/hinted/$`. -/
noncomputable abbrev «s6/hinted/$».row : Row := row69

theorem «s6/hinted/$».row_at : table.get 69 = some «s6/hinted/$».row := by kernel_rfl

/-- The nomm of `s6/hinted/$`, as the dump has it. -/
noncomputable def «s6/hinted/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)) n458)

theorem «s6/hinted/$».nomm_eq : nommOf store table «s6/hinted/$».row.c = «s6/hinted/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hinted/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hinted/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hinted/$».row.k x) :
    minkR lib gul t x (store.env «s6/hinted/$».row.f) = nommG lib gul t x «s6/hinted/$».nomm :=
  «s6/hinted/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hinted/$».row_at row69_checked gul t hx

/-- the formula of row 69: s6/hinted/$ -/
noncomputable def formula69 : Noun := (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 1) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C Pill.nhed2e9afe1c92 (C (A 6) x921))))))))))

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- the formula of row 104: None -/
noncomputable def formula104 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) x918))))

@[link_gen] theorem bell104_formula : (bellAt store table 104).fol = formula104 := by kernel_rfl

/-- The row of `s6/comp/$/laze-past/$`. -/
noncomputable abbrev «s6/comp/$/laze-past/$».row : Row := row70

theorem «s6/comp/$/laze-past/$».row_at : table.get 70 = some «s6/comp/$/laze-past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past/$».nomm : Nomm := (Nomm.n6 n462 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n463)

theorem «s6/comp/$/laze-past/$».nomm_eq : nommOf store table «s6/comp/$/laze-past/$».row.c = «s6/comp/$/laze-past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past/$».nomm :=
  «s6/comp/$/laze-past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past/$».row_at row70_checked gul t hx

/-- the formula of row 70: s6/comp/$/laze-past/$ -/
noncomputable def formula70 : Noun := (C (A 6) x132)

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row71

theorem «s6/sure-at/$».row_at : table.get 71 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n467 n487)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row71_checked gul t hx

/-- the formula of row 71: s6/sure-at/$ -/
noncomputable def formula71 : Noun := (C (A 6) x310)

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
