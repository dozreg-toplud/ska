import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-need/$ s6/comp/$/nary-shape/$ s6/comp/$/local-sure/$ s6/lay-fits/$ s6/lay-fits-local/$ s6/bake-need-ord/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ s6/comp/$/laze-past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/soft-make/$ s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$+ s6/comp/$/into-need/$/^0/$+ s6/comp/$/into-need/$+ s6/comp/$/into-sure/$/^0/$+ s6/comp/$/into-sure/$+ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/look-ord/$+ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `s6/comp/$/laze-side/$`. -/
noncomputable abbrev «s6/comp/$/laze-side/$».row : Row := row56

theorem «s6/comp/$/laze-side/$».row_at : table.get 56 = some «s6/comp/$/laze-side/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-side/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-side/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 118) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n1 (A 0)))) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 239) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 60)) (C (A 0) (A 122))) (C (A 0) (A 26)))) (C (A 0) (A 6))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 224).fol) (some (Prod.mk (bellAt store table 224) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 176).fol) (some (Prod.mk (bellAt store table 176) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-side/$».nomm_eq : nommOf store table «s6/comp/$/laze-side/$».row.c = «s6/comp/$/laze-side/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-side/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-side/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-side/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-side/$».row.f) = nommG lib gul t x «s6/comp/$/laze-side/$».nomm :=
  «s6/comp/$/laze-side/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-side/$».row_at row56_checked gul t hx

/-- the formula of row 56: s6/comp/$/laze-side/$ -/
noncomputable def formula56 : Noun := (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s6/comp/$/laze-sect/$`. -/
noncomputable abbrev «s6/comp/$/laze-sect/$».row : Row := row57

theorem «s6/comp/$/laze-sect/$».row_at : table.get 57 = some «s6/comp/$/laze-sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-sect/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n428)

theorem «s6/comp/$/laze-sect/$».nomm_eq : nommOf store table «s6/comp/$/laze-sect/$».row.c = «s6/comp/$/laze-sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-sect/$».row.f) = nommG lib gul t x «s6/comp/$/laze-sect/$».nomm :=
  «s6/comp/$/laze-sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-sect/$».row_at row57_checked gul t hx

/-- the formula of row 57: s6/comp/$/laze-sect/$ -/
noncomputable def formula57 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x691)))

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- The row of `s6/comp/$/soft-name/$`. -/
noncomputable abbrev «s6/comp/$/soft-name/$».row : Row := row58

theorem «s6/comp/$/soft-name/$».row_at : table.get 58 = some «s6/comp/$/soft-name/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-name/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-name/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 130046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 152).fol) (some (Prod.mk (bellAt store table 152) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62)))))))

theorem «s6/comp/$/soft-name/$».nomm_eq : nommOf store table «s6/comp/$/soft-name/$».row.c = «s6/comp/$/soft-name/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-name/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-name/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-name/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-name/$».row.f) = nommG lib gul t x «s6/comp/$/soft-name/$».nomm :=
  «s6/comp/$/soft-name/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-name/$».row_at row58_checked gul t hx

/-- the formula of row 58: s6/comp/$/soft-name/$ -/
noncomputable def formula58 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x692)))))

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- The row of `s6/comp/$/soft-new/$`. -/
noncomputable abbrev «s6/comp/$/soft-new/$».row : Row := row59

theorem «s6/comp/$/soft-new/$».row_at : table.get 59 = some «s6/comp/$/soft-new/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-new/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-new/$».nomm : Nomm := (Nomm.n10 1022 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.cons (Nomm.n0 110) (Nomm.cons (Nomm.n0 222) (Nomm.cons (Nomm.n0 446) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 894) (Nomm.cons (Nomm.n0 1790) (Nomm.cons (Nomm.n0 3582) (Nomm.cons (Nomm.n0 3583) (Nomm.n1 (A 0)))))))))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 152).fol) (some (Prod.mk (bellAt store table 152) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30))

theorem «s6/comp/$/soft-new/$».nomm_eq : nommOf store table «s6/comp/$/soft-new/$».row.c = «s6/comp/$/soft-new/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-new/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-new/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-new/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-new/$».row.f) = nommG lib gul t x «s6/comp/$/soft-new/$».nomm :=
  «s6/comp/$/soft-new/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-new/$».row_at row59_checked gul t hx

/-- the formula of row 59: s6/comp/$/soft-new/$ -/
noncomputable def formula59 : Noun := (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) x693)) (C (A 0) (A 2))))))))) (C (A 0) (A 30))))

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$/^0/$».row : Row := row60

theorem «s6/comp/$/soft-axes/$/^0/$».row_at : table.get 60 = some «s6/comp/$/soft-axes/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 124)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n442)

theorem «s6/comp/$/soft-axes/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$/^0/$».row.c = «s6/comp/$/soft-axes/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$/^0/$».nomm :=
  «s6/comp/$/soft-axes/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$/^0/$».row_at row60_checked gul t hx

/-- the formula of row 60: s6/comp/$/soft-axes/$/^0/$ -/
noncomputable def formula60 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x69))))

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$».row : Row := row61

theorem «s6/comp/$/soft-axes/$».row_at : table.get 61 = some «s6/comp/$/soft-axes/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x69))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 60).fol) (some (Prod.mk (bellAt store table 60) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-axes/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$».row.c = «s6/comp/$/soft-axes/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$».nomm :=
  «s6/comp/$/soft-axes/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$».row_at row61_checked gul t hx

/-- the formula of row 61: s6/comp/$/soft-axes/$ -/
noncomputable def formula61 : Noun := x70

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- The row of `s6/hinted/$`. -/
noncomputable abbrev «s6/hinted/$».row : Row := row62

theorem «s6/hinted/$».row_at : table.get 62 = some «s6/hinted/$».row := by kernel_rfl

/-- The nomm of `s6/hinted/$`, as the dump has it. -/
noncomputable def «s6/hinted/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)) n453)

theorem «s6/hinted/$».nomm_eq : nommOf store table «s6/hinted/$».row.c = «s6/hinted/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hinted/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hinted/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hinted/$».row.k x) :
    minkR lib gul t x (store.env «s6/hinted/$».row.f) = nommG lib gul t x «s6/hinted/$».nomm :=
  «s6/hinted/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hinted/$».row_at row62_checked gul t hx

/-- the formula of row 62: s6/hinted/$ -/
noncomputable def formula62 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x703))

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- the formula of row 158: None -/
noncomputable def formula158 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x700)))))))

@[link_gen] theorem bell158_formula : (bellAt store table 158).fol = formula158 := by kernel_rfl

/-- The row of `s6/comp/$/laze-past/$`. -/
noncomputable abbrev «s6/comp/$/laze-past/$».row : Row := row63

theorem «s6/comp/$/laze-past/$».row_at : table.get 63 = some «s6/comp/$/laze-past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past/$».nomm : Nomm := (Nomm.n6 n457 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n458)

theorem «s6/comp/$/laze-past/$».nomm_eq : nommOf store table «s6/comp/$/laze-past/$».row.c = «s6/comp/$/laze-past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past/$».nomm :=
  «s6/comp/$/laze-past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past/$».row_at row63_checked gul t hx

/-- the formula of row 63: s6/comp/$/laze-past/$ -/
noncomputable def formula63 : Noun := (C (A 6) x705)

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
