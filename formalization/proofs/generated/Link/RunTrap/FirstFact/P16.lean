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

/-- The row of `s6/look-ord/$`. -/
noncomputable abbrev «s6/look-ord/$».row : Row := row128

theorem «s6/look-ord/$».row_at : table.get 128 = some «s6/look-ord/$».row := by kernel_rfl

/-- The nomm of `s6/look-ord/$`, as the dump has it. -/
noncomputable def «s6/look-ord/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x637))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x876))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 238).fol) (some (Prod.mk (bellAt store table 238) (Prod.mk none Sock.dunno))))))

theorem «s6/look-ord/$».nomm_eq : nommOf store table «s6/look-ord/$».row.c = «s6/look-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/look-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/look-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/look-ord/$».row.f) = nommG lib gul t x «s6/look-ord/$».nomm :=
  «s6/look-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/look-ord/$».row_at row128_checked gul t hx

/-- the formula of row 128: s6/look-ord/$ -/
noncomputable def formula128 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x877)))))

@[link_gen] theorem bell128_formula : (bellAt store table 128).fol = formula128 := by kernel_rfl

/-- the formula of row 238: s15/roll/$ -/
noncomputable def formula238 : Noun := Pill.roll.battery

@[link_gen] theorem bell238_formula : (bellAt store table 238).fol = formula238 := by kernel_rfl

/-- The row of `s6/movable/$`. -/
noncomputable abbrev «s6/movable/$».row : Row := row129

theorem «s6/movable/$».row_at : table.get 129 = some «s6/movable/$».row := by kernel_rfl

/-- The nomm of `s6/movable/$`, as the dump has it. -/
noncomputable def «s6/movable/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) n1650)

theorem «s6/movable/$».nomm_eq : nommOf store table «s6/movable/$».row.c = «s6/movable/$».nomm := by kernel_rfl

/-- **The first fact of `s6/movable/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/movable/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/movable/$».row.k x) :
    minkR lib gul t x (store.env «s6/movable/$».row.f) = nommG lib gul t x «s6/movable/$».nomm :=
  «s6/movable/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/movable/$».row_at row129_checked gul t hx

/-- the formula of row 129: s6/movable/$ -/
noncomputable def formula129 : Noun := (C (A 6) x880)

@[link_gen] theorem bell129_formula : (bellAt store table 129).fol = formula129 := by kernel_rfl

/-- The row of `s6/comp/$/copy-tag/$`. -/
noncomputable abbrev «s6/comp/$/copy-tag/$».row : Row := row130

theorem «s6/comp/$/copy-tag/$».row_at : table.get 130 = some «s6/comp/$/copy-tag/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-tag/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-tag/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n1656)

theorem «s6/comp/$/copy-tag/$».nomm_eq : nommOf store table «s6/comp/$/copy-tag/$».row.c = «s6/comp/$/copy-tag/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-tag/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-tag/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-tag/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-tag/$».row.f) = nommG lib gul t x «s6/comp/$/copy-tag/$».nomm :=
  «s6/comp/$/copy-tag/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-tag/$».row_at row130_checked gul t hx

/-- the formula of row 130: s6/comp/$/copy-tag/$ -/
noncomputable def formula130 : Noun := Pill.comp.copy_tag.battery

@[link_gen] theorem bell130_formula : (bellAt store table 130).fol = formula130 := by kernel_rfl

/-- the formula of row 239: s15/turn/$ -/
noncomputable def formula239 : Noun := Pill.turn.battery

@[link_gen] theorem bell239_formula : (bellAt store table 239).fol = formula239 := by kernel_rfl

/-- the formula of row 240: None -/
noncomputable def formula240 : Noun := Pill.by.gas.battery

@[link_gen] theorem bell240_formula : (bellAt store table 240).fol = formula240 := by kernel_rfl

/-- The row of `s6/comp/$/meet-moves/$`. -/
noncomputable abbrev «s6/comp/$/meet-moves/$».row : Row := row131

theorem «s6/comp/$/meet-moves/$».row_at : table.get 131 = some «s6/comp/$/meet-moves/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-moves/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-moves/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 54)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) n1684)

theorem «s6/comp/$/meet-moves/$».nomm_eq : nommOf store table «s6/comp/$/meet-moves/$».row.c = «s6/comp/$/meet-moves/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-moves/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-moves/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-moves/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-moves/$».row.f) = nommG lib gul t x «s6/comp/$/meet-moves/$».nomm :=
  «s6/comp/$/meet-moves/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-moves/$».row_at row131_checked gul t hx

/-- the formula of row 131: s6/comp/$/meet-moves/$ -/
noncomputable def formula131 : Noun := (C (A 6) x881)

@[link_gen] theorem bell131_formula : (bellAt store table 131).fol = formula131 := by kernel_rfl

/-- The row of `s6/comp/$/meet-lax/$`. -/
noncomputable abbrev «s6/comp/$/meet-lax/$».row : Row := row132

theorem «s6/comp/$/meet-lax/$».row_at : table.get 132 = some «s6/comp/$/meet-lax/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-lax/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-lax/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n1723 (Nomm.n0 0))

theorem «s6/comp/$/meet-lax/$».nomm_eq : nommOf store table «s6/comp/$/meet-lax/$».row.c = «s6/comp/$/meet-lax/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-lax/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-lax/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-lax/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-lax/$».row.f) = nommG lib gul t x «s6/comp/$/meet-lax/$».nomm :=
  «s6/comp/$/meet-lax/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-lax/$».row_at row132_checked gul t hx

/-- the formula of row 132: s6/comp/$/meet-lax/$ -/
noncomputable def formula132 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x898))) (C (A 0) (A 0)))))

@[link_gen] theorem bell132_formula : (bellAt store table 132).fol = formula132 := by kernel_rfl

/-- the formula of row 134: s6/comp/$/meet/$ -/
noncomputable def formula134 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x882) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x883))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x890))))))))

@[link_gen] theorem bell134_formula : (bellAt store table 134).fol = formula134 := by kernel_rfl

/-- The row of `s6/comp/$/whole-into/$`. -/
noncomputable abbrev «s6/comp/$/whole-into/$».row : Row := row133

theorem «s6/comp/$/whole-into/$».row_at : table.get 133 = some «s6/comp/$/whole-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-into/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n11d 1851876717 (Nomm.n1 (A 478996186023041499621495)) (Nomm.n0 0) (store.env 2)) n1741)

theorem «s6/comp/$/whole-into/$».nomm_eq : nommOf store table «s6/comp/$/whole-into/$».row.c = «s6/comp/$/whole-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-into/$».row.f) = nommG lib gul t x «s6/comp/$/whole-into/$».nomm :=
  «s6/comp/$/whole-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-into/$».row_at row133_checked gul t hx

/-- the formula of row 133: s6/comp/$/whole-into/$ -/
noncomputable def formula133 : Noun := (C (A 6) x905)

@[link_gen] theorem bell133_formula : (bellAt store table 133).fol = formula133 := by kernel_rfl

/-- The row of `s6/comp/$/meet/$`. -/
noncomputable abbrev «s6/comp/$/meet/$».row : Row := row134

theorem «s6/comp/$/meet/$».row_at : table.get 134 = some «s6/comp/$/meet/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 54)) (Nomm.n0 30) n1768)

theorem «s6/comp/$/meet/$».nomm_eq : nommOf store table «s6/comp/$/meet/$».row.c = «s6/comp/$/meet/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet/$».row.f) = nommG lib gul t x «s6/comp/$/meet/$».nomm :=
  «s6/comp/$/meet/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet/$».row_at row134_checked gul t hx

/-- The row of `s6/comp/$/lazy-soft-ok/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lazy-soft-ok/$/^0/$».row : Row := row135

theorem «s6/comp/$/lazy-soft-ok/$/^0/$».row_at : table.get 135 = some «s6/comp/$/lazy-soft-ok/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-soft-ok/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-soft-ok/$/^0/$».nomm : Nomm := (Nomm.n6 n1769 (Nomm.n1 (A 0)) n1772)

theorem «s6/comp/$/lazy-soft-ok/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lazy-soft-ok/$/^0/$».row.c = «s6/comp/$/lazy-soft-ok/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-soft-ok/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-soft-ok/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-soft-ok/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-soft-ok/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-soft-ok/$/^0/$».nomm :=
  «s6/comp/$/lazy-soft-ok/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-soft-ok/$/^0/$».row_at row135_checked gul t hx

/-- the formula of row 135: s6/comp/$/lazy-soft-ok/$/^0/$ -/
noncomputable def formula135 : Noun := (C (A 6) x907)

@[link_gen] theorem bell135_formula : (bellAt store table 135).fol = formula135 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
