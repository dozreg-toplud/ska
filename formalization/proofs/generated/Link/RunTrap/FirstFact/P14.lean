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

/-- The row of `s6/comp/$/walk-lazy`. -/
noncomputable abbrev «s6/comp/$/walk-lazy».row : Row := row112

theorem «s6/comp/$/walk-lazy».row_at : table.get 112 = some «s6/comp/$/walk-lazy».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy».nomm : Nomm := (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 108).fol) (some (Prod.mk (bellAt store table 108) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))) (Nomm.n0 6)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 15))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x831) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4)))

theorem «s6/comp/$/walk-lazy».nomm_eq : nommOf store table «s6/comp/$/walk-lazy».row.c = «s6/comp/$/walk-lazy».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy».nomm :=
  «s6/comp/$/walk-lazy».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy».row_at row112_checked gul t hx

/-- the formula of row 112: s6/comp/$/walk-lazy -/
noncomputable def formula112 : Noun := (C (A 7) (C (C (A 8) x832) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1))))))

@[link_gen] theorem bell112_formula : (bellAt store table 112).fol = formula112 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#1`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#1».row : Row := row113

theorem «s6/comp/$/walk-lazy/$#1».row_at : table.get 113 = some «s6/comp/$/walk-lazy/$#1».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#1`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#1».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 117).fol) (some (Prod.mk (bellAt store table 117) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 188).fol) (some (Prod.mk (bellAt store table 188) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#1».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#1».row.c = «s6/comp/$/walk-lazy/$#1».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#1`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#1».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#1».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#1».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#1».nomm :=
  «s6/comp/$/walk-lazy/$#1».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#1».row_at row113_checked gul t hx

/-- the formula of row 113: s6/comp/$/walk-lazy/$#1 -/
noncomputable def formula113 : Noun := x831

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

/-- the formula of row 117: s6/comp/$/kern/$/^0/$ -/
noncomputable def formula117 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x838))) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell117_formula : (bellAt store table 117).fol = formula117 := by kernel_rfl

/-- the formula of row 188: s15/roll/$ -/
noncomputable def formula188 : Noun := Pill.roll.battery

@[link_gen] theorem bell188_formula : (bellAt store table 188).fol = formula188 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#2`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#2».row : Row := row114

theorem «s6/comp/$/walk-lazy/$#2».row_at : table.get 114 = some «s6/comp/$/walk-lazy/$#2».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#2`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#2».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 124).fol) (some (Prod.mk (bellAt store table 124) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 189).fol) (some (Prod.mk (bellAt store table 189) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#2».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#2».row.c = «s6/comp/$/walk-lazy/$#2».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#2`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#2».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#2».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#2».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#2».nomm :=
  «s6/comp/$/walk-lazy/$#2».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#2».row_at row114_checked gul t hx

/-- the formula of row 114: s6/comp/$/walk-lazy/$#2 -/
noncomputable def formula114 : Noun := x831

@[link_gen] theorem bell114_formula : (bellAt store table 114).fol = formula114 := by kernel_rfl

/-- the formula of row 124: s6/comp/$/collapse-lazy-atom/$/^0/$ -/
noncomputable def formula124 : Noun := (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x848)))

@[link_gen] theorem bell124_formula : (bellAt store table 124).fol = formula124 := by kernel_rfl

/-- the formula of row 189: s15/roll/$ -/
noncomputable def formula189 : Noun := Pill.roll.battery

@[link_gen] theorem bell189_formula : (bellAt store table 189).fol = formula189 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#3`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#3».row : Row := row115

theorem «s6/comp/$/walk-lazy/$#3».row_at : table.get 115 = some «s6/comp/$/walk-lazy/$#3».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#3`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#3».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 145).fol) (some (Prod.mk (bellAt store table 145) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 190).fol) (some (Prod.mk (bellAt store table 190) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#3».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#3».row.c = «s6/comp/$/walk-lazy/$#3».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#3`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#3».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#3».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#3».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#3».nomm :=
  «s6/comp/$/walk-lazy/$#3».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#3».row_at row115_checked gul t hx

/-- the formula of row 115: s6/comp/$/walk-lazy/$#3 -/
noncomputable def formula115 : Noun := x831

@[link_gen] theorem bell115_formula : (bellAt store table 115).fol = formula115 := by kernel_rfl

/-- the formula of row 145: s6/comp/$/lerf/$/^0/$ -/
noncomputable def formula145 : Noun := (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x854)))

@[link_gen] theorem bell145_formula : (bellAt store table 145).fol = formula145 := by kernel_rfl

/-- the formula of row 190: s15/roll/$ -/
noncomputable def formula190 : Noun := Pill.roll.battery

@[link_gen] theorem bell190_formula : (bellAt store table 190).fol = formula190 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#4`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#4».row : Row := row116

theorem «s6/comp/$/walk-lazy/$#4».row_at : table.get 116 = some «s6/comp/$/walk-lazy/$#4».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#4`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#4».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 122).fol) (some (Prod.mk (bellAt store table 122) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 191).fol) (some (Prod.mk (bellAt store table 191) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#4».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#4».row.c = «s6/comp/$/walk-lazy/$#4».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#4`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#4».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#4».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#4».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#4».nomm :=
  «s6/comp/$/walk-lazy/$#4».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#4».row_at row116_checked gul t hx

/-- the formula of row 116: s6/comp/$/walk-lazy/$#4 -/
noncomputable def formula116 : Noun := x831

@[link_gen] theorem bell116_formula : (bellAt store table 116).fol = formula116 := by kernel_rfl

/-- the formula of row 122: s6/comp/$/mede/$/^0/$ -/
noncomputable def formula122 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x863) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell122_formula : (bellAt store table 122).fol = formula122 := by kernel_rfl

/-- the formula of row 191: s15/roll/$ -/
noncomputable def formula191 : Noun := Pill.roll.battery

@[link_gen] theorem bell191_formula : (bellAt store table 191).fol = formula191 := by kernel_rfl

/-- The row of `s6/comp/$/kern/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/kern/$/^0/$».row : Row := row117

theorem «s6/comp/$/kern/$/^0/$».row_at : table.get 117 = some «s6/comp/$/kern/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 27) (Nomm.n0 1)) n1530)

theorem «s6/comp/$/kern/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/kern/$/^0/$».row.c = «s6/comp/$/kern/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/kern/$/^0/$».nomm :=
  «s6/comp/$/kern/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern/$/^0/$».row_at row117_checked gul t hx

/-- The row of `s6/comp/$/kern/$`. -/
noncomputable abbrev «s6/comp/$/kern/$».row : Row := row118

theorem «s6/comp/$/kern/$».row_at : table.get 118 = some «s6/comp/$/kern/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 2) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 112).fol) (some (Prod.mk (bellAt store table 112) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 61) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x838))) (C (A 0) (A 0)))))))))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 113).fol) (some (Prod.mk (bellAt store table 113) (Prod.mk none Sock.dunno))))))))))))

theorem «s6/comp/$/kern/$».nomm_eq : nommOf store table «s6/comp/$/kern/$».row.c = «s6/comp/$/kern/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern/$».row.f) = nommG lib gul t x «s6/comp/$/kern/$».nomm :=
  «s6/comp/$/kern/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern/$».row_at row118_checked gul t hx

/-- the formula of row 118: s6/comp/$/kern/$ -/
noncomputable def formula118 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x865)))))))

@[link_gen] theorem bell118_formula : (bellAt store table 118).fol = formula118 := by kernel_rfl

/-- The row of `s6/comp/$/kerf/$`. -/
noncomputable abbrev «s6/comp/$/kerf/$».row : Row := row119

theorem «s6/comp/$/kerf/$».row_at : table.get 119 = some «s6/comp/$/kerf/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kerf/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kerf/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.n0 59)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x865)))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037384960643926159203) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 118).fol) (some (Prod.mk (bellAt store table 118) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 126))))))))))

theorem «s6/comp/$/kerf/$».nomm_eq : nommOf store table «s6/comp/$/kerf/$».row.c = «s6/comp/$/kerf/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kerf/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kerf/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kerf/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kerf/$».row.f) = nommG lib gul t x «s6/comp/$/kerf/$».nomm :=
  «s6/comp/$/kerf/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kerf/$».row_at row119_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
