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

/-- The row of `s6/comp/$/add-ops/$`. -/
noncomputable abbrev «s6/comp/$/add-ops/$».row : Row := row0

theorem «s6/comp/$/add-ops/$».row_at : table.get 0 = some «s6/comp/$/add-ops/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/add-ops/$`, as the dump has it. -/
noncomputable def «s6/comp/$/add-ops/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n2)

theorem «s6/comp/$/add-ops/$».nomm_eq : nommOf store table «s6/comp/$/add-ops/$».row.c = «s6/comp/$/add-ops/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/add-ops/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/add-ops/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/add-ops/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/add-ops/$».row.f) = nommG lib gul t x «s6/comp/$/add-ops/$».nomm :=
  «s6/comp/$/add-ops/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/add-ops/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/comp/$/add-ops/$ -/
noncomputable def formula0 : Noun := Pill.comp.add_ops.battery

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 151: None -/
noncomputable def formula151 : Noun := Pill.by.got.battery

@[link_gen] theorem bell151_formula : (bellAt store table 151).fol = formula151 := by kernel_rfl

/-- the formula of row 152: None -/
noncomputable def formula152 : Noun := Pill.by.put.battery

@[link_gen] theorem bell152_formula : (bellAt store table 152).fol = formula152 := by kernel_rfl

/-- the formula of row 177: s15/weld/$ -/
noncomputable def formula177 : Noun := Pill.weld.battery

@[link_gen] theorem bell177_formula : (bellAt store table 177).fol = formula177 := by kernel_rfl

/-- The row of `s6/comp/$/emir/$`. -/
noncomputable abbrev «s6/comp/$/emir/$».row : Row := row1

theorem «s6/comp/$/emir/$».row_at : table.get 1 = some «s6/comp/$/emir/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emir/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emir/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 152).fol) (some (Prod.mk (bellAt store table 152) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/emir/$».nomm_eq : nommOf store table «s6/comp/$/emir/$».row.c = «s6/comp/$/emir/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emir/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emir/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emir/$».row.f) = nommG lib gul t x «s6/comp/$/emir/$».nomm :=
  «s6/comp/$/emir/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emir/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/emir/$ -/
noncomputable def formula1 : Noun := Pill.comp.emir.battery

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s6/comp/$/emit/$`. -/
noncomputable abbrev «s6/comp/$/emit/$».row : Row := row2

theorem «s6/comp/$/emit/$».row_at : table.get 2 = some «s6/comp/$/emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emit/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))))))

theorem «s6/comp/$/emit/$».nomm_eq : nommOf store table «s6/comp/$/emit/$».row.c = «s6/comp/$/emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emit/$».row.f) = nommG lib gul t x «s6/comp/$/emit/$».nomm :=
  «s6/comp/$/emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emit/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/emit/$ -/
noncomputable def formula2 : Noun := Pill.comp.emit.battery

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/comp/$/bomb/$`. -/
noncomputable abbrev «s6/comp/$/bomb/$».row : Row := row3

theorem «s6/comp/$/bomb/$».row_at : table.get 3 = some «s6/comp/$/bomb/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/bomb/$`, as the dump has it. -/
noncomputable def «s6/comp/$/bomb/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7171938))) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1954047342)) (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)))) (Nomm.n0 62))))))

theorem «s6/comp/$/bomb/$».nomm_eq : nommOf store table «s6/comp/$/bomb/$».row.c = «s6/comp/$/bomb/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/bomb/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/bomb/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/bomb/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/bomb/$».row.f) = nommG lib gul t x «s6/comp/$/bomb/$».nomm :=
  «s6/comp/$/bomb/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/bomb/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/comp/$/bomb/$ -/
noncomputable def formula3 : Noun := Pill.comp.bomb.battery

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s6/comp/$/callee-need/$`. -/
noncomputable abbrev «s6/comp/$/callee-need/$».row : Row := row4

theorem «s6/comp/$/callee-need/$».row_at : table.get 4 = some «s6/comp/$/callee-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n5 (Nomm.n1 (A 1886351972)) (Nomm.n0 110)))) (Nomm.cons (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n0 30)) n13)

theorem «s6/comp/$/callee-need/$».nomm_eq : nommOf store table «s6/comp/$/callee-need/$».row.c = «s6/comp/$/callee-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-need/$».row.f) = nommG lib gul t x «s6/comp/$/callee-need/$».nomm :=
  «s6/comp/$/callee-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-need/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/callee-need/$ -/
noncomputable def formula4 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 30))) (C (A 8) x568))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 5: s6/comp/$/nary-shape/$ -/
noncomputable def formula5 : Noun := (C (A 8) x561)

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 9: s6/bake-need-ord/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x565)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 180: s15/biff/$ -/
noncomputable def formula180 : Noun := Pill.biff.battery

@[link_gen] theorem bell180_formula : (bellAt store table 180).fol = formula180 := by kernel_rfl

/-- the formula of row 183: None -/
noncomputable def formula183 : Noun := Pill.by.get.battery

@[link_gen] theorem bell183_formula : (bellAt store table 183).fol = formula183 := by kernel_rfl

/-- The row of `s6/comp/$/nary-shape/$`. -/
noncomputable abbrev «s6/comp/$/nary-shape/$».row : Row := row5

theorem «s6/comp/$/nary-shape/$».row_at : table.get 5 = some «s6/comp/$/nary-shape/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/nary-shape/$`, as the dump has it. -/
noncomputable def «s6/comp/$/nary-shape/$».nomm : Nomm := (Nomm.n7 n25 n30)

theorem «s6/comp/$/nary-shape/$».nomm_eq : nommOf store table «s6/comp/$/nary-shape/$».row.c = «s6/comp/$/nary-shape/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/nary-shape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/nary-shape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/nary-shape/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/nary-shape/$».row.f) = nommG lib gul t x «s6/comp/$/nary-shape/$».nomm :=
  «s6/comp/$/nary-shape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/nary-shape/$».row_at row5_checked gul t hx

/-- the formula of row 198: s6/inlined/$ -/
noncomputable def formula198 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x571))))))

@[link_gen] theorem bell198_formula : (bellAt store table 198).fol = formula198 := by kernel_rfl

/-- the formula of row 199: s6/input-shape/$ -/
noncomputable def formula199 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C Pill.nh504f2bd98022 (C (A 0) (A 29)))))) (C (A 0) (A 2)))))))) (C (A 7) x576)))

@[link_gen] theorem bell199_formula : (bellAt store table 199).fol = formula199 := by kernel_rfl

/-- The row of `s6/comp/$/local-sure/$`. -/
noncomputable abbrev «s6/comp/$/local-sure/$».row : Row := row6

theorem «s6/comp/$/local-sure/$».row_at : table.get 6 = some «s6/comp/$/local-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/local-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/local-sure/$».nomm : Nomm := (Nomm.n7 n41 n57)

theorem «s6/comp/$/local-sure/$».nomm_eq : nommOf store table «s6/comp/$/local-sure/$».row.c = «s6/comp/$/local-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/local-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/local-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/local-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/local-sure/$».row.f) = nommG lib gul t x «s6/comp/$/local-sure/$».nomm :=
  «s6/comp/$/local-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/local-sure/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/local-sure/$ -/
noncomputable def formula6 : Noun := (C (A 8) x591)

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 200: s6/comp/$/run-shape/$ -/
noncomputable def formula200 : Noun := (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x585)))

@[link_gen] theorem bell200_formula : (bellAt store table 200).fol = formula200 := by kernel_rfl

/-- the formula of row 201: s6/sure-of/$ -/
noncomputable def formula201 : Noun := (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x586) (C (A 0) (A 2))))))))

@[link_gen] theorem bell201_formula : (bellAt store table 201).fol = formula201 := by kernel_rfl

/-- The row of `s6/lay-fits/$`. -/
noncomputable abbrev «s6/lay-fits/$».row : Row := row7

theorem «s6/lay-fits/$».row_at : table.get 7 = some «s6/lay-fits/$».row := by kernel_rfl

/-- The nomm of `s6/lay-fits/$`, as the dump has it. -/
noncomputable def «s6/lay-fits/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))

theorem «s6/lay-fits/$».nomm_eq : nommOf store table «s6/lay-fits/$».row.c = «s6/lay-fits/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-fits/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-fits/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-fits/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-fits/$».row.f) = nommG lib gul t x «s6/lay-fits/$».nomm :=
  «s6/lay-fits/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-fits/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/lay-fits/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 1)) Pill.nh58aecfc9630f))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
