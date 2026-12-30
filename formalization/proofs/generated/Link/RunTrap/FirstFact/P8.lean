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

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row64

theorem «s6/sure-at/$».row_at : table.get 64 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n462 n482)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row64_checked gul t hx

/-- the formula of row 64: s6/sure-at/$ -/
noncomputable def formula64 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C Pill.nhd37299fa5a7d (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x134))))))

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s6/need-soft/$`. -/
noncomputable abbrev «s6/need-soft/$».row : Row := row65

theorem «s6/need-soft/$».row_at : table.get 65 = some «s6/need-soft/$».row := by kernel_rfl

/-- The nomm of `s6/need-soft/$`, as the dump has it. -/
noncomputable def «s6/need-soft/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)))) (Nomm.n1 (A 1)) n499)

theorem «s6/need-soft/$».nomm_eq : nommOf store table «s6/need-soft/$».row.c = «s6/need-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-soft/$».row.f) = nommG lib gul t x «s6/need-soft/$».nomm :=
  «s6/need-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-soft/$».row_at row65_checked gul t hx

/-- The row of `s6/none-equivalent/$`. -/
noncomputable abbrev «s6/none-equivalent/$».row : Row := row66

theorem «s6/none-equivalent/$».row_at : table.get 66 = some «s6/none-equivalent/$».row := by kernel_rfl

/-- The nomm of `s6/none-equivalent/$`, as the dump has it. -/
noncomputable def «s6/none-equivalent/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x617)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 31)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 225).fol) (some (Prod.mk (bellAt store table 225) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/none-equivalent/$».nomm_eq : nommOf store table «s6/none-equivalent/$».row.c = «s6/none-equivalent/$».nomm := by kernel_rfl

/-- **The first fact of `s6/none-equivalent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/none-equivalent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/none-equivalent/$».row.k x) :
    minkR lib gul t x (store.env «s6/none-equivalent/$».row.f) = nommG lib gul t x «s6/none-equivalent/$».nomm :=
  «s6/none-equivalent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/none-equivalent/$».row_at row66_checked gul t hx

/-- the formula of row 66: s6/none-equivalent/$ -/
noncomputable def formula66 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x709) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 225: s15/levy/$ -/
noncomputable def formula225 : Noun := Pill.levy.battery

@[link_gen] theorem bell225_formula : (bellAt store table 225).fol = formula225 := by kernel_rfl

/-- The row of `s6/comp/$/laze-none-equivalent/$`. -/
noncomputable abbrev «s6/comp/$/laze-none-equivalent/$».row : Row := row67

theorem «s6/comp/$/laze-none-equivalent/$».row_at : table.get 67 = some «s6/comp/$/laze-none-equivalent/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-none-equivalent/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-none-equivalent/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x617)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 511)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/comp/$/laze-none-equivalent/$».nomm_eq : nommOf store table «s6/comp/$/laze-none-equivalent/$».row.c = «s6/comp/$/laze-none-equivalent/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-none-equivalent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-none-equivalent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-none-equivalent/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-none-equivalent/$».row.f) = nommG lib gul t x «s6/comp/$/laze-none-equivalent/$».nomm :=
  «s6/comp/$/laze-none-equivalent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-none-equivalent/$».row_at row67_checked gul t hx

/-- the formula of row 67: s6/comp/$/laze-none-equivalent/$ -/
noncomputable def formula67 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x710) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- the formula of row 226: s15/levy/$ -/
noncomputable def formula226 : Noun := Pill.levy.battery

@[link_gen] theorem bell226_formula : (bellAt store table 226).fol = formula226 := by kernel_rfl

/-- The row of `s8/safe-nomm/$`. -/
noncomputable abbrev «s8/safe-nomm/$».row : Row := row68

theorem «s8/safe-nomm/$».row_at : table.get 68 = some «s8/safe-nomm/$».row := by kernel_rfl

/-- The nomm of `s8/safe-nomm/$`, as the dump has it. -/
noncomputable def «s8/safe-nomm/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n509)

theorem «s8/safe-nomm/$».nomm_eq : nommOf store table «s8/safe-nomm/$».row.c = «s8/safe-nomm/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe-nomm/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe-nomm/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-nomm/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe-nomm/$».row.f) = nommG lib gul t x «s8/safe-nomm/$».nomm :=
  «s8/safe-nomm/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe-nomm/$».row_at row68_checked gul t hx

/-- the formula of row 68: s8/safe-nomm/$ -/
noncomputable def formula68 : Noun := Pill.safe_nomm.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- The row of `s8/safe-fol-fol/$`. -/
noncomputable abbrev «s8/safe-fol-fol/$».row : Row := row69

theorem «s8/safe-fol-fol/$».row_at : table.get 69 = some «s8/safe-fol-fol/$».row := by kernel_rfl

/-- The nomm of `s8/safe-fol-fol/$`, as the dump has it. -/
noncomputable def «s8/safe-fol-fol/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n518)

theorem «s8/safe-fol-fol/$».nomm_eq : nommOf store table «s8/safe-fol-fol/$».row.c = «s8/safe-fol-fol/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe-fol-fol/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe-fol-fol/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-fol-fol/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe-fol-fol/$».row.f) = nommG lib gul t x «s8/safe-fol-fol/$».nomm :=
  «s8/safe-fol-fol/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe-fol-fol/$».row_at row69_checked gul t hx

/-- the formula of row 69: s8/safe-fol-fol/$ -/
noncomputable def formula69 : Noun := Pill.safe_fol_fol.battery

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `s6/comp/$/soft-bond/$`. -/
noncomputable abbrev «s6/comp/$/soft-bond/$».row : Row := row70

theorem «s6/comp/$/soft-bond/$».row_at : table.get 70 = some «s6/comp/$/soft-bond/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-bond/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-bond/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 103) (Nomm.n0 1)) n542)

theorem «s6/comp/$/soft-bond/$».nomm_eq : nommOf store table «s6/comp/$/soft-bond/$».row.c = «s6/comp/$/soft-bond/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-bond/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-bond/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-bond/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-bond/$».row.f) = nommG lib gul t x «s6/comp/$/soft-bond/$».nomm :=
  «s6/comp/$/soft-bond/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-bond/$».row_at row70_checked gul t hx

/-- the formula of row 70: s6/comp/$/soft-bond/$ -/
noncomputable def formula70 : Noun := (C (A 8) (C (C (A 0) (A 103)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x711) (C (A 7) x718)))))))

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- the formula of row 157: None -/
noncomputable def formula157 : Noun := Pill.by.del.battery

@[link_gen] theorem bell157_formula : (bellAt store table 157).fol = formula157 := by kernel_rfl

/-- The row of `s6/comp/$/soft-look/$`. -/
noncomputable abbrev «s6/comp/$/soft-look/$».row : Row := row71

theorem «s6/comp/$/soft-look/$».row_at : table.get 71 = some «s6/comp/$/soft-look/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-look/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-look/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 50)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C x719 (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x18)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 227).fol) (some (Prod.mk (bellAt store table 227) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-look/$».nomm_eq : nommOf store table «s6/comp/$/soft-look/$».row.c = «s6/comp/$/soft-look/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-look/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-look/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-look/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-look/$».row.f) = nommG lib gul t x «s6/comp/$/soft-look/$».nomm :=
  «s6/comp/$/soft-look/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-look/$».row_at row71_checked gul t hx

/-- the formula of row 71: s6/comp/$/soft-look/$ -/
noncomputable def formula71 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x720))))

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- the formula of row 227: None -/
noncomputable def formula227 : Noun := (C (A 8) (C x719 (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell227_formula : (bellAt store table 227).fol = formula227 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
