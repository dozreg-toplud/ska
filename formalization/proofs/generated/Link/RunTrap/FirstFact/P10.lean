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

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row80

theorem «s6/need-to-ordered/$».row_at : table.get 80 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x737)))) (some (Prod.mk (bellAt store table 155) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row80_checked gul t hx

/-- the formula of row 80: s6/need-to-ordered/$ -/
noncomputable def formula80 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x737)))))

@[link_gen] theorem bell80_formula : (bellAt store table 80).fol = formula80 := by kernel_rfl

/-- the formula of row 155: None -/
noncomputable def formula155 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x737)))

@[link_gen] theorem bell155_formula : (bellAt store table 155).fol = formula155 := by kernel_rfl

/-- The row of `s6/comp/$/past-if/$`. -/
noncomputable abbrev «s6/comp/$/past-if/$».row : Row := row81

theorem «s6/comp/$/past-if/$».row_at : table.get 81 = some «s6/comp/$/past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/past-if/$».nomm : Nomm := (Nomm.n6 n592 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n596)

theorem «s6/comp/$/past-if/$».nomm_eq : nommOf store table «s6/comp/$/past-if/$».row.c = «s6/comp/$/past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/past-if/$».row.f) = nommG lib gul t x «s6/comp/$/past-if/$».nomm :=
  «s6/comp/$/past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/past-if/$».row_at row81_checked gul t hx

/-- the formula of row 81: s6/comp/$/past-if/$ -/
noncomputable def formula81 : Noun := (C (A 6) x741)

@[link_gen] theorem bell81_formula : (bellAt store table 81).fol = formula81 := by kernel_rfl

/-- The row of `s6/comp/$/run/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/run/$/^0/$».row : Row := row82

theorem «s6/comp/$/run/$/^0/$».row_at : table.get 82 = some «s6/comp/$/run/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 58)) (Nomm.n3 (Nomm.n0 116)) (Nomm.n1 (A 1))) n666 n1241)

theorem «s6/comp/$/run/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/run/$/^0/$».row.c = «s6/comp/$/run/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm :=
  «s6/comp/$/run/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$/^0/$».row_at row82_checked gul t hx

/-- the formula of row 82: s6/comp/$/run/$/^0/$ -/
noncomputable def formula82 : Noun := (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h3ea44bae6ade) (C (A 6) x125))))

@[link_gen] theorem bell82_formula : (bellAt store table 82).fol = formula82 := by kernel_rfl

/-- the formula of row 84: s6/comp/$/cell-sound/$ -/
noncomputable def formula84 : Noun := (C (A 6) x751)

@[link_gen] theorem bell84_formula : (bellAt store table 84).fol = formula84 := by kernel_rfl

/-- the formula of row 90: s6/comp/$/mean-konst/$ -/
noncomputable def formula90 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 1016)))) (C (A 0) (A 2)))))))) x774))

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- the formula of row 94: s6/comp/$/split/$ -/
noncomputable def formula94 : Noun := Pill.comp.split.battery

@[link_gen] theorem bell94_formula : (bellAt store table 94).fol = formula94 := by kernel_rfl

/-- the formula of row 105: s6/comp/$/into/$ -/
noncomputable def formula105 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x773)))))))))

@[link_gen] theorem bell105_formula : (bellAt store table 105).fol = formula105 := by kernel_rfl

/-- the formula of row 106: s6/comp/$/past/$ -/
noncomputable def formula106 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 48852) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x743))))

@[link_gen] theorem bell106_formula : (bellAt store table 106).fol = formula106 := by kernel_rfl

/-- the formula of row 119: s6/comp/$/kerf/$ -/
noncomputable def formula119 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x744) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x745))))))))))

@[link_gen] theorem bell119_formula : (bellAt store table 119).fol = formula119 := by kernel_rfl

/-- the formula of row 123: s6/comp/$/mede/$ -/
noncomputable def formula123 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.h27ccd79f7b9c)))

@[link_gen] theorem bell123_formula : (bellAt store table 123).fol = formula123 := by kernel_rfl

/-- the formula of row 125: s6/comp/$/collapse-lazy-atom/$ -/
noncomputable def formula125 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 11199) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x764)) (C (A 0) (A 0)))))

@[link_gen] theorem bell125_formula : (bellAt store table 125).fol = formula125 := by kernel_rfl

/-- the formula of row 143: s6/comp/$/lay-of/$ -/
noncomputable def formula143 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (C (A 1) (A 120)) (C (A 8) (C (C (A 9) (C (A 22388) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b))))) (C (A 6) x748)))))))

@[link_gen] theorem bell143_formula : (bellAt store table 143).fol = formula143 := by kernel_rfl

/-- the formula of row 146: s6/comp/$/lerf/$ -/
noncomputable def formula146 : Noun := (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x766)))

@[link_gen] theorem bell146_formula : (bellAt store table 146).fol = formula146 := by kernel_rfl

/-- the formula of row 150: s6/comp/$/sect/$ -/
noncomputable def formula150 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 Pill.comp.hbe68cd0948e4)))) (C (A 0) (A 0)))))

@[link_gen] theorem bell150_formula : (bellAt store table 150).fol = formula150 := by kernel_rfl

/-- the formula of row 182: None -/
noncomputable def formula182 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell182_formula : (bellAt store table 182).fol = formula182 := by kernel_rfl

/-- The row of `s6/comp/$/run/$`. -/
noncomputable abbrev «s6/comp/$/run/$».row : Row := row83

theorem «s6/comp/$/run/$».row_at : table.get 83 = some «s6/comp/$/run/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x121)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h3ea44bae6ade) (C (A 6) x125)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 82).fol) (some (Prod.mk (bellAt store table 82) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/run/$».nomm_eq : nommOf store table «s6/comp/$/run/$».row.c = «s6/comp/$/run/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$».row.f) = nommG lib gul t x «s6/comp/$/run/$».nomm :=
  «s6/comp/$/run/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$».row_at row83_checked gul t hx

/-- the formula of row 83: s6/comp/$/run/$ -/
noncomputable def formula83 : Noun := (C (A 8) (C (C (A 1) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x121)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h3ea44bae6ade) (C (A 6) x125)))))) (C (A 9) (C (A 5) (C (A 0) (A 1))))))

@[link_gen] theorem bell83_formula : (bellAt store table 83).fol = formula83 := by kernel_rfl

/-- The row of `s6/comp/$/cell-sound/$`. -/
noncomputable abbrev «s6/comp/$/cell-sound/$».row : Row := row84

theorem «s6/comp/$/cell-sound/$».row_at : table.get 84 = some «s6/comp/$/cell-sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/cell-sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/cell-sound/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)))) (Nomm.n1 (A 0)) n1248)

theorem «s6/comp/$/cell-sound/$».nomm_eq : nommOf store table «s6/comp/$/cell-sound/$».row.c = «s6/comp/$/cell-sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/cell-sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/cell-sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/cell-sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/cell-sound/$».row.f) = nommG lib gul t x «s6/comp/$/cell-sound/$».nomm :=
  «s6/comp/$/cell-sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/cell-sound/$».row_at row84_checked gul t hx

/-- The row of `s6/comp/$/laze-past-if/$`. -/
noncomputable abbrev «s6/comp/$/laze-past-if/$».row : Row := row85

theorem «s6/comp/$/laze-past-if/$».row_at : table.get 85 = some «s6/comp/$/laze-past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past-if/$».nomm : Nomm := (Nomm.n6 n1249 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n1250)

theorem «s6/comp/$/laze-past-if/$».nomm_eq : nommOf store table «s6/comp/$/laze-past-if/$».row.c = «s6/comp/$/laze-past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past-if/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past-if/$».nomm :=
  «s6/comp/$/laze-past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past-if/$».row_at row85_checked gul t hx

/-- the formula of row 85: s6/comp/$/laze-past-if/$ -/
noncomputable def formula85 : Noun := (C (A 6) (C (C (A 6) x776) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x777))))))))))

@[link_gen] theorem bell85_formula : (bellAt store table 85).fol = formula85 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$/^0/$».row : Row := row86

theorem «s8/eval-finalized/$/^0/have/$/^0/$».row_at : table.get 86 = some «s8/eval-finalized/$/^0/have/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 29)) (Nomm.n1 (A 0)) n1265)

theorem «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$/^0/$».row.c = «s8/eval-finalized/$/^0/have/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$/^0/$».row_at row86_checked gul t hx

/-- the formula of row 86: s8/eval-finalized/$/^0/have/$/^0/$ -/
noncomputable def formula86 : Noun := (C (A 6) x780)

@[link_gen] theorem bell86_formula : (bellAt store table 86).fol = formula86 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$».row : Row := row87

theorem «s8/eval-finalized/$/^0/have/$».row_at : table.get 87 = some «s8/eval-finalized/$/^0/have/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x780)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 86).fol) (some (Prod.mk (bellAt store table 86) (Prod.mk none Sock.dunno)))))))

theorem «s8/eval-finalized/$/^0/have/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$».row.c = «s8/eval-finalized/$/^0/have/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm :=
  «s8/eval-finalized/$/^0/have/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$».row_at row87_checked gul t hx

/-- the formula of row 87: s8/eval-finalized/$/^0/have/$ -/
noncomputable def formula87 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x780)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
