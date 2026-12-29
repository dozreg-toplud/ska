import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-need/$ s6/comp/$/worker-plan/$ s6/comp/$/local-reads/$ s6/offer-fits/$ s6/fits-local/$ s6/bake-need-ord/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ s6/comp/$/laze-past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/soft-make/$ s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$+ s6/comp/$/into-need/$/^0/$+ s6/comp/$/into-need/$+ s6/comp/$/into-sure/$/^0/$+ s6/comp/$/into-sure/$+ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/look-ord/$+ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `s6/comp/$/ent-ne/$`. -/
noncomputable abbrev «s6/comp/$/ent-ne/$».row : Row := row24

theorem «s6/comp/$/ent-ne/$».row_at : table.get 24 = some «s6/comp/$/ent-ne/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/ent-ne/$`, as the dump has it. -/
noncomputable def «s6/comp/$/ent-ne/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x612)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n11d 1851876717 (Nomm.n1 (A 28550114152901734)) (Nomm.n0 0) (store.env 2)) (Nomm.n0 6))

theorem «s6/comp/$/ent-ne/$».nomm_eq : nommOf store table «s6/comp/$/ent-ne/$».row.c = «s6/comp/$/ent-ne/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/ent-ne/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/ent-ne/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/ent-ne/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/ent-ne/$».row.f) = nommG lib gul t x «s6/comp/$/ent-ne/$».nomm :=
  «s6/comp/$/ent-ne/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/ent-ne/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/comp/$/ent-ne/$ -/
noncomputable def formula24 : Noun := (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6)))))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/comp/$/copy-lazy/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/copy-lazy/$/^1/$».row : Row := row25

theorem «s6/comp/$/copy-lazy/$/^1/$».row_at : table.get 25 = some «s6/comp/$/copy-lazy/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-lazy/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-lazy/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n161)

theorem «s6/comp/$/copy-lazy/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/copy-lazy/$/^1/$».row.c = «s6/comp/$/copy-lazy/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-lazy/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-lazy/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-lazy/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-lazy/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/copy-lazy/$/^1/$».nomm :=
  «s6/comp/$/copy-lazy/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-lazy/$/^1/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/comp/$/copy-lazy/$/^1/$ -/
noncomputable def formula25 : Noun := (C (A 7) x617)

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 170: None -/
noncomputable def formula170 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell170_formula : (bellAt store table 170).fol = formula170 := by kernel_rfl

/-- the formula of row 181: None -/
noncomputable def formula181 : Noun := Pill.by.has.battery

@[link_gen] theorem bell181_formula : (bellAt store table 181).fol = formula181 := by kernel_rfl

/-- The row of `s6/comp/$/copy-lazy/$/^3/$`. -/
noncomputable abbrev «s6/comp/$/copy-lazy/$/^3/$».row : Row := row26

theorem «s6/comp/$/copy-lazy/$/^3/$».row_at : table.get 26 = some «s6/comp/$/copy-lazy/$/^3/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-lazy/$/^3/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-lazy/$/^3/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 204).fol) (some (Prod.mk (bellAt store table 204) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/copy-lazy/$/^3/$».nomm_eq : nommOf store table «s6/comp/$/copy-lazy/$/^3/$».row.c = «s6/comp/$/copy-lazy/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-lazy/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-lazy/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-lazy/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-lazy/$/^3/$».row.f) = nommG lib gul t x «s6/comp/$/copy-lazy/$/^3/$».nomm :=
  «s6/comp/$/copy-lazy/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-lazy/$/^3/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/copy-lazy/$/^3/$ -/
noncomputable def formula26 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 204: None -/
noncomputable def formula204 : Noun := Pill.in.has.battery

@[link_gen] theorem bell204_formula : (bellAt store table 204).fol = formula204 := by kernel_rfl

/-- The row of `s6/comp/$/copy-lazy/$`. -/
noncomputable abbrev «s6/comp/$/copy-lazy/$».row : Row := row27

theorem «s6/comp/$/copy-lazy/$».row_at : table.get 27 = some «s6/comp/$/copy-lazy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-lazy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-lazy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n188)

theorem «s6/comp/$/copy-lazy/$».nomm_eq : nommOf store table «s6/comp/$/copy-lazy/$».row.c = «s6/comp/$/copy-lazy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-lazy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-lazy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-lazy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-lazy/$».row.f) = nommG lib gul t x «s6/comp/$/copy-lazy/$».nomm :=
  «s6/comp/$/copy-lazy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-lazy/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/comp/$/copy-lazy/$ -/
noncomputable def formula27 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23926) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 232)) (C (A 0) (A 236)))) (C (A 0) (A 2)))))))))) (C (A 7) x619)))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- the formula of row 167: s15/spin/$ -/
noncomputable def formula167 : Noun := Pill.spin.battery

@[link_gen] theorem bell167_formula : (bellAt store table 167).fol = formula167 := by kernel_rfl

/-- the formula of row 168: s15/by/wyt -/
noncomputable def formula168 : Noun := Pill.by.wyt.arm

@[link_gen] theorem bell168_formula : (bellAt store table 168).fol = formula168 := by kernel_rfl

/-- the formula of row 169: s15/spin -/
noncomputable def formula169 : Noun := Pill.spin.arm

@[link_gen] theorem bell169_formula : (bellAt store table 169).fol = formula169 := by kernel_rfl

/-- the formula of row 171: s15/silt/$ -/
noncomputable def formula171 : Noun := Pill.silt.battery

@[link_gen] theorem bell171_formula : (bellAt store table 171).fol = formula171 := by kernel_rfl

/-- the formula of row 172: s15/turn/$ -/
noncomputable def formula172 : Noun := Pill.turn.battery

@[link_gen] theorem bell172_formula : (bellAt store table 172).fol = formula172 := by kernel_rfl

/-- the formula of row 173: s15/skip/$ -/
noncomputable def formula173 : Noun := Pill.skip.battery

@[link_gen] theorem bell173_formula : (bellAt store table 173).fol = formula173 := by kernel_rfl

/-- the formula of row 174: s15/lent/$ -/
noncomputable def formula174 : Noun := Pill.lent.battery

@[link_gen] theorem bell174_formula : (bellAt store table 174).fol = formula174 := by kernel_rfl

/-- the formula of row 175: s15/malt/$ -/
noncomputable def formula175 : Noun := Pill.malt.battery

@[link_gen] theorem bell175_formula : (bellAt store table 175).fol = formula175 := by kernel_rfl

/-- the formula of row 176: s15/turn/$ -/
noncomputable def formula176 : Noun := Pill.turn.battery

@[link_gen] theorem bell176_formula : (bellAt store table 176).fol = formula176 := by kernel_rfl

/-- The row of `s6/comp/$/copy/$`. -/
noncomputable abbrev «s6/comp/$/copy/$».row : Row := row28

theorem «s6/comp/$/copy/$».row_at : table.get 28 = some «s6/comp/$/copy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n193)

theorem «s6/comp/$/copy/$».nomm_eq : nommOf store table «s6/comp/$/copy/$».row.c = «s6/comp/$/copy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy/$».row.f) = nommG lib gul t x «s6/comp/$/copy/$».nomm :=
  «s6/comp/$/copy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy/$».row_at row28_checked gul t hx

/-- the formula of row 28: s6/comp/$/copy/$ -/
noncomputable def formula28 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x620)))))))))))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s6/comp/$/must/$`. -/
noncomputable abbrev «s6/comp/$/must/$».row : Row := row29

theorem «s6/comp/$/must/$».row_at : table.get 29 = some «s6/comp/$/must/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/must/$`, as the dump has it. -/
noncomputable def «s6/comp/$/must/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n0 6)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.n0 6)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 14)))) (Nomm.n0 62)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n1 (A 1936287860)) (Nomm.n0 2))) (Nomm.n0 62)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n11d 1851876717 (Nomm.n1 (A 8674333299775337837)) (Nomm.n0 0) (store.env 2)) (store.env 3633))))))

theorem «s6/comp/$/must/$».nomm_eq : nommOf store table «s6/comp/$/must/$».row.c = «s6/comp/$/must/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/must/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/must/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/must/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/must/$».row.f) = nommG lib gul t x «s6/comp/$/must/$».nomm :=
  «s6/comp/$/must/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/must/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/comp/$/must/$ -/
noncomputable def formula29 : Noun := Pill.comp.must.battery

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s6/comp/$/must-at/$`. -/
noncomputable abbrev «s6/comp/$/must-at/$».row : Row := row30

theorem «s6/comp/$/must-at/$».row_at : table.get 30 = some «s6/comp/$/must-at/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/must-at/$`, as the dump has it. -/
noncomputable def «s6/comp/$/must-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n195 n196)

theorem «s6/comp/$/must-at/$».nomm_eq : nommOf store table «s6/comp/$/must-at/$».row.c = «s6/comp/$/must-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/must-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/must-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/must-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/must-at/$».row.f) = nommG lib gul t x «s6/comp/$/must-at/$».nomm :=
  «s6/comp/$/must-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/must-at/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/must-at/$ -/
noncomputable def formula30 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x622))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- The row of `s6/comp/$/split-need/$`. -/
noncomputable abbrev «s6/comp/$/split-need/$».row : Row := row31

theorem «s6/comp/$/split-need/$».row_at : table.get 31 = some «s6/comp/$/split-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.cons (Nomm.cons (Nomm.n0 24) (Nomm.n0 25)) (Nomm.n0 30)) n207)

theorem «s6/comp/$/split-need/$».nomm_eq : nommOf store table «s6/comp/$/split-need/$».row.c = «s6/comp/$/split-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-need/$».row.f) = nommG lib gul t x «s6/comp/$/split-need/$».nomm :=
  «s6/comp/$/split-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-need/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/split-need/$ -/
noncomputable def formula31 : Noun := Pill.comp.split_need.battery

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
