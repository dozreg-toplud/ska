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

/-- The row of `s15/set/$/^0/$#5`. -/
noncomputable abbrev «s15/set/$/^0/$#5».row : Row := row16

theorem «s15/set/$/^0/$#5».row_at : table.get 16 = some «s15/set/$/^0/$#5».row := by kernel_rfl

/-- The nomm of `s15/set/$/^0/$#5`, as the dump has it. -/
noncomputable def «s15/set/$/^0/$#5».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x597) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 160).fol) (some (Prod.mk (bellAt store table 160) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))) (Nomm.n0 1)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 161).fol) (some (Prod.mk (bellAt store table 161) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2) (Nomm.n0 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/set/$/^0/$#5».nomm_eq : nommOf store table «s15/set/$/^0/$#5».row.c = «s15/set/$/^0/$#5».nomm := by kernel_rfl

/-- **The first fact of `s15/set/$/^0/$#5`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/set/$/^0/$#5».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/set/$/^0/$#5».row.k x) :
    minkR lib gul t x (store.env «s15/set/$/^0/$#5».row.f) = nommG lib gul t x «s15/set/$/^0/$#5».nomm :=
  «s15/set/$/^0/$#5».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/set/$/^0/$#5».row_at row16_checked gul t hx

/-- the formula of row 16: s15/set/$/^0/$#5 -/
noncomputable def formula16 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x598 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 160: None -/
noncomputable def formula160 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell160_formula : (bellAt store table 160).fol = formula160 := by kernel_rfl

/-- The row of `s7/sure/$`. -/
noncomputable abbrev «s7/sure/$».row : Row := row17

theorem «s7/sure/$».row_at : table.get 17 = some «s7/sure/$».row := by kernel_rfl

/-- The nomm of `s7/sure/$`, as the dump has it. -/
noncomputable def «s7/sure/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x595))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x598 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.comp.h5d1359d739c3)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x598 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/sure/$».nomm_eq : nommOf store table «s7/sure/$».row.c = «s7/sure/$».nomm := by kernel_rfl

/-- **The first fact of `s7/sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/sure/$».row.k x) :
    minkR lib gul t x (store.env «s7/sure/$».row.f) = nommG lib gul t x «s7/sure/$».nomm :=
  «s7/sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/sure/$».row_at row17_checked gul t hx

/-- the formula of row 17: s7/sure/$ -/
noncomputable def formula17 : Noun := (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s7/lazy-ent/$`. -/
noncomputable abbrev «s7/lazy-ent/$».row : Row := row18

theorem «s7/lazy-ent/$».row_at : table.get 18 = some «s7/lazy-ent/$».row := by kernel_rfl

/-- The nomm of `s7/lazy-ent/$`, as the dump has it. -/
noncomputable def «s7/lazy-ent/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1869576053))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 7) x596) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/lazy-ent/$».nomm_eq : nommOf store table «s7/lazy-ent/$».row.c = «s7/lazy-ent/$».nomm := by kernel_rfl

/-- **The first fact of `s7/lazy-ent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/lazy-ent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/lazy-ent/$».row.k x) :
    minkR lib gul t x (store.env «s7/lazy-ent/$».row.f) = nommG lib gul t x «s7/lazy-ent/$».nomm :=
  «s7/lazy-ent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/lazy-ent/$».row_at row18_checked gul t hx

/-- the formula of row 18: s7/lazy-ent/$ -/
noncomputable def formula18 : Noun := (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s6/comp/$/flatten-need/$`. -/
noncomputable abbrev «s6/comp/$/flatten-need/$».row : Row := row19

theorem «s6/comp/$/flatten-need/$».row_at : table.get 19 = some «s6/comp/$/flatten-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/flatten-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/flatten-need/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n99)

theorem «s6/comp/$/flatten-need/$».nomm_eq : nommOf store table «s6/comp/$/flatten-need/$».row.c = «s6/comp/$/flatten-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/flatten-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/flatten-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/flatten-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/flatten-need/$».row.f) = nommG lib gul t x «s6/comp/$/flatten-need/$».nomm :=
  «s6/comp/$/flatten-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/flatten-need/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/comp/$/flatten-need/$ -/
noncomputable def formula19 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x601))))))))))

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/comp/$/lax-whole/$`. -/
noncomputable abbrev «s6/comp/$/lax-whole/$».row : Row := row20

theorem «s6/comp/$/lax-whole/$».row_at : table.get 20 = some «s6/comp/$/lax-whole/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-whole/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-whole/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n107 (Nomm.n0 0))

theorem «s6/comp/$/lax-whole/$».nomm_eq : nommOf store table «s6/comp/$/lax-whole/$».row.c = «s6/comp/$/lax-whole/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-whole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-whole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-whole/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-whole/$».row.f) = nommG lib gul t x «s6/comp/$/lax-whole/$».nomm :=
  «s6/comp/$/lax-whole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-whole/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/lax-whole/$ -/
noncomputable def formula20 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x603))) (C (A 0) (A 0)))))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 203: s15/turn/$ -/
noncomputable def formula203 : Noun := Pill.turn.battery

@[link_gen] theorem bell203_formula : (bellAt store table 203).fol = formula203 := by kernel_rfl

/-- The row of `s6/comp/$/insert-hop/$`. -/
noncomputable abbrev «s6/comp/$/insert-hop/$».row : Row := row21

theorem «s6/comp/$/insert-hop/$».row_at : table.get 21 = some «s6/comp/$/insert-hop/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/insert-hop/$`, as the dump has it. -/
noncomputable def «s6/comp/$/insert-hop/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n114)

theorem «s6/comp/$/insert-hop/$».nomm_eq : nommOf store table «s6/comp/$/insert-hop/$».row.c = «s6/comp/$/insert-hop/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/insert-hop/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/insert-hop/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/insert-hop/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/insert-hop/$».row.f) = nommG lib gul t x «s6/comp/$/insert-hop/$».nomm :=
  «s6/comp/$/insert-hop/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/insert-hop/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/comp/$/insert-hop/$ -/
noncomputable def formula21 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) x606))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s6/comp/$/copy-need-make-ops/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/copy-need-make-ops/$/^0/$».row : Row := row22

theorem «s6/comp/$/copy-need-make-ops/$/^0/$».row_at : table.get 22 = some «s6/comp/$/copy-need-make-ops/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-need-make-ops/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-need-make-ops/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 60)) (Nomm.cons (Nomm.cons (Nomm.n0 14) (Nomm.n0 6)) (Nomm.n0 510)) n141)

theorem «s6/comp/$/copy-need-make-ops/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/copy-need-make-ops/$/^0/$».row.c = «s6/comp/$/copy-need-make-ops/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-need-make-ops/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-need-make-ops/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-need-make-ops/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-need-make-ops/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/copy-need-make-ops/$/^0/$».nomm :=
  «s6/comp/$/copy-need-make-ops/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-need-make-ops/$/^0/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/copy-need-make-ops/$/^0/$ -/
noncomputable def formula22 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x610))))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s6/comp/$/copy-need-make-ops/$`. -/
noncomputable abbrev «s6/comp/$/copy-need-make-ops/$».row : Row := row23

theorem «s6/comp/$/copy-need-make-ops/$».row_at : table.get 23 = some «s6/comp/$/copy-need-make-ops/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-need-make-ops/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-need-make-ops/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 29) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x610))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/copy-need-make-ops/$».nomm_eq : nommOf store table «s6/comp/$/copy-need-make-ops/$».row.c = «s6/comp/$/copy-need-make-ops/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-need-make-ops/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-need-make-ops/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-need-make-ops/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-need-make-ops/$».row.f) = nommG lib gul t x «s6/comp/$/copy-need-make-ops/$».nomm :=
  «s6/comp/$/copy-need-make-ops/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-need-make-ops/$».row_at row23_checked gul t hx

/-- the formula of row 23: s6/comp/$/copy-need-make-ops/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x610))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
