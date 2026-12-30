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

/-- The row of `s6/comp/$/into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into/$/^0/$».row : Row := row104

theorem «s6/comp/$/into/$/^0/$».row_at : table.get 104 = some «s6/comp/$/into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n1414)

theorem «s6/comp/$/into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into/$/^0/$».row.c = «s6/comp/$/into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into/$/^0/$».nomm :=
  «s6/comp/$/into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into/$/^0/$».row_at row104_checked gul t hx

/-- the formula of row 104: s6/comp/$/into/$/^0/$ -/
noncomputable def formula104 : Noun := (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x772)))

@[link_gen] theorem bell104_formula : (bellAt store table 104).fol = formula104 := by kernel_rfl

/-- The row of `s6/comp/$/into/$`. -/
noncomputable abbrev «s6/comp/$/into/$».row : Row := row105

theorem «s6/comp/$/into/$».row_at : table.get 105 = some «s6/comp/$/into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1432)

theorem «s6/comp/$/into/$».nomm_eq : nommOf store table «s6/comp/$/into/$».row.c = «s6/comp/$/into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into/$».row.f) = nommG lib gul t x «s6/comp/$/into/$».nomm :=
  «s6/comp/$/into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into/$».row_at row105_checked gul t hx

/-- the formula of row 187: s6/spin-split/$ -/
noncomputable def formula187 : Noun := (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x801))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell187_formula : (bellAt store table 187).fol = formula187 := by kernel_rfl

/-- The row of `s6/comp/$/past/$`. -/
noncomputable abbrev «s6/comp/$/past/$».row : Row := row106

theorem «s6/comp/$/past/$».row_at : table.get 106 = some «s6/comp/$/past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/past/$».nomm : Nomm := (Nomm.n6 n1433 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n1436)

theorem «s6/comp/$/past/$».nomm_eq : nommOf store table «s6/comp/$/past/$».row.c = «s6/comp/$/past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/past/$».row.f) = nommG lib gul t x «s6/comp/$/past/$».nomm :=
  «s6/comp/$/past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/past/$».row_at row106_checked gul t hx

/-- The row of `s6/comp/$/soft-ask/$`. -/
noncomputable abbrev «s6/comp/$/soft-ask/$».row : Row := row107

theorem «s6/comp/$/soft-ask/$».row_at : table.get 107 = some «s6/comp/$/soft-ask/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-ask/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-ask/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n1441)

theorem «s6/comp/$/soft-ask/$».nomm_eq : nommOf store table «s6/comp/$/soft-ask/$».row.c = «s6/comp/$/soft-ask/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-ask/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-ask/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-ask/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-ask/$».row.f) = nommG lib gul t x «s6/comp/$/soft-ask/$».nomm :=
  «s6/comp/$/soft-ask/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-ask/$».row_at row107_checked gul t hx

/-- the formula of row 107: s6/comp/$/soft-ask/$ -/
noncomputable def formula107 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x817))))))

@[link_gen] theorem bell107_formula : (bellAt store table 107).fol = formula107 := by kernel_rfl

/-- the formula of row 236: None -/
noncomputable def formula236 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell236_formula : (bellAt store table 236).fol = formula236 := by kernel_rfl

/-- The row of `s7/need-lazy/$`. -/
noncomputable abbrev «s7/need-lazy/$».row : Row := row108

theorem «s7/need-lazy/$».row_at : table.get 108 = some «s7/need-lazy/$».row := by kernel_rfl

/-- The nomm of `s7/need-lazy/$`, as the dump has it. -/
noncomputable def «s7/need-lazy/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 153).fol) (some (Prod.mk (bellAt store table 153) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/need-lazy/$».nomm_eq : nommOf store table «s7/need-lazy/$».row.c = «s7/need-lazy/$».nomm := by kernel_rfl

/-- **The first fact of `s7/need-lazy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/need-lazy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/need-lazy/$».row.k x) :
    minkR lib gul t x (store.env «s7/need-lazy/$».row.f) = nommG lib gul t x «s7/need-lazy/$».nomm :=
  «s7/need-lazy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/need-lazy/$».row_at row108_checked gul t hx

/-- the formula of row 108: s7/need-lazy/$ -/
noncomputable def formula108 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell108_formula : (bellAt store table 108).fol = formula108 := by kernel_rfl

/-- the formula of row 153: None -/
noncomputable def formula153 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell153_formula : (bellAt store table 153).fol = formula153 := by kernel_rfl

/-- The row of `s6/comp/$/proxy/$`. -/
noncomputable abbrev «s6/comp/$/proxy/$».row : Row := row109

theorem «s6/comp/$/proxy/$».row_at : table.get 109 = some «s6/comp/$/proxy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/proxy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/proxy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1448)

theorem «s6/comp/$/proxy/$».nomm_eq : nommOf store table «s6/comp/$/proxy/$».row.c = «s6/comp/$/proxy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/proxy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/proxy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/proxy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/proxy/$».row.f) = nommG lib gul t x «s6/comp/$/proxy/$».nomm :=
  «s6/comp/$/proxy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/proxy/$».row_at row109_checked gul t hx

/-- the formula of row 109: s6/comp/$/proxy/$ -/
noncomputable def formula109 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x819)))))))))

@[link_gen] theorem bell109_formula : (bellAt store table 109).fol = formula109 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$/^0/$».row : Row := row110

theorem «s6/comp/$/kern-need/$/^0/$».row_at : table.get 110 = some «s6/comp/$/kern-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 122)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 126)) n1466)

theorem «s6/comp/$/kern-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$/^0/$».row.c = «s6/comp/$/kern-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$/^0/$».nomm :=
  «s6/comp/$/kern-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$/^0/$».row_at row110_checked gul t hx

/-- the formula of row 110: s6/comp/$/kern-need/$/^0/$ -/
noncomputable def formula110 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x829)))))

@[link_gen] theorem bell110_formula : (bellAt store table 110).fol = formula110 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$».row : Row := row111

theorem «s6/comp/$/kern-need/$».row_at : table.get 111 = some «s6/comp/$/kern-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x829)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 110).fol) (some (Prod.mk (bellAt store table 110) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/kern-need/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$».row.c = «s6/comp/$/kern-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$».nomm :=
  «s6/comp/$/kern-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$».row_at row111_checked gul t hx

/-- the formula of row 111: s6/comp/$/kern-need/$ -/
noncomputable def formula111 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x829)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell111_formula : (bellAt store table 111).fol = formula111 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
