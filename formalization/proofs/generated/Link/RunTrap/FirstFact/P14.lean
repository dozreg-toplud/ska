import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `s7/need-lazy/$`. -/
noncomputable abbrev «s7/need-lazy/$».row : Row := row252

theorem «s7/need-lazy/$».row_at : table.get 252 = some «s7/need-lazy/$».row := by kernel_rfl

/-- The nomm of `s7/need-lazy/$`, as the dump has it. -/
noncomputable def «s7/need-lazy/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 330).fol) (some (Prod.mk (bellAt store table 330) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/need-lazy/$».nomm_eq : nommOf store table «s7/need-lazy/$».row.c = «s7/need-lazy/$».nomm := by kernel_rfl

/-- **The first fact of `s7/need-lazy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/need-lazy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/need-lazy/$».row.k x) :
    minkR lib gul t x (store.env «s7/need-lazy/$».row.f) = nommG lib gul t x «s7/need-lazy/$».nomm :=
  «s7/need-lazy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/need-lazy/$».row_at row252_checked gul t hx

/-- the formula of row 252: s7/need-lazy/$ -/
noncomputable def formula252 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell252_formula : (bellAt store table 252).fol = formula252 := by kernel_rfl

/-- the formula of row 330: None -/
noncomputable def formula330 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell330_formula : (bellAt store table 330).fol = formula330 := by kernel_rfl

/-- The row of `s6/comp/$/proxy/$`. -/
noncomputable abbrev «s6/comp/$/proxy/$».row : Row := row172

theorem «s6/comp/$/proxy/$».row_at : table.get 172 = some «s6/comp/$/proxy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/proxy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/proxy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1451)

theorem «s6/comp/$/proxy/$».nomm_eq : nommOf store table «s6/comp/$/proxy/$».row.c = «s6/comp/$/proxy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/proxy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/proxy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/proxy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/proxy/$».row.f) = nommG lib gul t x «s6/comp/$/proxy/$».nomm :=
  «s6/comp/$/proxy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/proxy/$».row_at row172_checked gul t hx

/-- the formula of row 172: s6/comp/$/proxy/$ -/
noncomputable def formula172 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x821)))))))))

@[link_gen] theorem bell172_formula : (bellAt store table 172).fol = formula172 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$/^0/$».row : Row := row265

theorem «s6/comp/$/kern-need/$/^0/$».row_at : table.get 265 = some «s6/comp/$/kern-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 122)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 126)) n1469)

theorem «s6/comp/$/kern-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$/^0/$».row.c = «s6/comp/$/kern-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$/^0/$».nomm :=
  «s6/comp/$/kern-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$/^0/$».row_at row265_checked gul t hx

/-- the formula of row 265: s6/comp/$/kern-need/$/^0/$ -/
noncomputable def formula265 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x831)))))

@[link_gen] theorem bell265_formula : (bellAt store table 265).fol = formula265 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$».row : Row := row174

theorem «s6/comp/$/kern-need/$».row_at : table.get 174 = some «s6/comp/$/kern-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x831)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 265).fol) (some (Prod.mk (bellAt store table 265) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/kern-need/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$».row.c = «s6/comp/$/kern-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$».nomm :=
  «s6/comp/$/kern-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$».row_at row174_checked gul t hx

/-- the formula of row 174: s6/comp/$/kern-need/$ -/
noncomputable def formula174 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x831)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell174_formula : (bellAt store table 174).fol = formula174 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy`. -/
noncomputable abbrev «s6/comp/$/walk-lazy».row : Row := row155

theorem «s6/comp/$/walk-lazy».row_at : table.get 155 = some «s6/comp/$/walk-lazy».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy».nomm : Nomm := (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 252).fol) (some (Prod.mk (bellAt store table 252) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))) (Nomm.n0 6)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 15))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x833) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 5)))

theorem «s6/comp/$/walk-lazy».nomm_eq : nommOf store table «s6/comp/$/walk-lazy».row.c = «s6/comp/$/walk-lazy».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy».nomm :=
  «s6/comp/$/walk-lazy».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy».row_at row155_checked gul t hx

/-- the formula of row 155: s6/comp/$/walk-lazy -/
noncomputable def formula155 : Noun := (C (A 7) (C (C (A 8) x834) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1))))))

@[link_gen] theorem bell155_formula : (bellAt store table 155).fol = formula155 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#1`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#1».row : Row := row157

theorem «s6/comp/$/walk-lazy/$#1».row_at : table.get 157 = some «s6/comp/$/walk-lazy/$#1».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#1`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#1».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 164).fol) (some (Prod.mk (bellAt store table 164) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#1».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#1».row.c = «s6/comp/$/walk-lazy/$#1».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#1`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#1».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#1».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#1».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#1».nomm :=
  «s6/comp/$/walk-lazy/$#1».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#1».row_at row157_checked gul t hx

/-- the formula of row 157: s6/comp/$/walk-lazy/$#1 -/
noncomputable def formula157 : Noun := x833

@[link_gen] theorem bell157_formula : (bellAt store table 157).fol = formula157 := by kernel_rfl

/-- the formula of row 164: s6/comp/$/lerf/$/^0/$ -/
noncomputable def formula164 : Noun := (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x840)))

@[link_gen] theorem bell164_formula : (bellAt store table 164).fol = formula164 := by kernel_rfl

/-- the formula of row 165: s15/roll/$ -/
noncomputable def formula165 : Noun := Pill.roll.battery

@[link_gen] theorem bell165_formula : (bellAt store table 165).fol = formula165 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#2`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#2».row : Row := row154

theorem «s6/comp/$/walk-lazy/$#2».row_at : table.get 154 = some «s6/comp/$/walk-lazy/$#2».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#2`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#2».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 163).fol) (some (Prod.mk (bellAt store table 163) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 162).fol) (some (Prod.mk (bellAt store table 162) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#2».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#2».row.c = «s6/comp/$/walk-lazy/$#2».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#2`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#2».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#2».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#2».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#2».nomm :=
  «s6/comp/$/walk-lazy/$#2».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#2».row_at row154_checked gul t hx

/-- the formula of row 154: s6/comp/$/walk-lazy/$#2 -/
noncomputable def formula154 : Noun := x833

@[link_gen] theorem bell154_formula : (bellAt store table 154).fol = formula154 := by kernel_rfl

/-- the formula of row 162: s15/roll/$ -/
noncomputable def formula162 : Noun := Pill.roll.battery

@[link_gen] theorem bell162_formula : (bellAt store table 162).fol = formula162 := by kernel_rfl

/-- the formula of row 163: s6/comp/$/mede/$/^0/$ -/
noncomputable def formula163 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x849) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell163_formula : (bellAt store table 163).fol = formula163 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#3`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#3».row : Row := row322

theorem «s6/comp/$/walk-lazy/$#3».row_at : table.get 322 = some «s6/comp/$/walk-lazy/$#3».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#3`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#3».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 348).fol) (some (Prod.mk (bellAt store table 348) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 347).fol) (some (Prod.mk (bellAt store table 347) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#3».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#3».row.c = «s6/comp/$/walk-lazy/$#3».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#3`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#3».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#3».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#3».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#3».nomm :=
  «s6/comp/$/walk-lazy/$#3».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#3».row_at row322_checked gul t hx

/-- the formula of row 322: s6/comp/$/walk-lazy/$#3 -/
noncomputable def formula322 : Noun := x833

@[link_gen] theorem bell322_formula : (bellAt store table 322).fol = formula322 := by kernel_rfl

/-- the formula of row 347: s15/roll/$ -/
noncomputable def formula347 : Noun := Pill.roll.battery

@[link_gen] theorem bell347_formula : (bellAt store table 347).fol = formula347 := by kernel_rfl

/-- the formula of row 348: s6/comp/$/kern/$/^0/$ -/
noncomputable def formula348 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x855))) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell348_formula : (bellAt store table 348).fol = formula348 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
