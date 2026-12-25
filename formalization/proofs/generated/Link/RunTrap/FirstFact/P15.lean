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

/-- The row of `s6/comp/$/walk-lazy/$#4`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#4».row : Row := row144

theorem «s6/comp/$/walk-lazy/$#4».row_at : table.get 144 = some «s6/comp/$/walk-lazy/$#4».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#4`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#4».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 162).fol) (some (Prod.mk (bellAt store table 162) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 163).fol) (some (Prod.mk (bellAt store table 163) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#4».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#4».row.c = «s6/comp/$/walk-lazy/$#4».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#4`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#4».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#4».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#4».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#4».nomm :=
  «s6/comp/$/walk-lazy/$#4».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#4».row_at row144_checked gul t hx

/-- the formula of row 144: s6/comp/$/walk-lazy/$#4 -/
noncomputable def formula144 : Noun := x833

@[link_gen] theorem bell144_formula : (bellAt store table 144).fol = formula144 := by kernel_rfl

/-- the formula of row 162: s6/comp/$/mede/$/^0/$ -/
noncomputable def formula162 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x865) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell162_formula : (bellAt store table 162).fol = formula162 := by kernel_rfl

/-- the formula of row 163: s15/roll/$ -/
noncomputable def formula163 : Noun := Pill.roll.battery

@[link_gen] theorem bell163_formula : (bellAt store table 163).fol = formula163 := by kernel_rfl

/-- The row of `s6/comp/$/kern/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/kern/$/^0/$».row : Row := row347

theorem «s6/comp/$/kern/$/^0/$».row_at : table.get 347 = some «s6/comp/$/kern/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 27) (Nomm.n0 1)) n1533)

theorem «s6/comp/$/kern/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/kern/$/^0/$».row.c = «s6/comp/$/kern/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/kern/$/^0/$».nomm :=
  «s6/comp/$/kern/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern/$/^0/$».row_at row347_checked gul t hx

/-- The row of `s6/comp/$/kern/$`. -/
noncomputable abbrev «s6/comp/$/kern/$».row : Row := row238

theorem «s6/comp/$/kern/$».row_at : table.get 238 = some «s6/comp/$/kern/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 2) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 143).fol) (some (Prod.mk (bellAt store table 143) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 61) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x856))) (C (A 0) (A 0)))))))))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 320).fol) (some (Prod.mk (bellAt store table 320) (Prod.mk none Sock.dunno))))))))))))

theorem «s6/comp/$/kern/$».nomm_eq : nommOf store table «s6/comp/$/kern/$».row.c = «s6/comp/$/kern/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern/$».row.f) = nommG lib gul t x «s6/comp/$/kern/$».nomm :=
  «s6/comp/$/kern/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern/$».row_at row238_checked gul t hx

/-- the formula of row 238: s6/comp/$/kern/$ -/
noncomputable def formula238 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x867)))))))

@[link_gen] theorem bell238_formula : (bellAt store table 238).fol = formula238 := by kernel_rfl

/-- The row of `s6/comp/$/kerf/$`. -/
noncomputable abbrev «s6/comp/$/kerf/$».row : Row := row131

theorem «s6/comp/$/kerf/$».row_at : table.get 131 = some «s6/comp/$/kerf/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kerf/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kerf/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.n0 59)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x867)))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037384960643926159203) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 238).fol) (some (Prod.mk (bellAt store table 238) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 126))))))))))

theorem «s6/comp/$/kerf/$».nomm_eq : nommOf store table «s6/comp/$/kerf/$».row.c = «s6/comp/$/kerf/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kerf/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kerf/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kerf/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kerf/$».row.f) = nommG lib gul t x «s6/comp/$/kerf/$».nomm :=
  «s6/comp/$/kerf/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kerf/$».row_at row131_checked gul t hx

/-- The row of `s6/comp/$/crash-need/$`. -/
noncomputable abbrev «s6/comp/$/crash-need/$».row : Row := row173

theorem «s6/comp/$/crash-need/$».row_at : table.get 173 = some «s6/comp/$/crash-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/crash-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/crash-need/$».nomm : Nomm := (Nomm.n7 n1536 n1550)

theorem «s6/comp/$/crash-need/$».nomm_eq : nommOf store table «s6/comp/$/crash-need/$».row.c = «s6/comp/$/crash-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/crash-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/crash-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/crash-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/crash-need/$».row.f) = nommG lib gul t x «s6/comp/$/crash-need/$».nomm :=
  «s6/comp/$/crash-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/crash-need/$».row_at row173_checked gul t hx

/-- the formula of row 173: s6/comp/$/crash-need/$ -/
noncomputable def formula173 : Noun := (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) x869) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C Pill.comp.ha5658211f050 x870)) (C (A 11) x874))))))))

@[link_gen] theorem bell173_formula : (bellAt store table 173).fol = formula173 := by kernel_rfl

/-- the formula of row 264: s15/murn/$ -/
noncomputable def formula264 : Noun := Pill.murn.battery

@[link_gen] theorem bell264_formula : (bellAt store table 264).fol = formula264 := by kernel_rfl

/-- The row of `s6/comp/$/mede/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mede/$/^0/$/^0/$».row : Row := row168

theorem «s6/comp/$/mede/$/^0/$/^0/$».row_at : table.get 168 = some «s6/comp/$/mede/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mede/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mede/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 56)) (Nomm.n0 8190) n1575)

theorem «s6/comp/$/mede/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mede/$/^0/$/^0/$».row.c = «s6/comp/$/mede/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mede/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mede/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mede/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mede/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mede/$/^0/$/^0/$».nomm :=
  «s6/comp/$/mede/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mede/$/^0/$/^0/$».row_at row168_checked gul t hx

/-- the formula of row 168: s6/comp/$/mede/$/^0/$/^0/$ -/
noncomputable def formula168 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x862)))))

@[link_gen] theorem bell168_formula : (bellAt store table 168).fol = formula168 := by kernel_rfl

/-- The row of `s6/comp/$/mede/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mede/$/^0/$».row : Row := row162

theorem «s6/comp/$/mede/$/^0/$».row_at : table.get 162 = some «s6/comp/$/mede/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mede/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mede/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 27) (Nomm.n0 1)) n1584)

theorem «s6/comp/$/mede/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mede/$/^0/$».row.c = «s6/comp/$/mede/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mede/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mede/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mede/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mede/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mede/$/^0/$».nomm :=
  «s6/comp/$/mede/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mede/$/^0/$».row_at row162_checked gul t hx

/-- The row of `s6/comp/$/mede/$`. -/
noncomputable abbrev «s6/comp/$/mede/$».row : Row := row129

theorem «s6/comp/$/mede/$».row_at : table.get 129 = some «s6/comp/$/mede/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mede/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mede/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1587)

theorem «s6/comp/$/mede/$».nomm_eq : nommOf store table «s6/comp/$/mede/$».row.c = «s6/comp/$/mede/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mede/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mede/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mede/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mede/$».row.f) = nommG lib gul t x «s6/comp/$/mede/$».nomm :=
  «s6/comp/$/mede/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mede/$».row_at row129_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
