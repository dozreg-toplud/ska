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

/-- The row of `s6/comp/$/soft-sane/$`. -/
noncomputable abbrev «s6/comp/$/soft-sane/$».row : Row := row72

theorem «s6/comp/$/soft-sane/$».row_at : table.get 72 = some «s6/comp/$/soft-sane/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-sane/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-sane/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x715))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 64510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 151).fol) (some (Prod.mk (bellAt store table 151) (Prod.mk none Sock.dunno))))))) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 71).fol) (some (Prod.mk (bellAt store table 71) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-sane/$».nomm_eq : nommOf store table «s6/comp/$/soft-sane/$».row.c = «s6/comp/$/soft-sane/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-sane/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-sane/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-sane/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-sane/$».row.f) = nommG lib gul t x «s6/comp/$/soft-sane/$».nomm :=
  «s6/comp/$/soft-sane/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-sane/$».row_at row72_checked gul t hx

/-- the formula of row 72: s6/comp/$/soft-sane/$ -/
noncomputable def formula72 : Noun := (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell72_formula : (bellAt store table 72).fol = formula72 := by kernel_rfl

/-- The row of `s6/comp/$/soft-end/$`. -/
noncomputable abbrev «s6/comp/$/soft-end/$».row : Row := row73

theorem «s6/comp/$/soft-end/$».row_at : table.get 73 = some «s6/comp/$/soft-end/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-end/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-end/$».nomm : Nomm := (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 64510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 157).fol) (some (Prod.mk (bellAt store table 157) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30))

theorem «s6/comp/$/soft-end/$».nomm_eq : nommOf store table «s6/comp/$/soft-end/$».row.c = «s6/comp/$/soft-end/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-end/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-end/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-end/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-end/$».row.f) = nommG lib gul t x «s6/comp/$/soft-end/$».nomm :=
  «s6/comp/$/soft-end/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-end/$».row_at row73_checked gul t hx

/-- the formula of row 73: s6/comp/$/soft-end/$ -/
noncomputable def formula73 : Noun := (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30))))

@[link_gen] theorem bell73_formula : (bellAt store table 73).fol = formula73 := by kernel_rfl

/-- The row of `s6/comp/$/soft-from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$/^0/$».row : Row := row74

theorem «s6/comp/$/soft-from/$/^0/$».row_at : table.get 74 = some «s6/comp/$/soft-from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 261118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 181).fol) (some (Prod.mk (bellAt store table 181) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$/^0/$».row.c = «s6/comp/$/soft-from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$/^0/$».nomm :=
  «s6/comp/$/soft-from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$/^0/$».row_at row74_checked gul t hx

/-- the formula of row 74: s6/comp/$/soft-from/$/^0/$ -/
noncomputable def formula74 : Noun := Pill.comp.h339ea2e68ca4

@[link_gen] theorem bell74_formula : (bellAt store table 74).fol = formula74 := by kernel_rfl

/-- The row of `s6/comp/$/soft-from/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$/^1/$».row : Row := row75

theorem «s6/comp/$/soft-from/$/^1/$».row_at : table.get 75 = some «s6/comp/$/soft-from/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 13) (Nomm.n0 1)) n558)

theorem «s6/comp/$/soft-from/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$/^1/$».row.c = «s6/comp/$/soft-from/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$/^1/$».nomm :=
  «s6/comp/$/soft-from/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$/^1/$».row_at row75_checked gul t hx

/-- the formula of row 75: s6/comp/$/soft-from/$/^1/$ -/
noncomputable def formula75 : Noun := (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) x719)))

@[link_gen] theorem bell75_formula : (bellAt store table 75).fol = formula75 := by kernel_rfl

/-- The row of `s6/comp/$/soft-from/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$».row : Row := row76

theorem «s6/comp/$/soft-from/$».row_at : table.get 76 = some «s6/comp/$/soft-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 30)) n566)

theorem «s6/comp/$/soft-from/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$».row.c = «s6/comp/$/soft-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$».nomm :=
  «s6/comp/$/soft-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$».row_at row76_checked gul t hx

/-- the formula of row 76: s6/comp/$/soft-from/$ -/
noncomputable def formula76 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x720 x722))))))))

@[link_gen] theorem bell76_formula : (bellAt store table 76).fol = formula76 := by kernel_rfl

/-- the formula of row 178: s15/lien/$ -/
noncomputable def formula178 : Noun := Pill.lien.battery

@[link_gen] theorem bell178_formula : (bellAt store table 178).fol = formula178 := by kernel_rfl

/-- the formula of row 179: s15/spin/$ -/
noncomputable def formula179 : Noun := Pill.spin.battery

@[link_gen] theorem bell179_formula : (bellAt store table 179).fol = formula179 := by kernel_rfl

/-- The row of `s6/need-ord-edit/$`. -/
noncomputable abbrev «s6/need-ord-edit/$».row : Row := row77

theorem «s6/need-ord-edit/$».row_at : table.get 77 = some «s6/need-ord-edit/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-edit/$`, as the dump has it. -/
noncomputable def «s6/need-ord-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 13) (Nomm.n1 (C (A 1701736302) (A 0)))) n576)

theorem «s6/need-ord-edit/$».nomm_eq : nommOf store table «s6/need-ord-edit/$».row.c = «s6/need-ord-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-edit/$».row.f) = nommG lib gul t x «s6/need-ord-edit/$».nomm :=
  «s6/need-ord-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-edit/$».row_at row77_checked gul t hx

/-- the formula of row 77: s6/need-ord-edit/$ -/
noncomputable def formula77 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x726))

@[link_gen] theorem bell77_formula : (bellAt store table 77).fol = formula77 := by kernel_rfl

/-- The row of `s6/sound-far/$`. -/
noncomputable abbrev «s6/sound-far/$».row : Row := row78

theorem «s6/sound-far/$».row_at : table.get 78 = some «s6/sound-far/$».row := by kernel_rfl

/-- The nomm of `s6/sound-far/$`, as the dump has it. -/
noncomputable def «s6/sound-far/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)))) (Nomm.n1 (A 0)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x734))))) (some (Prod.mk (bellAt store table 156) (Prod.mk (some (A 0)) Sock.dunno)))))

theorem «s6/sound-far/$».nomm_eq : nommOf store table «s6/sound-far/$».row.c = «s6/sound-far/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sound-far/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sound-far/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sound-far/$».row.k x) :
    minkR lib gul t x (store.env «s6/sound-far/$».row.f) = nommG lib gul t x «s6/sound-far/$».nomm :=
  «s6/sound-far/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sound-far/$».row_at row78_checked gul t hx

/-- the formula of row 78: s6/sound-far/$ -/
noncomputable def formula78 : Noun := (C (A 6) x735)

@[link_gen] theorem bell78_formula : (bellAt store table 78).fol = formula78 := by kernel_rfl

/-- the formula of row 156: None -/
noncomputable def formula156 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x734))))

@[link_gen] theorem bell156_formula : (bellAt store table 156).fol = formula156 := by kernel_rfl

/-- The row of `s6/comp/$/sound/$`. -/
noncomputable abbrev «s6/comp/$/sound/$».row : Row := row79

theorem «s6/comp/$/sound/$».row_at : table.get 79 = some «s6/comp/$/sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sound/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x735)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2109947171381565550451) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 29) (Nomm.cons (Nomm.n0 1016) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 78).fol) (some (Prod.mk (bellAt store table 78) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sound/$».nomm_eq : nommOf store table «s6/comp/$/sound/$».row.c = «s6/comp/$/sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sound/$».row.f) = nommG lib gul t x «s6/comp/$/sound/$».nomm :=
  «s6/comp/$/sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sound/$».row_at row79_checked gul t hx

/-- the formula of row 79: s6/comp/$/sound/$ -/
noncomputable def formula79 : Noun := (C (A 8) (C (C (A 9) (C (A 5460) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 1016)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell79_formula : (bellAt store table 79).fol = formula79 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
