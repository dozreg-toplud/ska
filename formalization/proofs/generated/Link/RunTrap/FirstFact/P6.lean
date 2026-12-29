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

/-- The row of `s6/comp/$/ent-if/$`. -/
noncomputable abbrev «s6/comp/$/ent-if/$».row : Row := row48

theorem «s6/comp/$/ent-if/$».row_at : table.get 48 = some «s6/comp/$/ent-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/ent-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/ent-if/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x612)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/ent-if/$».nomm_eq : nommOf store table «s6/comp/$/ent-if/$».row.c = «s6/comp/$/ent-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/ent-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/ent-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/ent-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/ent-if/$».row.f) = nommG lib gul t x «s6/comp/$/ent-if/$».nomm :=
  «s6/comp/$/ent-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/ent-if/$».row_at row48_checked gul t hx

/-- the formula of row 48: s6/comp/$/ent-if/$ -/
noncomputable def formula48 : Noun := (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- The row of `s6/comp/$/lazy-bound/$`. -/
noncomputable abbrev «s6/comp/$/lazy-bound/$».row : Row := row49

theorem «s6/comp/$/lazy-bound/$».row_at : table.get 49 = some «s6/comp/$/lazy-bound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-bound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-bound/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n339)

theorem «s6/comp/$/lazy-bound/$».nomm_eq : nommOf store table «s6/comp/$/lazy-bound/$».row.c = «s6/comp/$/lazy-bound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-bound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-bound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-bound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-bound/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-bound/$».nomm :=
  «s6/comp/$/lazy-bound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-bound/$».row_at row49_checked gul t hx

/-- the formula of row 49: s6/comp/$/lazy-bound/$ -/
noncomputable def formula49 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x662)))))))

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$/^0/$».row : Row := row50

theorem «s6/comp/$/mono-try-call/$/^0/$».row_at : table.get 50 = some «s6/comp/$/mono-try-call/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 504)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n386)

theorem «s6/comp/$/mono-try-call/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$/^0/$».row.c = «s6/comp/$/mono-try-call/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$/^0/$».nomm :=
  «s6/comp/$/mono-try-call/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$/^0/$».row_at row50_checked gul t hx

/-- the formula of row 50: s6/comp/$/mono-try-call/$/^0/$ -/
noncomputable def formula50 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x674)))))))

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$».row : Row := row51

theorem «s6/comp/$/mono-try-call/$».row_at : table.get 51 = some «s6/comp/$/mono-try-call/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 119) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x674)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/mono-try-call/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$».row.c = «s6/comp/$/mono-try-call/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$».nomm :=
  «s6/comp/$/mono-try-call/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$».row_at row51_checked gul t hx

/-- the formula of row 51: s6/comp/$/mono-try-call/$ -/
noncomputable def formula51 : Noun := (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x675 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s6/comp/$/need-ord-alloc-regs/$`. -/
noncomputable abbrev «s6/comp/$/need-ord-alloc-regs/$».row : Row := row52

theorem «s6/comp/$/need-ord-alloc-regs/$».row_at : table.get 52 = some «s6/comp/$/need-ord-alloc-regs/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-ord-alloc-regs/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-ord-alloc-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 30)) n409)

theorem «s6/comp/$/need-ord-alloc-regs/$».nomm_eq : nommOf store table «s6/comp/$/need-ord-alloc-regs/$».row.c = «s6/comp/$/need-ord-alloc-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-ord-alloc-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-ord-alloc-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-ord-alloc-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-ord-alloc-regs/$».row.f) = nommG lib gul t x «s6/comp/$/need-ord-alloc-regs/$».nomm :=
  «s6/comp/$/need-ord-alloc-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-ord-alloc-regs/$».row_at row52_checked gul t hx

/-- the formula of row 52: s6/comp/$/need-ord-alloc-regs/$ -/
noncomputable def formula52 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x676 x684))))))

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s6/comp/$/run/$/^0/simple-next`. -/
noncomputable abbrev «s6/comp/$/run/$/^0/simple-next».row : Row := row53

theorem «s6/comp/$/run/$/^0/simple-next».row_at : table.get 53 = some «s6/comp/$/run/$/^0/simple-next».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$/^0/simple-next`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$/^0/simple-next».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1954047342)) (Nomm.n0 236)) (Nomm.cons (Nomm.n0 118) (Nomm.n0 62)) n420)

theorem «s6/comp/$/run/$/^0/simple-next».nomm_eq : nommOf store table «s6/comp/$/run/$/^0/simple-next».row.c = «s6/comp/$/run/$/^0/simple-next».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$/^0/simple-next`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$/^0/simple-next».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/simple-next».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$/^0/simple-next».row.f) = nommG lib gul t x «s6/comp/$/run/$/^0/simple-next».nomm :=
  «s6/comp/$/run/$/^0/simple-next».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$/^0/simple-next».row_at row53_checked gul t hx

/-- the formula of row 53: s6/comp/$/run/$/^0/simple-next -/
noncomputable def formula53 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) x121))

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- The row of `s6/comp/$/side/$`. -/
noncomputable abbrev «s6/comp/$/side/$».row : Row := row54

theorem «s6/comp/$/side/$».row_at : table.get 54 = some «s6/comp/$/side/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/side/$`, as the dump has it. -/
noncomputable def «s6/comp/$/side/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 118) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n1 (A 0)))) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 239) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 60)) (C (A 0) (A 122))) (C (A 0) (A 26)))) (C (A 0) (A 6))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 224).fol) (some (Prod.mk (bellAt store table 224) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 177).fol) (some (Prod.mk (bellAt store table 177) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/side/$».nomm_eq : nommOf store table «s6/comp/$/side/$».row.c = «s6/comp/$/side/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/side/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/side/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/side/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/side/$».row.f) = nommG lib gul t x «s6/comp/$/side/$».nomm :=
  «s6/comp/$/side/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/side/$».row_at row54_checked gul t hx

/-- the formula of row 54: s6/comp/$/side/$ -/
noncomputable def formula54 : Noun := (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- the formula of row 224: s15/turn/$ -/
noncomputable def formula224 : Noun := Pill.turn.battery

@[link_gen] theorem bell224_formula : (bellAt store table 224).fol = formula224 := by kernel_rfl

/-- The row of `s6/comp/$/laze-bound/$`. -/
noncomputable abbrev «s6/comp/$/laze-bound/$».row : Row := row55

theorem «s6/comp/$/laze-bound/$».row_at : table.get 55 = some «s6/comp/$/laze-bound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-bound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-bound/$».nomm : Nomm := (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 58))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno))))))) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 177).fol) (some (Prod.mk (bellAt store table 177) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/laze-bound/$».nomm_eq : nommOf store table «s6/comp/$/laze-bound/$».row.c = «s6/comp/$/laze-bound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-bound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-bound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-bound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-bound/$».row.f) = nommG lib gul t x «s6/comp/$/laze-bound/$».nomm :=
  «s6/comp/$/laze-bound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-bound/$».row_at row55_checked gul t hx

/-- the formula of row 55: s6/comp/$/laze-bound/$ -/
noncomputable def formula55 : Noun := (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x685))))

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
