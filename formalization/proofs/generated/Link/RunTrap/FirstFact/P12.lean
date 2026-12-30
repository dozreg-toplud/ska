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

/-- The row of `s6/comp/$/into-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$/^0/$».row : Row := row96

theorem «s6/comp/$/into-need/$/^0/$».row_at : table.get 96 = some «s6/comp/$/into-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 124)) n1349 n1362)

theorem «s6/comp/$/into-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$/^0/$».row.c = «s6/comp/$/into-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$/^0/$».nomm :=
  «s6/comp/$/into-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$/^0/$».row_at row96_checked gul t hx

/-- the formula of row 96: s6/comp/$/into-need/$/^0/$ -/
noncomputable def formula96 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x806) (C (A 8) Pill.comp.h7f0bba18e59c))))

@[link_gen] theorem bell96_formula : (bellAt store table 96).fol = formula96 := by kernel_rfl

/-- the formula of row 234: s15/roll/$ -/
noncomputable def formula234 : Noun := Pill.roll.battery

@[link_gen] theorem bell234_formula : (bellAt store table 234).fol = formula234 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$».row : Row := row97

theorem «s6/comp/$/into-need/$».row_at : table.get 97 = some «s6/comp/$/into-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.n0 30)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x806) (C (A 8) Pill.comp.h7f0bba18e59c))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 96).fol) (some (Prod.mk (bellAt store table 96) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/into-need/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$».row.c = «s6/comp/$/into-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$».nomm :=
  «s6/comp/$/into-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$».row_at row97_checked gul t hx

/-- the formula of row 97: s6/comp/$/into-need/$ -/
noncomputable def formula97 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x807)))))

@[link_gen] theorem bell97_formula : (bellAt store table 97).fol = formula97 := by kernel_rfl

/-- The row of `s6/comp/$/into-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-sure/$/^0/$».row : Row := row98

theorem «s6/comp/$/into-sure/$/^0/$».row_at : table.get 98 = some «s6/comp/$/into-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 60)) (Nomm.n0 0) n1369)

theorem «s6/comp/$/into-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-sure/$/^0/$».row.c = «s6/comp/$/into-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-sure/$/^0/$».nomm :=
  «s6/comp/$/into-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-sure/$/^0/$».row_at row98_checked gul t hx

/-- the formula of row 98: s6/comp/$/into-sure/$/^0/$ -/
noncomputable def formula98 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.h7824c2afe038)))

@[link_gen] theorem bell98_formula : (bellAt store table 98).fol = formula98 := by kernel_rfl

/-- The row of `s6/comp/$/into-sure/$`. -/
noncomputable abbrev «s6/comp/$/into-sure/$».row : Row := row99

theorem «s6/comp/$/into-sure/$».row_at : table.get 99 = some «s6/comp/$/into-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-sure/$».nomm : Nomm := (Nomm.n7 n1373 n1374)

theorem «s6/comp/$/into-sure/$».nomm_eq : nommOf store table «s6/comp/$/into-sure/$».row.c = «s6/comp/$/into-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-sure/$».row.f) = nommG lib gul t x «s6/comp/$/into-sure/$».nomm :=
  «s6/comp/$/into-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-sure/$».row_at row99_checked gul t hx

/-- the formula of row 99: s6/comp/$/into-sure/$ -/
noncomputable def formula99 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x808) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x809)))))

@[link_gen] theorem bell99_formula : (bellAt store table 99).fol = formula99 := by kernel_rfl

/-- the formula of row 235: s15/roll/$ -/
noncomputable def formula235 : Noun := Pill.roll.battery

@[link_gen] theorem bell235_formula : (bellAt store table 235).fol = formula235 := by kernel_rfl

/-- The row of `s6/comp/$/need-from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/need-from/$/^0/$».row : Row := row100

theorem «s6/comp/$/need-from/$/^0/$».row_at : table.get 100 = some «s6/comp/$/need-from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-from/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) (Nomm.n0 29) n1379)

theorem «s6/comp/$/need-from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/need-from/$/^0/$».row.c = «s6/comp/$/need-from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/need-from/$/^0/$».nomm :=
  «s6/comp/$/need-from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-from/$/^0/$».row_at row100_checked gul t hx

/-- the formula of row 100: s6/comp/$/need-from/$/^0/$ -/
noncomputable def formula100 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x810))))))

@[link_gen] theorem bell100_formula : (bellAt store table 100).fol = formula100 := by kernel_rfl

/-- The row of `s6/comp/$/need-from/$`. -/
noncomputable abbrev «s6/comp/$/need-from/$».row : Row := row101

theorem «s6/comp/$/need-from/$».row_at : table.get 101 = some «s6/comp/$/need-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-from/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x810))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 100).fol) (some (Prod.mk (bellAt store table 100) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/need-from/$».nomm_eq : nommOf store table «s6/comp/$/need-from/$».row.c = «s6/comp/$/need-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-from/$».row.f) = nommG lib gul t x «s6/comp/$/need-from/$».nomm :=
  «s6/comp/$/need-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-from/$».row_at row101_checked gul t hx

/-- the formula of row 101: s6/comp/$/need-from/$ -/
noncomputable def formula101 : Noun := (C (A 6) x811)

@[link_gen] theorem bell101_formula : (bellAt store table 101).fol = formula101 := by kernel_rfl

/-- The row of `s6/comp/$/soft-into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-into/$/^0/$».row : Row := row102

theorem «s6/comp/$/soft-into/$/^0/$».row_at : table.get 102 = some «s6/comp/$/soft-into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-into/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 14)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 124)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.cons (Nomm.n0 254) (Nomm.n0 6)) (Nomm.n0 16382)) n1393)

theorem «s6/comp/$/soft-into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-into/$/^0/$».row.c = «s6/comp/$/soft-into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-into/$/^0/$».nomm :=
  «s6/comp/$/soft-into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-into/$/^0/$».row_at row102_checked gul t hx

/-- the formula of row 102: s6/comp/$/soft-into/$/^0/$ -/
noncomputable def formula102 : Noun := (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x816))))

@[link_gen] theorem bell102_formula : (bellAt store table 102).fol = formula102 := by kernel_rfl

/-- The row of `s6/comp/$/soft-into/$`. -/
noncomputable abbrev «s6/comp/$/soft-into/$».row : Row := row103

theorem «s6/comp/$/soft-into/$».row_at : table.get 103 = some «s6/comp/$/soft-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-into/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.n0 115)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 72).fol) (some (Prod.mk (bellAt store table 72) (Prod.mk none Sock.dunno)))))) n1410 (Nomm.n0 0))

theorem «s6/comp/$/soft-into/$».nomm_eq : nommOf store table «s6/comp/$/soft-into/$».row.c = «s6/comp/$/soft-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-into/$».row.f) = nommG lib gul t x «s6/comp/$/soft-into/$».nomm :=
  «s6/comp/$/soft-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-into/$».row_at row103_checked gul t hx

/-- the formula of row 103: s6/comp/$/soft-into/$ -/
noncomputable def formula103 : Noun := (C (A 6) x817)

@[link_gen] theorem bell103_formula : (bellAt store table 103).fol = formula103 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
