import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `s6/comp/$/laze-soft-ok/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-soft-ok/$/^0/$».row : Row := row24

theorem «s6/comp/$/laze-soft-ok/$/^0/$».row_at : table.get 24 = some «s6/comp/$/laze-soft-ok/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-soft-ok/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-soft-ok/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 522238) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 98).fol) (some (Prod.mk (bellAt store table 98) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x877)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 125) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x850)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))

theorem «s6/comp/$/laze-soft-ok/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-soft-ok/$/^0/$».row.c = «s6/comp/$/laze-soft-ok/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-soft-ok/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-soft-ok/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-soft-ok/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-soft-ok/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-soft-ok/$/^0/$».nomm :=
  «s6/comp/$/laze-soft-ok/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-soft-ok/$/^0/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/comp/$/laze-soft-ok/$/^0/$ -/
noncomputable def formula24 : Noun := (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 522238))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x878))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 98: None -/
noncomputable def formula98 : Noun := Pill.in.has.battery

@[link_gen] theorem bell98_formula : (bellAt store table 98).fol = formula98 := by kernel_rfl

/-- The row of `s6/comp/$/laze-soft-ok/$`. -/
noncomputable abbrev «s6/comp/$/laze-soft-ok/$».row : Row := row25

theorem «s6/comp/$/laze-soft-ok/$».row_at : table.get 25 = some «s6/comp/$/laze-soft-ok/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-soft-ok/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-soft-ok/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 522238))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x878))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 99).fol) (some (Prod.mk (bellAt store table 99) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-soft-ok/$».nomm_eq : nommOf store table «s6/comp/$/laze-soft-ok/$».row.c = «s6/comp/$/laze-soft-ok/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-soft-ok/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-soft-ok/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-soft-ok/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-soft-ok/$».row.f) = nommG lib gul t x «s6/comp/$/laze-soft-ok/$».nomm :=
  «s6/comp/$/laze-soft-ok/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-soft-ok/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/comp/$/laze-soft-ok/$ -/
noncomputable def formula25 : Noun := (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x879))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 99: s15/levy/$ -/
noncomputable def formula99 : Noun := Pill.levy.battery

@[link_gen] theorem bell99_formula : (bellAt store table 99).fol = formula99 := by kernel_rfl

/-- The row of `s6/comp/$/laze-lerf/$`. -/
noncomputable abbrev «s6/comp/$/laze-lerf/$».row : Row := row26

theorem «s6/comp/$/laze-lerf/$».row_at : table.get 26 = some «s6/comp/$/laze-lerf/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-lerf/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-lerf/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n10 2 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 12)) (Nomm.n0 1)) n116)

theorem «s6/comp/$/laze-lerf/$».nomm_eq : nommOf store table «s6/comp/$/laze-lerf/$».row.c = «s6/comp/$/laze-lerf/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-lerf/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-lerf/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-lerf/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-lerf/$».row.f) = nommG lib gul t x «s6/comp/$/laze-lerf/$».nomm :=
  «s6/comp/$/laze-lerf/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-lerf/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/laze-lerf/$ -/
noncomputable def formula26 : Noun := (C (A 8) x882)

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s8/safe-nomm/$`. -/
noncomputable abbrev «s8/safe-nomm/$».row : Row := row27

theorem «s8/safe-nomm/$».row_at : table.get 27 = some «s8/safe-nomm/$».row := by kernel_rfl

/-- The nomm of `s8/safe-nomm/$`, as the dump has it. -/
noncomputable def «s8/safe-nomm/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n127)

theorem «s8/safe-nomm/$».nomm_eq : nommOf store table «s8/safe-nomm/$».row.c = «s8/safe-nomm/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe-nomm/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe-nomm/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-nomm/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe-nomm/$».row.f) = nommG lib gul t x «s8/safe-nomm/$».nomm :=
  «s8/safe-nomm/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe-nomm/$».row_at row27_checked gul t hx

/-- the formula of row 27: s8/safe-nomm/$ -/
noncomputable def formula27 : Noun := Pill.safe_nomm.battery

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s8/safe-fol-fol/$`. -/
noncomputable abbrev «s8/safe-fol-fol/$».row : Row := row28

theorem «s8/safe-fol-fol/$».row_at : table.get 28 = some «s8/safe-fol-fol/$».row := by kernel_rfl

/-- The nomm of `s8/safe-fol-fol/$`, as the dump has it. -/
noncomputable def «s8/safe-fol-fol/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n136)

theorem «s8/safe-fol-fol/$».nomm_eq : nommOf store table «s8/safe-fol-fol/$».row.c = «s8/safe-fol-fol/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe-fol-fol/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe-fol-fol/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-fol-fol/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe-fol-fol/$».row.f) = nommG lib gul t x «s8/safe-fol-fol/$».nomm :=
  «s8/safe-fol-fol/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe-fol-fol/$».row_at row28_checked gul t hx

/-- the formula of row 28: s8/safe-fol-fol/$ -/
noncomputable def formula28 : Noun := Pill.safe_fol_fol.battery

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s6/none-equivalent/$`. -/
noncomputable abbrev «s6/none-equivalent/$».row : Row := row29

theorem «s6/none-equivalent/$».row_at : table.get 29 = some «s6/none-equivalent/$».row := by kernel_rfl

/-- The nomm of `s6/none-equivalent/$`, as the dump has it. -/
noncomputable def «s6/none-equivalent/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x884)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 31)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 100).fol) (some (Prod.mk (bellAt store table 100) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/none-equivalent/$».nomm_eq : nommOf store table «s6/none-equivalent/$».row.c = «s6/none-equivalent/$».nomm := by kernel_rfl

/-- **The first fact of `s6/none-equivalent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/none-equivalent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/none-equivalent/$».row.k x) :
    minkR lib gul t x (store.env «s6/none-equivalent/$».row.f) = nommG lib gul t x «s6/none-equivalent/$».nomm :=
  «s6/none-equivalent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/none-equivalent/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/none-equivalent/$ -/
noncomputable def formula29 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x885) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 100: s15/levy/$ -/
noncomputable def formula100 : Noun := Pill.levy.battery

@[link_gen] theorem bell100_formula : (bellAt store table 100).fol = formula100 := by kernel_rfl

/-- The row of `s6/comp/$/laze-none-equivalent/$`. -/
noncomputable abbrev «s6/comp/$/laze-none-equivalent/$».row : Row := row30

theorem «s6/comp/$/laze-none-equivalent/$».row_at : table.get 30 = some «s6/comp/$/laze-none-equivalent/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-none-equivalent/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-none-equivalent/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x884)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 511)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 101).fol) (some (Prod.mk (bellAt store table 101) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/comp/$/laze-none-equivalent/$».nomm_eq : nommOf store table «s6/comp/$/laze-none-equivalent/$».row.c = «s6/comp/$/laze-none-equivalent/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-none-equivalent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-none-equivalent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-none-equivalent/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-none-equivalent/$».row.f) = nommG lib gul t x «s6/comp/$/laze-none-equivalent/$».nomm :=
  «s6/comp/$/laze-none-equivalent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-none-equivalent/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/laze-none-equivalent/$ -/
noncomputable def formula30 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 6) (C (C (A 8) x886) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 101: s15/levy/$ -/
noncomputable def formula101 : Noun := Pill.levy.battery

@[link_gen] theorem bell101_formula : (bellAt store table 101).fol = formula101 := by kernel_rfl

/-- The row of `s6/comp/$/split-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/split-sure/$/^0/$».row : Row := row31

theorem «s6/comp/$/split-sure/$/^0/$».row_at : table.get 31 = some «s6/comp/$/split-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n146)

theorem «s6/comp/$/split-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/split-sure/$/^0/$».row.c = «s6/comp/$/split-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/split-sure/$/^0/$».nomm :=
  «s6/comp/$/split-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-sure/$/^0/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/split-sure/$/^0/$ -/
noncomputable def formula31 : Noun := (C (A 6) x889)

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 78: None -/
noncomputable def formula78 : Noun := Pill.in.put.battery

@[link_gen] theorem bell78_formula : (bellAt store table 78).fol = formula78 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
