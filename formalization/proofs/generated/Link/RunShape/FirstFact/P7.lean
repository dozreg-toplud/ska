import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `s6/comp/$/laze-past-if/$`. -/
noncomputable abbrev «s6/comp/$/laze-past-if/$».row : Row := row56

theorem «s6/comp/$/laze-past-if/$».row_at : table.get 56 = some «s6/comp/$/laze-past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past-if/$».nomm : Nomm := (Nomm.n6 n338 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n339)

theorem «s6/comp/$/laze-past-if/$».nomm_eq : nommOf store table «s6/comp/$/laze-past-if/$».row.c = «s6/comp/$/laze-past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past-if/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past-if/$».nomm :=
  «s6/comp/$/laze-past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past-if/$».row_at row56_checked gul t hx

/-- the formula of row 56: s6/comp/$/laze-past-if/$ -/
noncomputable def formula56 : Noun := (C (A 6) (C (C (A 6) x817) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x818))))))))))

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s6/comp/$/side/$`. -/
noncomputable abbrev «s6/comp/$/side/$».row : Row := row57

theorem «s6/comp/$/side/$».row_at : table.get 57 = some «s6/comp/$/side/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/side/$`, as the dump has it. -/
noncomputable def «s6/comp/$/side/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 118) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n1 (A 0)))) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 239) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 60)) (C (A 0) (A 122))) (C (A 0) (A 26)))) (C (A 0) (A 6))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 123).fol) (some (Prod.mk (bellAt store table 123) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 106).fol) (some (Prod.mk (bellAt store table 106) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/side/$».nomm_eq : nommOf store table «s6/comp/$/side/$».row.c = «s6/comp/$/side/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/side/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/side/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/side/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/side/$».row.f) = nommG lib gul t x «s6/comp/$/side/$».nomm :=
  «s6/comp/$/side/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/side/$».row_at row57_checked gul t hx

/-- the formula of row 57: s6/comp/$/side/$ -/
noncomputable def formula57 : Noun := (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- the formula of row 123: s15/turn/$ -/
noncomputable def formula123 : Noun := Pill.turn.battery

@[link_gen] theorem bell123_formula : (bellAt store table 123).fol = formula123 := by kernel_rfl

/-- The row of `s6/comp/$/laze-bound/$`. -/
noncomputable abbrev «s6/comp/$/laze-bound/$».row : Row := row58

theorem «s6/comp/$/laze-bound/$».row_at : table.get 58 = some «s6/comp/$/laze-bound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-bound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-bound/$».nomm : Nomm := (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 58))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno))))))) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 106).fol) (some (Prod.mk (bellAt store table 106) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/laze-bound/$».nomm_eq : nommOf store table «s6/comp/$/laze-bound/$».row.c = «s6/comp/$/laze-bound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-bound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-bound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-bound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-bound/$».row.f) = nommG lib gul t x «s6/comp/$/laze-bound/$».nomm :=
  «s6/comp/$/laze-bound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-bound/$».row_at row58_checked gul t hx

/-- the formula of row 58: s6/comp/$/laze-bound/$ -/
noncomputable def formula58 : Noun := (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x819))))

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- The row of `s6/comp/$/laze-side/$`. -/
noncomputable abbrev «s6/comp/$/laze-side/$».row : Row := row59

theorem «s6/comp/$/laze-side/$».row_at : table.get 59 = some «s6/comp/$/laze-side/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-side/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-side/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 118) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n1 (A 0)))) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 239) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 60)) (C (A 0) (A 122))) (C (A 0) (A 26)))) (C (A 0) (A 6))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 123).fol) (some (Prod.mk (bellAt store table 123) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 106).fol) (some (Prod.mk (bellAt store table 106) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-side/$».nomm_eq : nommOf store table «s6/comp/$/laze-side/$».row.c = «s6/comp/$/laze-side/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-side/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-side/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-side/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-side/$».row.f) = nommG lib gul t x «s6/comp/$/laze-side/$».nomm :=
  «s6/comp/$/laze-side/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-side/$».row_at row59_checked gul t hx

/-- the formula of row 59: s6/comp/$/laze-side/$ -/
noncomputable def formula59 : Noun := (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s6/comp/$/laze-sect/$`. -/
noncomputable abbrev «s6/comp/$/laze-sect/$».row : Row := row60

theorem «s6/comp/$/laze-sect/$».row_at : table.get 60 = some «s6/comp/$/laze-sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-sect/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n350)

theorem «s6/comp/$/laze-sect/$».nomm_eq : nommOf store table «s6/comp/$/laze-sect/$».row.c = «s6/comp/$/laze-sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-sect/$».row.f) = nommG lib gul t x «s6/comp/$/laze-sect/$».nomm :=
  «s6/comp/$/laze-sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-sect/$».row_at row60_checked gul t hx

/-- the formula of row 60: s6/comp/$/laze-sect/$ -/
noncomputable def formula60 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x822)))

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$/^0/$».row : Row := row61

theorem «s8/eval-finalized/$/^0/have/$/^0/$».row_at : table.get 61 = some «s8/eval-finalized/$/^0/have/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 29)) (Nomm.n1 (A 0)) n365)

theorem «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$/^0/$».row.c = «s8/eval-finalized/$/^0/have/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$/^0/$».row_at row61_checked gul t hx

/-- the formula of row 61: s8/eval-finalized/$/^0/have/$/^0/$ -/
noncomputable def formula61 : Noun := (C (A 6) x825)

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$».row : Row := row62

theorem «s8/eval-finalized/$/^0/have/$».row_at : table.get 62 = some «s8/eval-finalized/$/^0/have/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x825)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 61).fol) (some (Prod.mk (bellAt store table 61) (Prod.mk none Sock.dunno)))))))

theorem «s8/eval-finalized/$/^0/have/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$».row.c = «s8/eval-finalized/$/^0/have/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm :=
  «s8/eval-finalized/$/^0/have/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$».row_at row62_checked gul t hx

/-- the formula of row 62: s8/eval-finalized/$/^0/have/$ -/
noncomputable def formula62 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x825)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/$».row : Row := row63

theorem «s8/eval-finalized/$/^0/$».row_at : table.get 63 = some «s8/eval-finalized/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n396)

theorem «s8/eval-finalized/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/$».row.c = «s8/eval-finalized/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/$».row_at row63_checked gul t hx

/-- the formula of row 63: s8/eval-finalized/$/^0/$ -/
noncomputable def formula63 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x827) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x828) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh9321e1aa89c0)))))))))))))

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- the formula of row 71: None -/
noncomputable def formula71 : Noun := Pill.by.got.battery

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- the formula of row 124: s10/so/pull/$ -/
noncomputable def formula124 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell124_formula : (bellAt store table 124).fol = formula124 := by kernel_rfl

/-- the formula of row 125: s10/so/knit-fold/$ -/
noncomputable def formula125 : Noun := Pill.so.knit_fold.battery

@[link_gen] theorem bell125_formula : (bellAt store table 125).fol = formula125 := by kernel_rfl

/-- the formula of row 126: s10/so/purr/$ -/
noncomputable def formula126 : Noun := Pill.so.purr.battery

@[link_gen] theorem bell126_formula : (bellAt store table 126).fol = formula126 := by kernel_rfl

/-- the formula of row 127: s8/fold-dark/$ -/
noncomputable def formula127 : Noun := (C (A 6) x826)

@[link_gen] theorem bell127_formula : (bellAt store table 127).fol = formula127 := by kernel_rfl

/-- the formula of row 128: s10/so/darn/$ -/
noncomputable def formula128 : Noun := Pill.so.darn.battery

@[link_gen] theorem bell128_formula : (bellAt store table 128).fol = formula128 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
