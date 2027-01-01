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

/-- The row of `s6/sound-far/$`. -/
noncomputable abbrev «s6/sound-far/$».row : Row := row56

theorem «s6/sound-far/$».row_at : table.get 56 = some «s6/sound-far/$».row := by kernel_rfl

/-- The nomm of `s6/sound-far/$`, as the dump has it. -/
noncomputable def «s6/sound-far/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)))) (Nomm.n1 (A 0)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 6) x885) (C (A 6) x890))))))) (some (Prod.mk (bellAt store table 73) (Prod.mk (some (A 0)) Sock.dunno)))))

theorem «s6/sound-far/$».nomm_eq : nommOf store table «s6/sound-far/$».row.c = «s6/sound-far/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sound-far/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sound-far/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sound-far/$».row.k x) :
    minkR lib gul t x (store.env «s6/sound-far/$».row.f) = nommG lib gul t x «s6/sound-far/$».nomm :=
  «s6/sound-far/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sound-far/$».row_at row56_checked gul t hx

/-- the formula of row 56: s6/sound-far/$ -/
noncomputable def formula56 : Noun := (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))))))))) x891))

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- the formula of row 73: None -/
noncomputable def formula73 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 6) x885) (C (A 6) x890))))))

@[link_gen] theorem bell73_formula : (bellAt store table 73).fol = formula73 := by kernel_rfl

/-- The row of `s6/comp/$/sound/$`. -/
noncomputable abbrev «s6/comp/$/sound/$».row : Row := row57

theorem «s6/comp/$/sound/$».row_at : table.get 57 = some «s6/comp/$/sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sound/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))))))))) x891))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2109947171381565550451) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 29) (Nomm.cons (Nomm.n0 2036) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 56).fol) (some (Prod.mk (bellAt store table 56) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sound/$».nomm_eq : nommOf store table «s6/comp/$/sound/$».row.c = «s6/comp/$/sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sound/$».row.f) = nommG lib gul t x «s6/comp/$/sound/$».nomm :=
  «s6/comp/$/sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sound/$».row_at row57_checked gul t hx

/-- the formula of row 57: s6/comp/$/sound/$ -/
noncomputable def formula57 : Noun := (C (A 8) (C (C (A 9) (C (A 11182) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- The row of `s6/comp/$/laze-past-if/$`. -/
noncomputable abbrev «s6/comp/$/laze-past-if/$».row : Row := row58

theorem «s6/comp/$/laze-past-if/$».row_at : table.get 58 = some «s6/comp/$/laze-past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past-if/$».nomm : Nomm := (Nomm.n6 n332 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n333)

theorem «s6/comp/$/laze-past-if/$».nomm_eq : nommOf store table «s6/comp/$/laze-past-if/$».row.c = «s6/comp/$/laze-past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past-if/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past-if/$».nomm :=
  «s6/comp/$/laze-past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past-if/$».row_at row58_checked gul t hx

/-- the formula of row 58: s6/comp/$/laze-past-if/$ -/
noncomputable def formula58 : Noun := (C (A 6) (C (C (A 6) x893) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x894))))))))))

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- The row of `s6/comp/$/side/$`. -/
noncomputable abbrev «s6/comp/$/side/$».row : Row := row59

theorem «s6/comp/$/side/$».row_at : table.get 59 = some «s6/comp/$/side/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/side/$`, as the dump has it. -/
noncomputable def «s6/comp/$/side/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 118) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n1 (A 0)))) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 239) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 60)) (C (A 0) (A 122))) (C (A 0) (A 26)))) (C (A 0) (A 6))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 126).fol) (some (Prod.mk (bellAt store table 126) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 108).fol) (some (Prod.mk (bellAt store table 108) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/side/$».nomm_eq : nommOf store table «s6/comp/$/side/$».row.c = «s6/comp/$/side/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/side/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/side/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/side/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/side/$».row.f) = nommG lib gul t x «s6/comp/$/side/$».nomm :=
  «s6/comp/$/side/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/side/$».row_at row59_checked gul t hx

/-- the formula of row 59: s6/comp/$/side/$ -/
noncomputable def formula59 : Noun := (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- the formula of row 126: s15/turn/$ -/
noncomputable def formula126 : Noun := Pill.turn.battery

@[link_gen] theorem bell126_formula : (bellAt store table 126).fol = formula126 := by kernel_rfl

/-- The row of `s6/comp/$/laze-bound/$`. -/
noncomputable abbrev «s6/comp/$/laze-bound/$».row : Row := row60

theorem «s6/comp/$/laze-bound/$».row_at : table.get 60 = some «s6/comp/$/laze-bound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-bound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-bound/$».nomm : Nomm := (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 58))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 108).fol) (some (Prod.mk (bellAt store table 108) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/laze-bound/$».nomm_eq : nommOf store table «s6/comp/$/laze-bound/$».row.c = «s6/comp/$/laze-bound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-bound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-bound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-bound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-bound/$».row.f) = nommG lib gul t x «s6/comp/$/laze-bound/$».nomm :=
  «s6/comp/$/laze-bound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-bound/$».row_at row60_checked gul t hx

/-- the formula of row 60: s6/comp/$/laze-bound/$ -/
noncomputable def formula60 : Noun := (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) x895))))

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- The row of `s6/comp/$/laze-side/$`. -/
noncomputable abbrev «s6/comp/$/laze-side/$».row : Row := row61

theorem «s6/comp/$/laze-side/$».row_at : table.get 61 = some «s6/comp/$/laze-side/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-side/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-side/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 118) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n1 (A 0)))) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 239) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 60)) (C (A 0) (A 122))) (C (A 0) (A 26)))) (C (A 0) (A 6))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 126).fol) (some (Prod.mk (bellAt store table 126) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 108).fol) (some (Prod.mk (bellAt store table 108) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-side/$».nomm_eq : nommOf store table «s6/comp/$/laze-side/$».row.c = «s6/comp/$/laze-side/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-side/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-side/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-side/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-side/$».row.f) = nommG lib gul t x «s6/comp/$/laze-side/$».nomm :=
  «s6/comp/$/laze-side/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-side/$».row_at row61_checked gul t hx

/-- the formula of row 61: s6/comp/$/laze-side/$ -/
noncomputable def formula61 : Noun := (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.comp.hf2d82cd4589c)))) Pill.comp.hcd92c76ff523)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- The row of `s6/comp/$/laze-sect/$`. -/
noncomputable abbrev «s6/comp/$/laze-sect/$».row : Row := row62

theorem «s6/comp/$/laze-sect/$».row_at : table.get 62 = some «s6/comp/$/laze-sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-sect/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n344)

theorem «s6/comp/$/laze-sect/$».nomm_eq : nommOf store table «s6/comp/$/laze-sect/$».row.c = «s6/comp/$/laze-sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-sect/$».row.f) = nommG lib gul t x «s6/comp/$/laze-sect/$».nomm :=
  «s6/comp/$/laze-sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-sect/$».row_at row62_checked gul t hx

/-- the formula of row 62: s6/comp/$/laze-sect/$ -/
noncomputable def formula62 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x898)))

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$/^0/$».row : Row := row63

theorem «s8/eval-finalized/$/^0/have/$/^0/$».row_at : table.get 63 = some «s8/eval-finalized/$/^0/have/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 29)) (Nomm.n1 (A 0)) n359)

theorem «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$/^0/$».row.c = «s8/eval-finalized/$/^0/have/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$/^0/$».row_at row63_checked gul t hx

/-- the formula of row 63: s8/eval-finalized/$/^0/have/$/^0/$ -/
noncomputable def formula63 : Noun := (C (A 6) x901)

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
