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

/-- The row of `s6/comp/$/laze-split-sure/$`. -/
noncomputable abbrev «s6/comp/$/laze-split-sure/$».row : Row := row32

theorem «s6/comp/$/laze-split-sure/$».row_at : table.get 32 = some «s6/comp/$/laze-split-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-split-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-split-sure/$».nomm : Nomm := (Nomm.n7 n151 n158)

theorem «s6/comp/$/laze-split-sure/$».nomm_eq : nommOf store table «s6/comp/$/laze-split-sure/$».row.c = «s6/comp/$/laze-split-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-split-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-split-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-split-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-split-sure/$».row.f) = nommG lib gul t x «s6/comp/$/laze-split-sure/$».nomm :=
  «s6/comp/$/laze-split-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-split-sure/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/laze-split-sure/$ -/
noncomputable def formula32 : Noun := (C (A 8) x893)

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- the formula of row 102: s15/roll/$ -/
noncomputable def formula102 : Noun := Pill.roll.battery

@[link_gen] theorem bell102_formula : (bellAt store table 102).fol = formula102 := by kernel_rfl

/-- The row of `s6/comp/$/ent-if/$`. -/
noncomputable abbrev «s6/comp/$/ent-if/$».row : Row := row33

theorem «s6/comp/$/ent-if/$».row_at : table.get 33 = some «s6/comp/$/ent-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/ent-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/ent-if/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x884)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/ent-if/$».nomm_eq : nommOf store table «s6/comp/$/ent-if/$».row.c = «s6/comp/$/ent-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/ent-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/ent-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/ent-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/ent-if/$».row.f) = nommG lib gul t x «s6/comp/$/ent-if/$».nomm :=
  «s6/comp/$/ent-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/ent-if/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/ent-if/$ -/
noncomputable def formula33 : Noun := (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- The row of `s6/comp/$/laze-split/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-split/$/^0/$».row : Row := row34

theorem «s6/comp/$/laze-split/$/^0/$».row_at : table.get 34 = some «s6/comp/$/laze-split/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-split/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-split/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x893)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 122) (Nomm.n0 12))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 122) (Nomm.n0 13))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/laze-split/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-split/$/^0/$».row.c = «s6/comp/$/laze-split/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-split/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-split/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-split/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-split/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-split/$/^0/$».nomm :=
  «s6/comp/$/laze-split/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-split/$/^0/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/comp/$/laze-split/$/^0/$ -/
noncomputable def formula34 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 192471) (C (A 0) (A 63)))) Pill.comp.h33e37faac32a)) Pill.comp.h0a0706207be3))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- The row of `s6/comp/$/laze-split/$`. -/
noncomputable abbrev «s6/comp/$/laze-split/$».row : Row := row35

theorem «s6/comp/$/laze-split/$».row_at : table.get 35 = some «s6/comp/$/laze-split/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-split/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-split/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x893)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n167)

theorem «s6/comp/$/laze-split/$».nomm_eq : nommOf store table «s6/comp/$/laze-split/$».row.c = «s6/comp/$/laze-split/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-split/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-split/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-split/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-split/$».row.f) = nommG lib gul t x «s6/comp/$/laze-split/$».nomm :=
  «s6/comp/$/laze-split/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-split/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/laze-split/$ -/
noncomputable def formula35 : Noun := (C (A 8) x895)

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 103: s15/turn/$ -/
noncomputable def formula103 : Noun := Pill.turn.battery

@[link_gen] theorem bell103_formula : (bellAt store table 103).fol = formula103 := by kernel_rfl

/-- the formula of row 104: s15/zing/$ -/
noncomputable def formula104 : Noun := Pill.zing.battery

@[link_gen] theorem bell104_formula : (bellAt store table 104).fol = formula104 := by kernel_rfl

/-- the formula of row 105: s15/turn/$ -/
noncomputable def formula105 : Noun := Pill.turn.battery

@[link_gen] theorem bell105_formula : (bellAt store table 105).fol = formula105 := by kernel_rfl

/-- the formula of row 106: s15/turn/$ -/
noncomputable def formula106 : Noun := Pill.turn.battery

@[link_gen] theorem bell106_formula : (bellAt store table 106).fol = formula106 := by kernel_rfl

/-- The row of `s6/comp/$/ent-ne/$`. -/
noncomputable abbrev «s6/comp/$/ent-ne/$».row : Row := row36

theorem «s6/comp/$/ent-ne/$».row_at : table.get 36 = some «s6/comp/$/ent-ne/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/ent-ne/$`, as the dump has it. -/
noncomputable def «s6/comp/$/ent-ne/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x884)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n11d 1851876717 (Nomm.n1 (A 28550114152901734)) (Nomm.n0 0) (store.env 3)) (Nomm.n0 6))

theorem «s6/comp/$/ent-ne/$».nomm_eq : nommOf store table «s6/comp/$/ent-ne/$».row.c = «s6/comp/$/ent-ne/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/ent-ne/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/ent-ne/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/ent-ne/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/ent-ne/$».row.f) = nommG lib gul t x «s6/comp/$/ent-ne/$».nomm :=
  «s6/comp/$/ent-ne/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/ent-ne/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/ent-ne/$ -/
noncomputable def formula36 : Noun := (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6)))))

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s6/comp/$/laze-copy/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/laze-copy/$/^1/$».row : Row := row37

theorem «s6/comp/$/laze-copy/$/^1/$».row_at : table.get 37 = some «s6/comp/$/laze-copy/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-copy/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-copy/$/^1/$».nomm : Nomm := (Nomm.n6 n170 (Nomm.n0 6) n176)

theorem «s6/comp/$/laze-copy/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/laze-copy/$/^1/$».row.c = «s6/comp/$/laze-copy/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-copy/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-copy/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-copy/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-copy/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/laze-copy/$/^1/$».nomm :=
  «s6/comp/$/laze-copy/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-copy/$/^1/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/comp/$/laze-copy/$/^1/$ -/
noncomputable def formula37 : Noun := (C (A 6) x898)

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- the formula of row 90: None -/
noncomputable def formula90 : Noun := Pill.by.get.battery

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- the formula of row 107: None -/
noncomputable def formula107 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell107_formula : (bellAt store table 107).fol = formula107 := by kernel_rfl

/-- The row of `s6/comp/$/laze-copy/$/^3/$`. -/
noncomputable abbrev «s6/comp/$/laze-copy/$/^3/$».row : Row := row38

theorem «s6/comp/$/laze-copy/$/^3/$».row_at : table.get 38 = some «s6/comp/$/laze-copy/$/^3/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-copy/$/^3/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-copy/$/^3/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 98).fol) (some (Prod.mk (bellAt store table 98) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4192254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 98).fol) (some (Prod.mk (bellAt store table 98) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s6/comp/$/laze-copy/$/^3/$».nomm_eq : nommOf store table «s6/comp/$/laze-copy/$/^3/$».row.c = «s6/comp/$/laze-copy/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-copy/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-copy/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-copy/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-copy/$/^3/$».row.f) = nommG lib gul t x «s6/comp/$/laze-copy/$/^3/$».nomm :=
  «s6/comp/$/laze-copy/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-copy/$/^3/$».row_at row38_checked gul t hx

/-- the formula of row 38: s6/comp/$/laze-copy/$/^3/$ -/
noncomputable def formula38 : Noun := (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) x899))

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- The row of `s6/comp/$/laze-copy/$`. -/
noncomputable abbrev «s6/comp/$/laze-copy/$».row : Row := row39

theorem «s6/comp/$/laze-copy/$».row_at : table.get 39 = some «s6/comp/$/laze-copy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-copy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-copy/$».nomm : Nomm := (Nomm.cons n181 n190)

theorem «s6/comp/$/laze-copy/$».nomm_eq : nommOf store table «s6/comp/$/laze-copy/$».row.c = «s6/comp/$/laze-copy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-copy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-copy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-copy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-copy/$».row.f) = nommG lib gul t x «s6/comp/$/laze-copy/$».nomm :=
  «s6/comp/$/laze-copy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-copy/$».row_at row39_checked gul t hx

/-- the formula of row 39: s6/comp/$/laze-copy/$ -/
noncomputable def formula39 : Noun := Pill.comp.h9ab32923b670

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- the formula of row 108: s15/silt/$ -/
noncomputable def formula108 : Noun := Pill.silt.battery

@[link_gen] theorem bell108_formula : (bellAt store table 108).fol = formula108 := by kernel_rfl

/-- the formula of row 109: s15/malt/$ -/
noncomputable def formula109 : Noun := Pill.malt.battery

@[link_gen] theorem bell109_formula : (bellAt store table 109).fol = formula109 := by kernel_rfl

/-- the formula of row 110: s15/skip/$ -/
noncomputable def formula110 : Noun := Pill.skip.battery

@[link_gen] theorem bell110_formula : (bellAt store table 110).fol = formula110 := by kernel_rfl

/-- the formula of row 111: s15/turn/$ -/
noncomputable def formula111 : Noun := Pill.turn.battery

@[link_gen] theorem bell111_formula : (bellAt store table 111).fol = formula111 := by kernel_rfl

/-- the formula of row 112: s15/weld/$ -/
noncomputable def formula112 : Noun := Pill.weld.battery

@[link_gen] theorem bell112_formula : (bellAt store table 112).fol = formula112 := by kernel_rfl

/-- the formula of row 113: s15/turn/$ -/
noncomputable def formula113 : Noun := Pill.turn.battery

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
