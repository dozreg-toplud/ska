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

/-- The row of `s6/comp/$/laze-into-sure/$`. -/
noncomputable abbrev «s6/comp/$/laze-into-sure/$».row : Row := row48

theorem «s6/comp/$/laze-into-sure/$».row_at : table.get 48 = some «s6/comp/$/laze-into-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into-sure/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n243)

theorem «s6/comp/$/laze-into-sure/$».nomm_eq : nommOf store table «s6/comp/$/laze-into-sure/$».row.c = «s6/comp/$/laze-into-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into-sure/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into-sure/$».nomm :=
  «s6/comp/$/laze-into-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into-sure/$».row_at row48_checked gul t hx

/-- the formula of row 48: s6/comp/$/laze-into-sure/$ -/
noncomputable def formula48 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x915) (C (A 8) (C x916 Pill.comp.h7fe5d2252a44)))))))

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- the formula of row 124: s15/roll/$ -/
noncomputable def formula124 : Noun := Pill.roll.battery

@[link_gen] theorem bell124_formula : (bellAt store table 124).fol = formula124 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-into/$/^0/$».row : Row := row49

theorem «s6/comp/$/laze-into/$/^0/$».row_at : table.get 49 = some «s6/comp/$/laze-into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x915) (C (A 8) (C x916 Pill.comp.h7fe5d2252a44)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 122) (Nomm.n0 12))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 122) (Nomm.n0 13))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/laze-into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-into/$/^0/$».row.c = «s6/comp/$/laze-into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into/$/^0/$».nomm :=
  «s6/comp/$/laze-into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into/$/^0/$».row_at row49_checked gul t hx

/-- the formula of row 49: s6/comp/$/laze-into/$/^0/$ -/
noncomputable def formula49 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1494) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) Pill.comp.h0a0706207be3))

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into/$`. -/
noncomputable abbrev «s6/comp/$/laze-into/$».row : Row := row50

theorem «s6/comp/$/laze-into/$».row_at : table.get 50 = some «s6/comp/$/laze-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x915) (C (A 8) (C x916 Pill.comp.h7fe5d2252a44)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n251)

theorem «s6/comp/$/laze-into/$».nomm_eq : nommOf store table «s6/comp/$/laze-into/$».row.c = «s6/comp/$/laze-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into/$».nomm :=
  «s6/comp/$/laze-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into/$».row_at row50_checked gul t hx

/-- the formula of row 50: s6/comp/$/laze-into/$ -/
noncomputable def formula50 : Noun := (C (A 8) x918)

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- the formula of row 125: s15/turn/$ -/
noncomputable def formula125 : Noun := Pill.turn.battery

@[link_gen] theorem bell125_formula : (bellAt store table 125).fol = formula125 := by kernel_rfl

/-- The row of `s6/hinted/$`. -/
noncomputable abbrev «s6/hinted/$».row : Row := row51

theorem «s6/hinted/$».row_at : table.get 51 = some «s6/hinted/$».row := by kernel_rfl

/-- The nomm of `s6/hinted/$`, as the dump has it. -/
noncomputable def «s6/hinted/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)) n264)

theorem «s6/hinted/$».nomm_eq : nommOf store table «s6/hinted/$».row.c = «s6/hinted/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hinted/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hinted/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hinted/$».row.k x) :
    minkR lib gul t x (store.env «s6/hinted/$».row.f) = nommG lib gul t x «s6/hinted/$».nomm :=
  «s6/hinted/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hinted/$».row_at row51_checked gul t hx

/-- the formula of row 51: s6/hinted/$ -/
noncomputable def formula51 : Noun := (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 1) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C Pill.nhed2e9afe1c92 (C (A 6) x928))))))))))

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- the formula of row 75: None -/
noncomputable def formula75 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) x925))))

@[link_gen] theorem bell75_formula : (bellAt store table 75).fol = formula75 := by kernel_rfl

/-- The row of `s6/comp/$/laze-past/$`. -/
noncomputable abbrev «s6/comp/$/laze-past/$».row : Row := row52

theorem «s6/comp/$/laze-past/$».row_at : table.get 52 = some «s6/comp/$/laze-past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past/$».nomm : Nomm := (Nomm.n6 n268 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n269)

theorem «s6/comp/$/laze-past/$».nomm_eq : nommOf store table «s6/comp/$/laze-past/$».row.c = «s6/comp/$/laze-past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past/$».nomm :=
  «s6/comp/$/laze-past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past/$».row_at row52_checked gul t hx

/-- the formula of row 52: s6/comp/$/laze-past/$ -/
noncomputable def formula52 : Noun := (C (A 6) x930)

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row53

theorem «s6/sure-at/$».row_at : table.get 53 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n273 n293)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row53_checked gul t hx

/-- the formula of row 53: s6/sure-at/$ -/
noncomputable def formula53 : Noun := (C (A 6) x317)

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- The row of `s6/need-soft/$`. -/
noncomputable abbrev «s6/need-soft/$».row : Row := row54

theorem «s6/need-soft/$».row_at : table.get 54 = some «s6/need-soft/$».row := by kernel_rfl

/-- The nomm of `s6/need-soft/$`, as the dump has it. -/
noncomputable def «s6/need-soft/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)))) (Nomm.n1 (A 1)) n310)

theorem «s6/need-soft/$».nomm_eq : nommOf store table «s6/need-soft/$».row.c = «s6/need-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-soft/$».row.f) = nommG lib gul t x «s6/need-soft/$».nomm :=
  «s6/need-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-soft/$».row_at row54_checked gul t hx

/-- the formula of row 54: s6/need-soft/$ -/
noncomputable def formula54 : Noun := (C (A 6) x934)

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s6/need-ord-edit/$`. -/
noncomputable abbrev «s6/need-ord-edit/$».row : Row := row55

theorem «s6/need-ord-edit/$».row_at : table.get 55 = some «s6/need-ord-edit/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-edit/$`, as the dump has it. -/
noncomputable def «s6/need-ord-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 13) (Nomm.n1 (C (A 1701736302) (A 0)))) n320)

theorem «s6/need-ord-edit/$».nomm_eq : nommOf store table «s6/need-ord-edit/$».row.c = «s6/need-ord-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-edit/$».row.f) = nommG lib gul t x «s6/need-ord-edit/$».nomm :=
  «s6/need-ord-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-edit/$».row_at row55_checked gul t hx

/-- the formula of row 55: s6/need-ord-edit/$ -/
noncomputable def formula55 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x938))

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
