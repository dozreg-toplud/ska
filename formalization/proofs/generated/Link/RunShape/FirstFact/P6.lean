import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `s6/comp/$/laze-into/$`. -/
noncomputable abbrev «s6/comp/$/laze-into/$».row : Row := row48

theorem «s6/comp/$/laze-into/$».row_at : table.get 48 = some «s6/comp/$/laze-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x760) (C (A 8) (C x761 Pill.comp.h7fe5d2252a44)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n250)

theorem «s6/comp/$/laze-into/$».nomm_eq : nommOf store table «s6/comp/$/laze-into/$».row.c = «s6/comp/$/laze-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into/$».nomm :=
  «s6/comp/$/laze-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into/$».row_at row48_checked gul t hx

/-- the formula of row 48: s6/comp/$/laze-into/$ -/
noncomputable def formula48 : Noun := (C (A 8) x763)

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- the formula of row 121: s15/turn/$ -/
noncomputable def formula121 : Noun := Pill.turn.battery

@[link_gen] theorem bell121_formula : (bellAt store table 121).fol = formula121 := by kernel_rfl

/-- The row of `s6/hinted/$`. -/
noncomputable abbrev «s6/hinted/$».row : Row := row49

theorem «s6/hinted/$».row_at : table.get 49 = some «s6/hinted/$».row := by kernel_rfl

/-- The nomm of `s6/hinted/$`, as the dump has it. -/
noncomputable def «s6/hinted/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)) n263)

theorem «s6/hinted/$».nomm_eq : nommOf store table «s6/hinted/$».row.c = «s6/hinted/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hinted/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hinted/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hinted/$».row.k x) :
    minkR lib gul t x (store.env «s6/hinted/$».row.f) = nommG lib gul t x «s6/hinted/$».nomm :=
  «s6/hinted/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hinted/$».row_at row49_checked gul t hx

/-- the formula of row 49: s6/hinted/$ -/
noncomputable def formula49 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x773))

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- the formula of row 71: None -/
noncomputable def formula71 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 6) (C Pill.nh2473897a4bd6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhed2e9afe1c92 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 6) (C Pill.nh4abc54f21736 (C Pill.nh9a0c20dc8bb5 (C (A 6) x770)))))))

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- The row of `s6/comp/$/laze-past/$`. -/
noncomputable abbrev «s6/comp/$/laze-past/$».row : Row := row50

theorem «s6/comp/$/laze-past/$».row_at : table.get 50 = some «s6/comp/$/laze-past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past/$».nomm : Nomm := (Nomm.n6 n267 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n268)

theorem «s6/comp/$/laze-past/$».nomm_eq : nommOf store table «s6/comp/$/laze-past/$».row.c = «s6/comp/$/laze-past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past/$».nomm :=
  «s6/comp/$/laze-past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past/$».row_at row50_checked gul t hx

/-- the formula of row 50: s6/comp/$/laze-past/$ -/
noncomputable def formula50 : Noun := (C (A 6) x775)

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row51

theorem «s6/sure-at/$».row_at : table.get 51 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n272 n292)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row51_checked gul t hx

/-- the formula of row 51: s6/sure-at/$ -/
noncomputable def formula51 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C Pill.nhd37299fa5a7d (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x237))))))

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s6/need-soft/$`. -/
noncomputable abbrev «s6/need-soft/$».row : Row := row52

theorem «s6/need-soft/$».row_at : table.get 52 = some «s6/need-soft/$».row := by kernel_rfl

/-- The nomm of `s6/need-soft/$`, as the dump has it. -/
noncomputable def «s6/need-soft/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)))) (Nomm.n1 (A 1)) n309)

theorem «s6/need-soft/$».nomm_eq : nommOf store table «s6/need-soft/$».row.c = «s6/need-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-soft/$».row.f) = nommG lib gul t x «s6/need-soft/$».nomm :=
  «s6/need-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-soft/$».row_at row52_checked gul t hx

/-- the formula of row 52: s6/need-soft/$ -/
noncomputable def formula52 : Noun := (C (A 6) x779)

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s6/need-ord-edit/$`. -/
noncomputable abbrev «s6/need-ord-edit/$».row : Row := row53

theorem «s6/need-ord-edit/$».row_at : table.get 53 = some «s6/need-ord-edit/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-edit/$`, as the dump has it. -/
noncomputable def «s6/need-ord-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 13) (Nomm.n1 (C (A 1701736302) (A 0)))) n319)

theorem «s6/need-ord-edit/$».nomm_eq : nommOf store table «s6/need-ord-edit/$».row.c = «s6/need-ord-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-edit/$».row.f) = nommG lib gul t x «s6/need-ord-edit/$».nomm :=
  «s6/need-ord-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-edit/$».row_at row53_checked gul t hx

/-- the formula of row 53: s6/need-ord-edit/$ -/
noncomputable def formula53 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x783))

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- The row of `s6/sound-far/$`. -/
noncomputable abbrev «s6/sound-far/$».row : Row := row54

theorem «s6/sound-far/$».row_at : table.get 54 = some «s6/sound-far/$».row := by kernel_rfl

/-- The nomm of `s6/sound-far/$`, as the dump has it. -/
noncomputable def «s6/sound-far/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)))) (Nomm.n1 (A 0)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x791))))) (some (Prod.mk (bellAt store table 69) (Prod.mk (some (A 0)) Sock.dunno)))))

theorem «s6/sound-far/$».nomm_eq : nommOf store table «s6/sound-far/$».row.c = «s6/sound-far/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sound-far/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sound-far/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sound-far/$».row.k x) :
    minkR lib gul t x (store.env «s6/sound-far/$».row.f) = nommG lib gul t x «s6/sound-far/$».nomm :=
  «s6/sound-far/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sound-far/$».row_at row54_checked gul t hx

/-- the formula of row 54: s6/sound-far/$ -/
noncomputable def formula54 : Noun := (C (A 6) x792)

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- the formula of row 69: None -/
noncomputable def formula69 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x791))))

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `s6/comp/$/sound/$`. -/
noncomputable abbrev «s6/comp/$/sound/$».row : Row := row55

theorem «s6/comp/$/sound/$».row_at : table.get 55 = some «s6/comp/$/sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sound/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x792)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2109947171381565550451) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 29) (Nomm.cons (Nomm.n0 1016) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sound/$».nomm_eq : nommOf store table «s6/comp/$/sound/$».row.c = «s6/comp/$/sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sound/$».row.f) = nommG lib gul t x «s6/comp/$/sound/$».nomm :=
  «s6/comp/$/sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sound/$».row_at row55_checked gul t hx

/-- the formula of row 55: s6/comp/$/sound/$ -/
noncomputable def formula55 : Noun := (C (A 8) (C (C (A 9) (C (A 5460) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 1016)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
