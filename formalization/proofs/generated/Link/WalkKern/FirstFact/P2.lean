import proofs.generated.Link.WalkKern.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$+ s7/need-lazy/$+ s6/comp/$/add-ops/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.WalkKern

open Nock

open SkaModel

/-- The row of `s6/comp/$/must/$`. -/
noncomputable abbrev «s6/comp/$/must/$».row : Row := row16

theorem «s6/comp/$/must/$».row_at : table.get 16 = some «s6/comp/$/must/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/must/$`, as the dump has it. -/
noncomputable def «s6/comp/$/must/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n0 6)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.n0 6)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 14)))) (Nomm.n0 62)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n1 (A 1936287860)) (Nomm.n0 2))) (Nomm.n0 62)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n11d 1851876717 (Nomm.n1 (A 8674333299775337837)) (Nomm.n0 0) (store.env 1)) (store.env 1333))))))

theorem «s6/comp/$/must/$».nomm_eq : nommOf store table «s6/comp/$/must/$».row.c = «s6/comp/$/must/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/must/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/must/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/must/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/must/$».row.f) = nommG lib gul t x «s6/comp/$/must/$».nomm :=
  «s6/comp/$/must/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/must/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/comp/$/must/$ -/
noncomputable def formula16 : Noun := Pill.comp.must.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/comp/$/flatten-need/$`. -/
noncomputable abbrev «s6/comp/$/flatten-need/$».row : Row := row17

theorem «s6/comp/$/flatten-need/$».row_at : table.get 17 = some «s6/comp/$/flatten-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/flatten-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/flatten-need/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n41)

theorem «s6/comp/$/flatten-need/$».nomm_eq : nommOf store table «s6/comp/$/flatten-need/$».row.c = «s6/comp/$/flatten-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/flatten-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/flatten-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/flatten-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/flatten-need/$».row.f) = nommG lib gul t x «s6/comp/$/flatten-need/$».nomm :=
  «s6/comp/$/flatten-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/flatten-need/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/comp/$/flatten-need/$ -/
noncomputable def formula17 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x632))))))))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s6/comp/$/lax-whole/$`. -/
noncomputable abbrev «s6/comp/$/lax-whole/$».row : Row := row18

theorem «s6/comp/$/lax-whole/$».row_at : table.get 18 = some «s6/comp/$/lax-whole/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-whole/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-whole/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n49 (Nomm.n0 0))

theorem «s6/comp/$/lax-whole/$».nomm_eq : nommOf store table «s6/comp/$/lax-whole/$».row.c = «s6/comp/$/lax-whole/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-whole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-whole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-whole/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-whole/$».row.f) = nommG lib gul t x «s6/comp/$/lax-whole/$».nomm :=
  «s6/comp/$/lax-whole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-whole/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/comp/$/lax-whole/$ -/
noncomputable def formula18 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x634))) (C (A 0) (A 0)))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 83: s15/turn/$ -/
noncomputable def formula83 : Noun := Pill.turn.battery

@[link_gen] theorem bell83_formula : (bellAt store table 83).fol = formula83 := by kernel_rfl

/-- The row of `s6/comp/$/must-at/$`. -/
noncomputable abbrev «s6/comp/$/must-at/$».row : Row := row19

theorem «s6/comp/$/must-at/$».row_at : table.get 19 = some «s6/comp/$/must-at/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/must-at/$`, as the dump has it. -/
noncomputable def «s6/comp/$/must-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n52 n53)

theorem «s6/comp/$/must-at/$».nomm_eq : nommOf store table «s6/comp/$/must-at/$».row.c = «s6/comp/$/must-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/must-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/must-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/must-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/must-at/$».row.f) = nommG lib gul t x «s6/comp/$/must-at/$».nomm :=
  «s6/comp/$/must-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/must-at/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/comp/$/must-at/$ -/
noncomputable def formula19 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x636))

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/comp/$/split-need/$`. -/
noncomputable abbrev «s6/comp/$/split-need/$».row : Row := row20

theorem «s6/comp/$/split-need/$».row_at : table.get 20 = some «s6/comp/$/split-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.cons (Nomm.cons (Nomm.n0 24) (Nomm.n0 25)) (Nomm.n0 30)) n64)

theorem «s6/comp/$/split-need/$».nomm_eq : nommOf store table «s6/comp/$/split-need/$».row.c = «s6/comp/$/split-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-need/$».row.f) = nommG lib gul t x «s6/comp/$/split-need/$».nomm :=
  «s6/comp/$/split-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-need/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/split-need/$ -/
noncomputable def formula20 : Noun := Pill.comp.split_need.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$/^0/$».row : Row := row21

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at : table.get 21 = some «s6/comp/$/sure-require-look/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) n65 n82)

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/comp/$/sure-require-look/$/^0/$/^0/$ -/
noncomputable def formula21 : Noun := (C (A 6) x646)

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 84: s16/mas/$ -/
noncomputable def formula84 : Noun := Pill.mas.battery

@[link_gen] theorem bell84_formula : (bellAt store table 84).fol = formula84 := by kernel_rfl

/-- the formula of row 85: s16/cap/$ -/
noncomputable def formula85 : Noun := Pill.cap.battery

@[link_gen] theorem bell85_formula : (bellAt store table 85).fol = formula85 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$».row : Row := row22

theorem «s6/comp/$/sure-require-look/$/^0/$».row_at : table.get 22 = some «s6/comp/$/sure-require-look/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 52) (Nomm.n0 53)) (Nomm.n0 126)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x646)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/sure-require-look/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/sure-require-look/$/^0/$ -/
noncomputable def formula22 : Noun := (C (A 7) x647)

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s6/looks/$`. -/
noncomputable abbrev «s6/looks/$».row : Row := row23

theorem «s6/looks/$».row_at : table.get 23 = some «s6/looks/$».row := by kernel_rfl

/-- The nomm of `s6/looks/$`, as the dump has it. -/
noncomputable def «s6/looks/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sort.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953656691) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 87).fol) (some (Prod.mk (bellAt store table 87) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 86).fol) (some (Prod.mk (bellAt store table 86) (Prod.mk none Sock.dunno))))))

theorem «s6/looks/$».nomm_eq : nommOf store table «s6/looks/$».row.c = «s6/looks/$».nomm := by kernel_rfl

/-- **The first fact of `s6/looks/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/looks/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/looks/$».row.k x) :
    minkR lib gul t x (store.env «s6/looks/$».row.f) = nommG lib gul t x «s6/looks/$».nomm :=
  «s6/looks/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/looks/$».row_at row23_checked gul t hx

/-- the formula of row 23: s6/looks/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x648))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 86: s15/sort/$ -/
noncomputable def formula86 : Noun := Pill.sort.battery

@[link_gen] theorem bell86_formula : (bellAt store table 86).fol = formula86 := by kernel_rfl

/-- the formula of row 87: s15/by/tap -/
noncomputable def formula87 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

end Gen.WalkKern
end Link
end Formalization
