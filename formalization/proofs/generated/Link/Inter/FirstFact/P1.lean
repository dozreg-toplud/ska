import proofs.generated.Link.Inter.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/movable/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/lax-out/$ s6/inter1-to-inter2/$ s6/sure-of/$ s6/need-to-ordered/$+ s6/uni-need-ord/$+ s6/ways-to-inter1/$+ s6/lazy-to-inter1/$ s6/laze-to-inter1/$ s6/hed-lore/$ s6/tel-lore/$ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s7/need-ordered/$ s6/need-inter2/$+ s6/inter2-fix-round/$/^0/$/^0/$ s6/inter2-fix-round/$/^0/$/^1/$ s6/inter2-fix-round/$/^0/$ s6/inter2-fix-round/$ s6/inter2-orig/$/^0/$+ s6/inter2-orig/$+ s6/inter2-collapse/$/^0/$ s6/inter2-collapse/$ s6/full-ord/$ s6/held-out/$ s6/shape-collapse/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/collapse-shape/$+ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/laze-collapse/$ s6/laze-may/$/^0/$/^0/$ s6/laze-may/$/^0/$ s6/laze-may/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Inter

open Nock

open SkaModel

/-- The row of `s6/inter1-to-inter2/$`. -/
noncomputable abbrev «s6/inter1-to-inter2/$».row : Row := row8

theorem «s6/inter1-to-inter2/$».row_at : table.get 8 = some «s6/inter1-to-inter2/$».row := by kernel_rfl

/-- The nomm of `s6/inter1-to-inter2/$`, as the dump has it. -/
noncomputable def «s6/inter1-to-inter2/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n36)

theorem «s6/inter1-to-inter2/$».nomm_eq : nommOf store table «s6/inter1-to-inter2/$».row.c = «s6/inter1-to-inter2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter1-to-inter2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter1-to-inter2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter1-to-inter2/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter1-to-inter2/$».row.f) = nommG lib gul t x «s6/inter1-to-inter2/$».nomm :=
  «s6/inter1-to-inter2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter1-to-inter2/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/inter1-to-inter2/$ -/
noncomputable def formula8 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (C (A 8) (C (C (A 9) (C (A 179883) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) x558)) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x559))))))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 54: s15/skip/$ -/
noncomputable def formula54 : Noun := Pill.skip.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- the formula of row 55: s15/silt/$ -/
noncomputable def formula55 : Noun := Pill.silt.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- the formula of row 56: s15/turn/$ -/
noncomputable def formula56 : Noun := Pill.turn.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s6/sure-of/$`. -/
noncomputable abbrev «s6/sure-of/$».row : Row := row9

theorem «s6/sure-of/$».row_at : table.get 9 = some «s6/sure-of/$».row := by kernel_rfl

/-- The nomm of `s6/sure-of/$`, as the dump has it. -/
noncomputable def «s6/sure-of/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) x556))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (C (A 8) (C (C (A 9) (C (A 179883) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) x558)) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x559))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 67055379379126087322078025707641138793) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 12) (Nomm.n1 (A 0)))) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))

theorem «s6/sure-of/$».nomm_eq : nommOf store table «s6/sure-of/$».row.c = «s6/sure-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-of/$».row.f) = nommG lib gul t x «s6/sure-of/$».nomm :=
  «s6/sure-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-of/$».row_at row9_checked gul t hx

/-- the formula of row 9: s6/sure-of/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 9) (C (A 22518) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x119) (C (A 0) (A 2))))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row10

theorem «s6/need-to-ordered/$».row_at : table.get 10 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x561)))) (some (Prod.mk (bellAt store table 48) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/need-to-ordered/$ -/
noncomputable def formula10 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x561)))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 48: None -/
noncomputable def formula48 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x561)))

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- The row of `s6/uni-need-ord/$`. -/
noncomputable abbrev «s6/uni-need-ord/$».row : Row := row11

theorem «s6/uni-need-ord/$».row_at : table.get 11 = some «s6/uni-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/uni-need-ord/$`, as the dump has it. -/
noncomputable def «s6/uni-need-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 12) n49)

theorem «s6/uni-need-ord/$».nomm_eq : nommOf store table «s6/uni-need-ord/$».row.c = «s6/uni-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/uni-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/uni-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/uni-need-ord/$».row.f) = nommG lib gul t x «s6/uni-need-ord/$».nomm :=
  «s6/uni-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/uni-need-ord/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/uni-need-ord/$ -/
noncomputable def formula11 : Noun := (C (A 6) x570)

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- the formula of row 45: None -/
noncomputable def formula45 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 46: None -/
noncomputable def formula46 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- the formula of row 47: None -/
noncomputable def formula47 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x562)))

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- The row of `s6/ways-to-inter1/$`. -/
noncomputable abbrev «s6/ways-to-inter1/$».row : Row := row12

theorem «s6/ways-to-inter1/$».row_at : table.get 12 = some «s6/ways-to-inter1/$».row := by kernel_rfl

/-- The nomm of `s6/ways-to-inter1/$`, as the dump has it. -/
noncomputable def «s6/ways-to-inter1/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x172))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno))))))))))

theorem «s6/ways-to-inter1/$».nomm_eq : nommOf store table «s6/ways-to-inter1/$».row.c = «s6/ways-to-inter1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/ways-to-inter1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/ways-to-inter1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/ways-to-inter1/$».row.k x) :
    minkR lib gul t x (store.env «s6/ways-to-inter1/$».row.f) = nommG lib gul t x «s6/ways-to-inter1/$».nomm :=
  «s6/ways-to-inter1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/ways-to-inter1/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/ways-to-inter1/$ -/
noncomputable def formula12 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x172))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 57: s6/ways-to-inter1/$/^0/$ -/
noncomputable def formula57 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x172))

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- The row of `s6/lazy-to-inter1/$`. -/
noncomputable abbrev «s6/lazy-to-inter1/$».row : Row := row13

theorem «s6/lazy-to-inter1/$».row_at : table.get 13 = some «s6/lazy-to-inter1/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-to-inter1/$`, as the dump has it. -/
noncomputable def «s6/lazy-to-inter1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x172))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x561)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 521287272613397182259271341728687470) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 25))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 0) (A 26)) (C (C (A 8) (C (C (A 9) (C (A 22484) (C (A 0) (A 31)))) Pill.comp.h53eaa946f1e6)) (C (A 0) (A 55))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))

theorem «s6/lazy-to-inter1/$».nomm_eq : nommOf store table «s6/lazy-to-inter1/$».row.c = «s6/lazy-to-inter1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-to-inter1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-to-inter1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-to-inter1/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-to-inter1/$».row.f) = nommG lib gul t x «s6/lazy-to-inter1/$».nomm :=
  «s6/lazy-to-inter1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-to-inter1/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/lazy-to-inter1/$ -/
noncomputable def formula13 : Noun := (C (A 8) x572)

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 58: s15/turn/$ -/
noncomputable def formula58 : Noun := Pill.turn.battery

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- The row of `s6/laze-to-inter1/$`. -/
noncomputable abbrev «s6/laze-to-inter1/$».row : Row := row14

theorem «s6/laze-to-inter1/$».row_at : table.get 14 = some «s6/laze-to-inter1/$».row := by kernel_rfl

/-- The nomm of `s6/laze-to-inter1/$`, as the dump has it. -/
noncomputable def «s6/laze-to-inter1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) x172))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 59).fol) (some (Prod.mk (bellAt store table 59) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))

theorem «s6/laze-to-inter1/$».nomm_eq : nommOf store table «s6/laze-to-inter1/$».row.c = «s6/laze-to-inter1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/laze-to-inter1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/laze-to-inter1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-to-inter1/$».row.k x) :
    minkR lib gul t x (store.env «s6/laze-to-inter1/$».row.f) = nommG lib gul t x «s6/laze-to-inter1/$».nomm :=
  «s6/laze-to-inter1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/laze-to-inter1/$».row_at row14_checked gul t hx

/-- the formula of row 14: s6/laze-to-inter1/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 9) (C (A 195326) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x573))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 59: s15/turn/$ -/
noncomputable def formula59 : Noun := Pill.turn.battery

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s6/hed-lore/$`. -/
noncomputable abbrev «s6/hed-lore/$».row : Row := row15

theorem «s6/hed-lore/$».row_at : table.get 15 = some «s6/hed-lore/$».row := by kernel_rfl

/-- The nomm of `s6/hed-lore/$`, as the dump has it. -/
noncomputable def «s6/hed-lore/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12))))))

theorem «s6/hed-lore/$».nomm_eq : nommOf store table «s6/hed-lore/$».row.c = «s6/hed-lore/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hed-lore/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hed-lore/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hed-lore/$».row.k x) :
    minkR lib gul t x (store.env «s6/hed-lore/$».row.f) = nommG lib gul t x «s6/hed-lore/$».nomm :=
  «s6/hed-lore/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hed-lore/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/hed-lore/$ -/
noncomputable def formula15 : Noun := (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

end Gen.Inter
end Link
end Formalization
