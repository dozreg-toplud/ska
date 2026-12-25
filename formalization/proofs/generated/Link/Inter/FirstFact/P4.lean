import proofs.generated.Link.Inter.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/movable/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/lax-out/$ s6/inter1-to-inter2/$ s6/sure-of/$ s6/need-to-ordered/$+ s6/uni-need-ord/$+ s6/ways-to-inter1/$+ s6/lazy-to-inter1/$ s6/laze-to-inter1/$ s6/need-ord-regs/$/^0/$ s6/need-ord-regs/$ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s7/need-ordered/$ s6/need-inter2/$+ s6/inter2-fix-round/$/^0/$/^0/$ s6/inter2-fix-round/$/^0/$/^1/$ s6/inter2-fix-round/$/^0/$ s6/inter2-fix-round/$ s6/inter2-orig/$/^0/$+ s6/inter2-orig/$+ s6/inter2-collapse/$/^0/$ s6/inter2-collapse/$ s6/shape-collapse/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/collapse-shape/$+ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/laze-collapse/$ s6/laze-may/$/^0/$/^0/$ s6/laze-may/$/^0/$ s6/laze-may/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Inter

open Nock

open SkaModel

/-- The row of `s6/comp/$/laze-soft-ok/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-soft-ok/$/^0/$».row : Row := row32

theorem «s6/comp/$/laze-soft-ok/$/^0/$».row_at : table.get 32 = some «s6/comp/$/laze-soft-ok/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-soft-ok/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-soft-ok/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 261119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 61).fol) (some (Prod.mk (bellAt store table 61) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x478)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 125) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x484)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))

theorem «s6/comp/$/laze-soft-ok/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-soft-ok/$/^0/$».row.c = «s6/comp/$/laze-soft-ok/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-soft-ok/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-soft-ok/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-soft-ok/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-soft-ok/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-soft-ok/$/^0/$».nomm :=
  «s6/comp/$/laze-soft-ok/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-soft-ok/$/^0/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/laze-soft-ok/$/^0/$ -/
noncomputable def formula32 : Noun := (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 261119))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x538))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- the formula of row 61: None -/
noncomputable def formula61 : Noun := Pill.in.has.battery

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- The row of `s6/comp/$/laze-soft-ok/$`. -/
noncomputable abbrev «s6/comp/$/laze-soft-ok/$».row : Row := row33

theorem «s6/comp/$/laze-soft-ok/$».row_at : table.get 33 = some «s6/comp/$/laze-soft-ok/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-soft-ok/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-soft-ok/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 261119))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x538))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 62).fol) (some (Prod.mk (bellAt store table 62) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-soft-ok/$».nomm_eq : nommOf store table «s6/comp/$/laze-soft-ok/$».row.c = «s6/comp/$/laze-soft-ok/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-soft-ok/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-soft-ok/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-soft-ok/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-soft-ok/$».row.f) = nommG lib gul t x «s6/comp/$/laze-soft-ok/$».nomm :=
  «s6/comp/$/laze-soft-ok/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-soft-ok/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/laze-soft-ok/$ -/
noncomputable def formula33 : Noun := (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x539))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 62: s15/levy/$ -/
noncomputable def formula62 : Noun := Pill.levy.battery

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- The row of `s6/laze-collapse/$`. -/
noncomputable abbrev «s6/laze-collapse/$».row : Row := row34

theorem «s6/laze-collapse/$».row_at : table.get 34 = some «s6/laze-collapse/$».row := by kernel_rfl

/-- The nomm of `s6/laze-collapse/$`, as the dump has it. -/
noncomputable def «s6/laze-collapse/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) x486))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n126)

theorem «s6/laze-collapse/$».nomm_eq : nommOf store table «s6/laze-collapse/$».row.c = «s6/laze-collapse/$».nomm := by kernel_rfl

/-- **The first fact of `s6/laze-collapse/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/laze-collapse/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-collapse/$».row.k x) :
    minkR lib gul t x (store.env «s6/laze-collapse/$».row.f) = nommG lib gul t x «s6/laze-collapse/$».nomm :=
  «s6/laze-collapse/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/laze-collapse/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/laze-collapse/$ -/
noncomputable def formula34 : Noun := (C (A 8) (C (C (A 9) (C (A 22398) (C (A 0) (A 7)))) (C (A 9) (C (A 2) x57))))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- The row of `s6/laze-may/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/laze-may/$/^0/$/^0/$».row : Row := row35

theorem «s6/laze-may/$/^0/$/^0/$».row_at : table.get 35 = some «s6/laze-may/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/laze-may/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/laze-may/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x500)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x500)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 24) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 25) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))

theorem «s6/laze-may/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/laze-may/$/^0/$/^0/$».row.c = «s6/laze-may/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/laze-may/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/laze-may/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-may/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/laze-may/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/laze-may/$/^0/$/^0/$».nomm :=
  «s6/laze-may/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/laze-may/$/^0/$/^0/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/laze-may/$/^0/$/^0/$ -/
noncomputable def formula35 : Noun := (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x121) (C (A 0) (A 2))))))))

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 36: s6/laze-may/$/^0/$ -/
noncomputable def formula36 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 1048575)))) (C (A 9) x122)))

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s6/laze-may/$/^0/$`. -/
noncomputable abbrev «s6/laze-may/$/^0/$».row : Row := row36

theorem «s6/laze-may/$/^0/$».row_at : table.get 36 = some «s6/laze-may/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/laze-may/$/^0/$`, as the dump has it. -/
noncomputable def «s6/laze-may/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x516)) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x516)) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno))))))) (Nomm.n0 12)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x121) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno))))))

theorem «s6/laze-may/$/^0/$».nomm_eq : nommOf store table «s6/laze-may/$/^0/$».row.c = «s6/laze-may/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/laze-may/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/laze-may/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-may/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/laze-may/$/^0/$».row.f) = nommG lib gul t x «s6/laze-may/$/^0/$».nomm :=
  «s6/laze-may/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/laze-may/$/^0/$».row_at row36_checked gul t hx

/-- the formula of row 63: s15/roll/$ -/
noncomputable def formula63 : Noun := Pill.roll.battery

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- The row of `s6/laze-may/$`. -/
noncomputable abbrev «s6/laze-may/$».row : Row := row37

theorem «s6/laze-may/$».row_at : table.get 37 = some «s6/laze-may/$».row := by kernel_rfl

/-- The nomm of `s6/laze-may/$`, as the dump has it. -/
noncomputable def «s6/laze-may/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (C (A 8) (C (C (A 9) (C (A 89562) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) x488)) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x489))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 67055379379126087322078025707641138793) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 48830) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x503))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1002901479848345511614597715091820) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) x486))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 1048575)))) (C (A 9) x122)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))

theorem «s6/laze-may/$».nomm_eq : nommOf store table «s6/laze-may/$».row.c = «s6/laze-may/$».nomm := by kernel_rfl

/-- **The first fact of `s6/laze-may/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/laze-may/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/laze-may/$».row.k x) :
    minkR lib gul t x (store.env «s6/laze-may/$».row.f) = nommG lib gul t x «s6/laze-may/$».nomm :=
  «s6/laze-may/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/laze-may/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/laze-may/$ -/
noncomputable def formula37 : Noun := (C (A 8) (C Pill.nha19ba92bbab7 (C (A 8) x123)))

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `row38/`. -/
noncomputable abbrev «row38/».row : Row := row38

theorem «row38/».row_at : table.get 38 = some «row38/».row := by kernel_rfl

/-- The nomm of `row38/`, as the dump has it. -/
noncomputable def «row38/».nomm : Nomm := (Nomm.n7 n127 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row38/».nomm_eq : nommOf store table «row38/».row.c = «row38/».nomm := by kernel_rfl

/-- **The first fact of `row38/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row38/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row38/».row.k x) :
    minkR lib gul t x (store.env «row38/».row.f) = nommG lib gul t x «row38/».nomm :=
  «row38/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row38/».row_at row38_checked gul t hx

/-- the formula of row 39: None -/
noncomputable def formula39 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- The row of `row39/`. -/
noncomputable abbrev «row39/».row : Row := row39

theorem «row39/».row_at : table.get 39 = some «row39/».row := by kernel_rfl

/-- The nomm of `row39/`, as the dump has it. -/
noncomputable def «row39/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row39/».nomm_eq : nommOf store table «row39/».row.c = «row39/».nomm := by kernel_rfl

/-- **The first fact of `row39/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row39/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row39/».row.k x) :
    minkR lib gul t x (store.env «row39/».row.f) = nommG lib gul t x «row39/».nomm :=
  «row39/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row39/».row_at row39_checked gul t hx

end Gen.Inter
end Link
end Formalization
