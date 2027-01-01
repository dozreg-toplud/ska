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

/-- The row of `s6/tel-lore/$`. -/
noncomputable abbrev «s6/tel-lore/$».row : Row := row16

theorem «s6/tel-lore/$».row_at : table.get 16 = some «s6/tel-lore/$».row := by kernel_rfl

/-- The nomm of `s6/tel-lore/$`, as the dump has it. -/
noncomputable def «s6/tel-lore/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13))))))

theorem «s6/tel-lore/$».nomm_eq : nommOf store table «s6/tel-lore/$».row.c = «s6/tel-lore/$».nomm := by kernel_rfl

/-- **The first fact of `s6/tel-lore/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/tel-lore/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/tel-lore/$».row.k x) :
    minkR lib gul t x (store.env «s6/tel-lore/$».row.f) = nommG lib gul t x «s6/tel-lore/$».nomm :=
  «s6/tel-lore/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/tel-lore/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/tel-lore/$ -/
noncomputable def formula16 : Noun := (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/msg-need-ord/$`. -/
noncomputable abbrev «s6/msg-need-ord/$».row : Row := row17

theorem «s6/msg-need-ord/$».row_at : table.get 17 = some «s6/msg-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C Pill.nh83189edbb534 (C x576 (C (A 6) (C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (A 6) (C Pill.nhf03fc1503e0a (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) x581)))))))) (some (Prod.mk (bellAt store table 43) (Prod.mk (some (A 0)) Sock.dunno))))))

theorem «s6/msg-need-ord/$».nomm_eq : nommOf store table «s6/msg-need-ord/$».row.c = «s6/msg-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord/$».row.f) = nommG lib gul t x «s6/msg-need-ord/$».nomm :=
  «s6/msg-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/msg-need-ord/$ -/
noncomputable def formula17 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) x582))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := (C (A 6) (C Pill.nh83189edbb534 (C x576 (C (A 6) (C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (A 6) (C Pill.nhf03fc1503e0a (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) x581)))))))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/msg-need-ord-fix-aware/$`. -/
noncomputable abbrev «s6/msg-need-ord-fix-aware/$».row : Row := row18

theorem «s6/msg-need-ord-fix-aware/$».row_at : table.get 18 = some «s6/msg-need-ord-fix-aware/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord-fix-aware/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord-fix-aware/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh5ecc36e1bdf7)))))))) (some (Prod.mk (bellAt store table 42) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/msg-need-ord-fix-aware/$».nomm_eq : nommOf store table «s6/msg-need-ord-fix-aware/$».row.c = «s6/msg-need-ord-fix-aware/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord-fix-aware/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord-fix-aware/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord-fix-aware/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord-fix-aware/$».row.f) = nommG lib gul t x «s6/msg-need-ord-fix-aware/$».nomm :=
  «s6/msg-need-ord-fix-aware/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord-fix-aware/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/msg-need-ord-fix-aware/$ -/
noncomputable def formula18 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh5ecc36e1bdf7)))))))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 42: None -/
noncomputable def formula42 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh5ecc36e1bdf7)))))))

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- The row of `s7/need-ordered/$`. -/
noncomputable abbrev «s7/need-ordered/$».row : Row := row19

theorem «s7/need-ordered/$».row_at : table.get 19 = some «s7/need-ordered/$».row := by kernel_rfl

/-- The nomm of `s7/need-ordered/$`, as the dump has it. -/
noncomputable def «s7/need-ordered/$».nomm : Nomm := (Nomm.n7 n76 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/need-ordered/$».nomm_eq : nommOf store table «s7/need-ordered/$».row.c = «s7/need-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s7/need-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/need-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/need-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s7/need-ordered/$».row.f) = nommG lib gul t x «s7/need-ordered/$».nomm :=
  «s7/need-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/need-ordered/$».row_at row19_checked gul t hx

/-- the formula of row 19: s7/need-ordered/$ -/
noncomputable def formula19 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh7f26add8a1c3 (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 702) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x583))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/need-inter2/$`. -/
noncomputable abbrev «s6/need-inter2/$».row : Row := row20

theorem «s6/need-inter2/$».row_at : table.get 20 = some «s6/need-inter2/$».row := by kernel_rfl

/-- The nomm of `s6/need-inter2/$`, as the dump has it. -/
noncomputable def «s6/need-inter2/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (C (A 1) (C (A 8) (C (C Pill.nh2638ddcc6d88 Pill.nh37fa8bd21338) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh2638ddcc6d88 Pill.nh37fa8bd21338) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 40).fol) (some (Prod.mk (bellAt store table 40) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s6/need-inter2/$».nomm_eq : nommOf store table «s6/need-inter2/$».row.c = «s6/need-inter2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-inter2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-inter2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-inter2/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-inter2/$».row.f) = nommG lib gul t x «s6/need-inter2/$».nomm :=
  «s6/need-inter2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-inter2/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/need-inter2/$ -/
noncomputable def formula20 : Noun := (C (A 8) x584)

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 40: None -/
noncomputable def formula40 : Noun := (C (A 8) (C (C Pill.nh2638ddcc6d88 Pill.nh37fa8bd21338) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- The row of `s6/inter2-fix-round/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/inter2-fix-round/$/^0/$/^0/$».row : Row := row21

theorem «s6/inter2-fix-round/$/^0/$/^0/$».row_at : table.get 21 = some «s6/inter2-fix-round/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-fix-round/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/inter2-fix-round/$/^0/$/^0/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n10 60 (Nomm.n0 12) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 60 (Nomm.n0 13) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))

theorem «s6/inter2-fix-round/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/inter2-fix-round/$/^0/$/^0/$».row.c = «s6/inter2-fix-round/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-fix-round/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-fix-round/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-fix-round/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/inter2-fix-round/$/^0/$/^0/$».nomm :=
  «s6/inter2-fix-round/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-fix-round/$/^0/$/^0/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/inter2-fix-round/$/^0/$/^0/$ -/
noncomputable def formula21 : Noun := (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 12))) (C (A 0) (A 7)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 13))) (C (A 0) (A 7)))))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 23: s6/inter2-fix-round/$/^0/$ -/
noncomputable def formula23 : Noun := (C (A 7) (C (C (A 0) (A 1)) x588))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s6/inter2-fix-round/$/^0/$/^1/$`. -/
noncomputable abbrev «s6/inter2-fix-round/$/^0/$/^1/$».row : Row := row22

theorem «s6/inter2-fix-round/$/^0/$/^1/$».row_at : table.get 22 = some «s6/inter2-fix-round/$/^0/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-fix-round/$/^0/$/^1/$`, as the dump has it. -/
noncomputable def «s6/inter2-fix-round/$/^0/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x570)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 1) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) x582))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266284909) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 112) (Nomm.cons (Nomm.n0 114) (Nomm.n0 1021))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))

theorem «s6/inter2-fix-round/$/^0/$/^1/$».nomm_eq : nommOf store table «s6/inter2-fix-round/$/^0/$/^1/$».row.c = «s6/inter2-fix-round/$/^0/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-fix-round/$/^0/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-fix-round/$/^0/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$/^0/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-fix-round/$/^0/$/^1/$».row.f) = nommG lib gul t x «s6/inter2-fix-round/$/^0/$/^1/$».nomm :=
  «s6/inter2-fix-round/$/^0/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-fix-round/$/^0/$/^1/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/inter2-fix-round/$/^0/$/^1/$ -/
noncomputable def formula22 : Noun := (C (A 8) x586)

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s6/inter2-fix-round/$/^0/$`. -/
noncomputable abbrev «s6/inter2-fix-round/$/^0/$».row : Row := row23

theorem «s6/inter2-fix-round/$/^0/$».row_at : table.get 23 = some «s6/inter2-fix-round/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-fix-round/$/^0/$`, as the dump has it. -/
noncomputable def «s6/inter2-fix-round/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n86)

theorem «s6/inter2-fix-round/$/^0/$».nomm_eq : nommOf store table «s6/inter2-fix-round/$/^0/$».row.c = «s6/inter2-fix-round/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-fix-round/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-fix-round/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-fix-round/$/^0/$».row.f) = nommG lib gul t x «s6/inter2-fix-round/$/^0/$».nomm :=
  «s6/inter2-fix-round/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-fix-round/$/^0/$».row_at row23_checked gul t hx

/-- the formula of row 60: s15/turn/$ -/
noncomputable def formula60 : Noun := Pill.turn.battery

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- the formula of row 61: s15/roll/$ -/
noncomputable def formula61 : Noun := Pill.roll.battery

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

end Gen.Inter
end Link
end Formalization
