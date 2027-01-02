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

/-- The row of `s6/inter2-fix-round/$`. -/
noncomputable abbrev «s6/inter2-fix-round/$».row : Row := row24

theorem «s6/inter2-fix-round/$».row_at : table.get 24 = some «s6/inter2-fix-round/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-fix-round/$`, as the dump has it. -/
noncomputable def «s6/inter2-fix-round/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) x630))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))))

theorem «s6/inter2-fix-round/$».nomm_eq : nommOf store table «s6/inter2-fix-round/$».row.c = «s6/inter2-fix-round/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-fix-round/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-fix-round/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-fix-round/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-fix-round/$».row.f) = nommG lib gul t x «s6/inter2-fix-round/$».nomm :=
  «s6/inter2-fix-round/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-fix-round/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/inter2-fix-round/$ -/
noncomputable def formula24 : Noun := (C (A 8) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) x630))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/inter2-orig/$/^0/$`. -/
noncomputable abbrev «s6/inter2-orig/$/^0/$».row : Row := row25

theorem «s6/inter2-orig/$/^0/$».row_at : table.get 25 = some «s6/inter2-orig/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-orig/$/^0/$`, as the dump has it. -/
noncomputable def «s6/inter2-orig/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 30) n89)

theorem «s6/inter2-orig/$/^0/$».nomm_eq : nommOf store table «s6/inter2-orig/$/^0/$».row.c = «s6/inter2-orig/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-orig/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-orig/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-orig/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-orig/$/^0/$».row.f) = nommG lib gul t x «s6/inter2-orig/$/^0/$».nomm :=
  «s6/inter2-orig/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-orig/$/^0/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/inter2-orig/$/^0/$ -/
noncomputable def formula25 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 8) x632) (C (A 0) (A 0))))))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 26: s6/inter2-orig/$ -/
noncomputable def formula26 : Noun := (C (A 7) (C (C (A 0) (A 1)) x633))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s6/inter2-orig/$`. -/
noncomputable abbrev «s6/inter2-orig/$».row : Row := row26

theorem «s6/inter2-orig/$».row_at : table.get 26 = some «s6/inter2-orig/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-orig/$`, as the dump has it. -/
noncomputable def «s6/inter2-orig/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 57) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 245) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 8) x632) (C (A 0) (A 0))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))))))

theorem «s6/inter2-orig/$».nomm_eq : nommOf store table «s6/inter2-orig/$».row.c = «s6/inter2-orig/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-orig/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-orig/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-orig/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-orig/$».row.f) = nommG lib gul t x «s6/inter2-orig/$».nomm :=
  «s6/inter2-orig/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-orig/$».row_at row26_checked gul t hx

/-- The row of `s6/inter2-collapse/$/^0/$`. -/
noncomputable abbrev «s6/inter2-collapse/$/^0/$».row : Row := row27

theorem «s6/inter2-collapse/$/^0/$».row_at : table.get 27 = some «s6/inter2-collapse/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-collapse/$/^0/$`, as the dump has it. -/
noncomputable def «s6/inter2-collapse/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (C (A 1) (A 1)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) x630))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 133496334104516346068064800013173419625) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 125)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.n0 14)) (Nomm.n0 2) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))))

theorem «s6/inter2-collapse/$/^0/$».nomm_eq : nommOf store table «s6/inter2-collapse/$/^0/$».row.c = «s6/inter2-collapse/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-collapse/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-collapse/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-collapse/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-collapse/$/^0/$».row.f) = nommG lib gul t x «s6/inter2-collapse/$/^0/$».nomm :=
  «s6/inter2-collapse/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-collapse/$/^0/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/inter2-collapse/$/^0/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 44975) (C (A 0) (A 31)))) Pill.nhbb4dccd22cce)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 14)))) (C (C (A 0) (A 2)) Pill.nh13df42ae7c39)))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/inter2-collapse/$`. -/
noncomputable abbrev «s6/inter2-collapse/$».row : Row := row28

theorem «s6/inter2-collapse/$».row_at : table.get 28 = some «s6/inter2-collapse/$».row := by kernel_rfl

/-- The nomm of `s6/inter2-collapse/$`, as the dump has it. -/
noncomputable def «s6/inter2-collapse/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 44975) (C (A 0) (A 31)))) Pill.nhbb4dccd22cce)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 14)))) (C (C (A 0) (A 2)) Pill.nh13df42ae7c39)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (C (C (C (A 1701736302) (A 0)) (A 0)) (C (A 1) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) x633))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 125017318840947299702828649) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 6) (Nomm.n0 61))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n0 2))))

theorem «s6/inter2-collapse/$».nomm_eq : nommOf store table «s6/inter2-collapse/$».row.c = «s6/inter2-collapse/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inter2-collapse/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inter2-collapse/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-collapse/$».row.k x) :
    minkR lib gul t x (store.env «s6/inter2-collapse/$».row.f) = nommG lib gul t x «s6/inter2-collapse/$».nomm :=
  «s6/inter2-collapse/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inter2-collapse/$».row_at row28_checked gul t hx

/-- the formula of row 28: s6/inter2-collapse/$ -/
noncomputable def formula28 : Noun := (C (A 8) (C (C (A 0) (A 12)) (C (A 7) x634)))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s6/full-ord/$`. -/
noncomputable abbrev «s6/full-ord/$».row : Row := row29

theorem «s6/full-ord/$».row_at : table.get 29 = some «s6/full-ord/$».row := by kernel_rfl

/-- The nomm of `s6/full-ord/$`, as the dump has it. -/
noncomputable def «s6/full-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n0 12) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n0 12) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 24)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))) (store.env 278))))))

theorem «s6/full-ord/$».nomm_eq : nommOf store table «s6/full-ord/$».row.c = «s6/full-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/full-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/full-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/full-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/full-ord/$».row.f) = nommG lib gul t x «s6/full-ord/$».nomm :=
  «s6/full-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/full-ord/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/full-ord/$ -/
noncomputable def formula29 : Noun := x636

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s6/held-out/$`. -/
noncomputable abbrev «s6/held-out/$».row : Row := row30

theorem «s6/held-out/$».row_at : table.get 30 = some «s6/held-out/$».row := by kernel_rfl

/-- The nomm of `s6/held-out/$`, as the dump has it. -/
noncomputable def «s6/held-out/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 12) n101)

theorem «s6/held-out/$».nomm_eq : nommOf store table «s6/held-out/$».row.c = «s6/held-out/$».nomm := by kernel_rfl

/-- **The first fact of `s6/held-out/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/held-out/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/held-out/$».row.k x) :
    minkR lib gul t x (store.env «s6/held-out/$».row.f) = nommG lib gul t x «s6/held-out/$».nomm :=
  «s6/held-out/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/held-out/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/held-out/$ -/
noncomputable def formula30 : Noun := (C (A 6) (C Pill.nh7e4730c92183 (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) x638))))))))))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- The row of `s6/shape-collapse/$`. -/
noncomputable abbrev «s6/shape-collapse/$».row : Row := row31

theorem «s6/shape-collapse/$».row_at : table.get 31 = some «s6/shape-collapse/$».row := by kernel_rfl

/-- The nomm of `s6/shape-collapse/$`, as the dump has it. -/
noncomputable def «s6/shape-collapse/$».nomm : Nomm := (Nomm.n7 n107 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh7e4730c92183 (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) x638))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 123)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))))

theorem «s6/shape-collapse/$».nomm_eq : nommOf store table «s6/shape-collapse/$».row.c = «s6/shape-collapse/$».nomm := by kernel_rfl

/-- **The first fact of `s6/shape-collapse/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/shape-collapse/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/shape-collapse/$».row.k x) :
    minkR lib gul t x (store.env «s6/shape-collapse/$».row.f) = nommG lib gul t x «s6/shape-collapse/$».nomm :=
  «s6/shape-collapse/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/shape-collapse/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/shape-collapse/$ -/
noncomputable def formula31 : Noun := (C (A 8) (C x640 Pill.nhcd12d57763be))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

end Gen.Inter
end Link
end Formalization
