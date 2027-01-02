import proofs.generated.Link.ToStraight.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$+ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$+ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$+ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$+ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$+ s7/map-regs/$/$+ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$+ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$+ s6/comp/$/to-straight/$/^3/$/^0/$+ s6/comp/$/to-straight/$/^3/$/^gate/$+ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$+ s7/blob/$+ s15/map/$/^0/$+ s6/comp/$/to-straight/$/^3/$+ s6/comp/$/to-straight/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ToStraight

open Nock

open SkaModel

/-- The row of `s6/comp/$/to-straight/$/^2/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^2/$».row : Row := row16

theorem «s6/comp/$/to-straight/$/^2/$».row_at : table.get 16 = some «s6/comp/$/to-straight/$/^2/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^2/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^2/$».nomm : Nomm := (Nomm.n6 n126 n127 n128)

theorem «s6/comp/$/to-straight/$/^2/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^2/$».row.c = «s6/comp/$/to-straight/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^2/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^2/$».nomm :=
  «s6/comp/$/to-straight/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^2/$».row_at row16_checked gul t hx

/-- the formula of row 55: s16/lth/$ -/
noncomputable def formula55 : Noun := Pill.lth.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- the formula of row 56: s16/sub/$ -/
noncomputable def formula56 : Noun := Pill.sub.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s7/map-regs/$/$/^1/$`. -/
noncomputable abbrev «s7/map-regs/$/$/^1/$».row : Row := row17

theorem «s7/map-regs/$/$/^1/$».row_at : table.get 17 = some «s7/map-regs/$/$/^1/$».row := by kernel_rfl

/-- The nomm of `s7/map-regs/$/$/^1/$`, as the dump has it. -/
noncomputable def «s7/map-regs/$/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n10 7 (Nomm.n7 (Nomm.cons (Nomm.n0 254) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) n164)

theorem «s7/map-regs/$/$/^1/$».nomm_eq : nommOf store table «s7/map-regs/$/$/^1/$».row.c = «s7/map-regs/$/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s7/map-regs/$/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/map-regs/$/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/map-regs/$/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s7/map-regs/$/$/^1/$».row.f) = nommG lib gul t x «s7/map-regs/$/$/^1/$».nomm :=
  «s7/map-regs/$/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/map-regs/$/$/^1/$».row_at row17_checked gul t hx

/-- the formula of row 17: s7/map-regs/$/$/^1/$ -/
noncomputable def formula17 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C Pill.nh84c4c86f3c44 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C Pill.nh47f3efbe0f8d (C (A 6) x624)))))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 57: s15/turn/$ -/
noncomputable def formula57 : Noun := Pill.turn.battery

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- The row of `s7/map-regs/$/$`. -/
noncomputable abbrev «s7/map-regs/$/$».row : Row := row18

theorem «s7/map-regs/$/$».row_at : table.get 18 = some «s7/map-regs/$/$».row := by kernel_rfl

/-- The nomm of `s7/map-regs/$/$`, as the dump has it. -/
noncomputable def «s7/map-regs/$/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 372) (C (A 0) (A 2097151)))) Pill.nh824206378f87)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 6))))) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 126)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7107698) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C Pill.nh84c4c86f3c44 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C Pill.nh47f3efbe0f8d (C (A 6) x624)))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (C (A 7171938) (A 0))) (store.env 10))))))

theorem «s7/map-regs/$/$».nomm_eq : nommOf store table «s7/map-regs/$/$».row.c = «s7/map-regs/$/$».nomm := by kernel_rfl

/-- **The first fact of `s7/map-regs/$/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/map-regs/$/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/map-regs/$/$».row.k x) :
    minkR lib gul t x (store.env «s7/map-regs/$/$».row.f) = nommG lib gul t x «s7/map-regs/$/$».nomm :=
  «s7/map-regs/$/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/map-regs/$/$».row_at row18_checked gul t hx

/-- the formula of row 18: s7/map-regs/$/$ -/
noncomputable def formula18 : Noun := (C (A 8) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C x625 (C (A 0) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))) Pill.nhef30005100b3)))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 58: s15/turn/$ -/
noncomputable def formula58 : Noun := Pill.turn.battery

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row : Row := row19

theorem «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row_at : table.get 19 = some «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm : Nomm := (Nomm.n10 2 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.nhac1fae257320) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 5983) (C (A 0) (A 31)))) Pill.nh6ee30b3ae641))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1022) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 5983) (C (A 0) (A 31)))) Pill.nh6ee30b3ae641))) (Nomm.n0 1)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 59).fol) (some (Prod.mk (bellAt store table 59) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))

theorem «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row.c = «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ -/
noncomputable def formula19 : Noun := x626

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 59: s15/turn/$ -/
noncomputable def formula59 : Noun := Pill.turn.battery

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/chase-fin/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/chase-fin/$».row : Row := row20

theorem «s6/comp/$/to-straight/$/^3/chase-fin/$».row_at : table.get 20 = some «s6/comp/$/to-straight/$/^3/chase-fin/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/chase-fin/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/chase-fin/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x626) (Nomm.n0 1))) (Nomm.n0 1)) n193)

theorem «s6/comp/$/to-straight/$/^3/chase-fin/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/chase-fin/$».row.c = «s6/comp/$/to-straight/$/^3/chase-fin/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/chase-fin/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/chase-fin/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/chase-fin/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/chase-fin/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/chase-fin/$».nomm :=
  «s6/comp/$/to-straight/$/^3/chase-fin/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/chase-fin/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/to-straight/$/^3/chase-fin/$ -/
noncomputable def formula20 : Noun := (C (A 8) Pill.comp.ha47d0073bbc7)

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row : Row := row21

theorem «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row_at : table.get 21 = some «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 28)) (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 62)) n199)

theorem «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ -/
noncomputable def formula21 : Noun := x633

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-input/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-input/$».row : Row := row22

theorem «s6/comp/$/to-straight/$/^3/rewrite-input/$».row_at : table.get 22 = some «s6/comp/$/to-straight/$/^3/rewrite-input/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-input/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-input/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 x633) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-input/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-input/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-input/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-input/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-input/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-input/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-input/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-input/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-input/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-input/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/to-straight/$/^3/rewrite-input/$ -/
noncomputable def formula22 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 8) (C (C (A 1) x633) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 0)))))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/$/^0/$».row : Row := row23

theorem «s6/comp/$/to-straight/$/^3/$/^0/$».row_at : table.get 23 = some «s6/comp/$/to-straight/$/^3/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/$/^0/$».nomm : Nomm := (Nomm.n6 n207 (Nomm.n0 13) n208)

theorem «s6/comp/$/to-straight/$/^3/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/$/^0/$».row.c = «s6/comp/$/to-straight/$/^3/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^3/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/$/^0/$».row_at row23_checked gul t hx

/-- the formula of row 23: s6/comp/$/to-straight/$/^3/$/^0/$ -/
noncomputable def formula23 : Noun := (C (A 6) x635)

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

end Gen.ToStraight
end Link
end Formalization
