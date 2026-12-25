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

/-- The row of `s7/pole/$`. -/
noncomputable abbrev «s7/pole/$».row : Row := row8

theorem «s7/pole/$».row_at : table.get 8 = some «s7/pole/$».row := by kernel_rfl

/-- The nomm of `s7/pole/$`, as the dump has it. -/
noncomputable def «s7/pole/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 7172963)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 56).fol) (some (Prod.mk (bellAt store table 56) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/pole/$».nomm_eq : nommOf store table «s7/pole/$».row.c = «s7/pole/$».nomm := by kernel_rfl

/-- **The first fact of `s7/pole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/pole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/pole/$».row.k x) :
    minkR lib gul t x (store.env «s7/pole/$».row.f) = nommG lib gul t x «s7/pole/$».nomm :=
  «s7/pole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/pole/$».row_at row8_checked gul t hx

/-- the formula of row 8: s7/pole/$ -/
noncomputable def formula8 : Noun := (C (A 8) x527)

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 56: s9/bell/$ -/
noncomputable def formula56 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row : Row := row9

theorem «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row_at : table.get 9 = some «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 31)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) x525))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$».row_at row9_checked gul t hx

/-- the formula of row 9: s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 31)))))) Pill.comp.h9ec1dc9ce37c))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-body/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-body/$».row : Row := row10

theorem «s6/comp/$/to-straight/$/^3/rewrite-body/$».row_at : table.get 10 = some «s6/comp/$/to-straight/$/^3/rewrite-body/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-body/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x527)) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 31)))))) Pill.comp.h9ec1dc9ce37c))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-body/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-body/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-body/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-body/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-body/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-body/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-body/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/comp/$/to-straight/$/^3/rewrite-body/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 30))) (C (A 8) (C (C (A 9) (C (A 100122619) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 0) (A 62)) x528))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 54: s15/spin/$ -/
noncomputable def formula54 : Noun := Pill.spin.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-hop/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row : Row := row11

theorem «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row_at : table.get 11 = some «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-hop/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-hop/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x517))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x512)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-hop/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-hop/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-hop/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-hop/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-hop/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-hop/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-hop/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/comp/$/to-straight/$/^3/rewrite-hop/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 9) (C (A 1519) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21) (C (A 0) (A 7)))) Pill.nhf677d0f59d6d))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-jump/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row : Row := row12

theorem «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row_at : table.get 12 = some «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-jump/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-jump/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x517))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x512)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-jump/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-jump/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-jump/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-jump/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-jump/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-jump/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-jump/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/comp/$/to-straight/$/^3/rewrite-jump/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 9) (C (A 1519) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21) (C (A 0) (A 7)))) Pill.comp.h5d1359d739c3))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-fin/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row : Row := row13

theorem «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row_at : table.get 13 = some «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-fin/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-fin/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 12)) n82 n109)

theorem «s6/comp/$/to-straight/$/^3/rewrite-fin/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-fin/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-fin/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-fin/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-fin/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-fin/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-fin/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/comp/$/to-straight/$/^3/rewrite-fin/$ -/
noncomputable def formula13 : Noun := (C (A 6) x536)

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^0/$».row : Row := row14

theorem «s6/comp/$/to-straight/$/^0/$».row_at : table.get 14 = some «s6/comp/$/to-straight/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65406) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 14) (Nomm.n0 10)))

theorem «s6/comp/$/to-straight/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^0/$».row.c = «s6/comp/$/to-straight/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^0/$».row_at row14_checked gul t hx

/-- The row of `s6/comp/$/to-straight/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^1/$».row : Row := row15

theorem «s6/comp/$/to-straight/$/^1/$».row_at : table.get 15 = some «s6/comp/$/to-straight/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 124) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.add.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579297) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 125) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 1))))

theorem «s6/comp/$/to-straight/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^1/$».row.c = «s6/comp/$/to-straight/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^1/$».nomm :=
  «s6/comp/$/to-straight/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^1/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/comp/$/to-straight/$/^1/$ -/
noncomputable def formula15 : Noun := (C (A 6) x537)

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 57: s16/add/$ -/
noncomputable def formula57 : Noun := Pill.add.battery

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

end Gen.ToStraight
end Link
end Formalization
