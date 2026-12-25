import proofs.generated.Link.RegisterTemplate.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/index-arms/$/^0/$+ s8/index-arms/$+ s8/register-template/$/^0/$+ s8/register-template/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RegisterTemplate

open Nock

open SkaModel

noncomputable def x281 : Noun := link_no_info% C (C (A 10) (C (C (A 59) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 65535)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 2)))))))) Pill.nhaccc557b31bb))) (C (A 0) (A 1)))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 56))) (C (A 0) (A 1))))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 3) (C (A 0) (A 57))) (C Pill.nh9c93846cf902 (C (A 0) (A 59))))))) (C (A 0) (A 59)))))
noncomputable def n1 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.has.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))
noncomputable def n2 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)))))))) (Nomm.n0 1))
noncomputable def n3 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n4 : Nomm := (Nomm.n10 478 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 990) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n5 : Nomm := (Nomm.n10 1918 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) (C (A 7) x281)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 60) (Nomm.n0 3966))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n6 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 244) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n10 2 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 494) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 245) (Nomm.n0 60)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 119)) (Nomm.n0 0))
noncomputable def n7 : Nomm := (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1982) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 60)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 119))
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 57)) (Nomm.n1 (A 1))) n6 n7)
noncomputable def n9 : Nomm := (Nomm.n7 n5 n8)
noncomputable def n10 : Nomm := (Nomm.n7 n4 n9)
noncomputable def n11 : Nomm := (Nomm.n7 (Nomm.n10 1919 (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.n0 118))) (Nomm.n0 1919)) (Nomm.n0 1)) n10)
noncomputable def n12 : Nomm := (Nomm.n6 n3 n11 (Nomm.n0 0))
noncomputable def n13 : Nomm := (Nomm.n7 n2 n12)
noncomputable def n14 : Nomm := (Nomm.n6 n1 (Nomm.n0 55) n13)
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.n10 26 (Nomm.n7 (Nomm.cons (Nomm.n0 26) (Nomm.n0 63)) (Nomm.n7 (Nomm.cons (Nomm.n1 x257) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n14)

attribute [link_gen] n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15

/-- The row of `s8/index-arms/$/^0/$`. -/
noncomputable abbrev «s8/index-arms/$/^0/$».row : Row := row0

theorem «s8/index-arms/$/^0/$».row_at : table.get 0 = some «s8/index-arms/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/index-arms/$/^0/$`, as the dump has it. -/
noncomputable def «s8/index-arms/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 59 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n3 (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 59 (Nomm.n7 (Nomm.n10 28 (Nomm.n0 56) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n3 (Nomm.n0 57)) (Nomm.n7 (Nomm.n10 28 (Nomm.n0 57) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 59))) (Nomm.n0 59)))

theorem «s8/index-arms/$/^0/$».nomm_eq : nommOf store table «s8/index-arms/$/^0/$».row.c = «s8/index-arms/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/index-arms/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/index-arms/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/index-arms/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/index-arms/$/^0/$».row.f) = nommG lib gul t x «s8/index-arms/$/^0/$».nomm :=
  «s8/index-arms/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/index-arms/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s8/index-arms/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 7) x281)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 5: None -/
noncomputable def formula5 : Noun := Pill.ju.put.battery

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s8/index-arms/$`. -/
noncomputable abbrev «s8/index-arms/$».row : Row := row1

theorem «s8/index-arms/$».row_at : table.get 1 = some «s8/index-arms/$».row := by kernel_rfl

/-- The nomm of `s8/index-arms/$`, as the dump has it. -/
noncomputable def «s8/index-arms/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.has.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 27) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) x281)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))

theorem «s8/index-arms/$».nomm_eq : nommOf store table «s8/index-arms/$».row.c = «s8/index-arms/$».nomm := by kernel_rfl

/-- **The first fact of `s8/index-arms/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/index-arms/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/index-arms/$».row.k x) :
    minkR lib gul t x (store.env «s8/index-arms/$».row.f) = nommG lib gul t x «s8/index-arms/$».nomm :=
  «s8/index-arms/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/index-arms/$».row_at row1_checked gul t hx

/-- the formula of row 1: s8/index-arms/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) (C (A 7) x281)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 4: None -/
noncomputable def formula4 : Noun := Pill.ju.has.battery

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s8/register-template/$/^0/$`. -/
noncomputable abbrev «s8/register-template/$/^0/$».row : Row := row2

theorem «s8/register-template/$/^0/$».row_at : table.get 2 = some «s8/register-template/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/register-template/$/^0/$`, as the dump has it. -/
noncomputable def «s8/register-template/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 6) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef Pill.nh76b6e7d47bfe))))) (some (Prod.mk (bellAt store table 6) (Prod.mk (some (A 0)) Sock.dunno))))))

theorem «s8/register-template/$/^0/$».nomm_eq : nommOf store table «s8/register-template/$/^0/$».row.c = «s8/register-template/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-template/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-template/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-template/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-template/$/^0/$».row.f) = nommG lib gul t x «s8/register-template/$/^0/$».nomm :=
  «s8/register-template/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-template/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/register-template/$/^0/$ -/
noncomputable def formula2 : Noun := x257

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 6: None -/
noncomputable def formula6 : Noun := (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef Pill.nh76b6e7d47bfe))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s8/register-template/$`. -/
noncomputable abbrev «s8/register-template/$».row : Row := row3

theorem «s8/register-template/$».row_at : table.get 3 = some «s8/register-template/$».row := by kernel_rfl

/-- The nomm of `s8/register-template/$`, as the dump has it. -/
noncomputable def «s8/register-template/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) n15 (Nomm.n0 0))

theorem «s8/register-template/$».nomm_eq : nommOf store table «s8/register-template/$».row.c = «s8/register-template/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-template/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-template/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-template/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-template/$».row.f) = nommG lib gul t x «s8/register-template/$».nomm :=
  «s8/register-template/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-template/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/register-template/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 7) (C (C (A 10) (C (C (A 26) (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) x257) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 6) x262))) (C (A 0) (A 0)))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 7: s10/ca/all/$ -/
noncomputable def formula7 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `row6/`. -/
noncomputable abbrev «row6/».row : Row := row6

theorem «row6/».row_at : table.get 6 = some «row6/».row := by kernel_rfl

/-- The nomm of `row6/`, as the dump has it. -/
noncomputable def «row6/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 12) (Nomm.cons (Nomm.n0 12) (Nomm.n0 4))) (Nomm.cons (Nomm.n0 13) (Nomm.n0 5))))))

theorem «row6/».nomm_eq : nommOf store table «row6/».row.c = «row6/».nomm := by kernel_rfl

/-- **The first fact of `row6/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row6/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row6/».row.k x) :
    minkR lib gul t x (store.env «row6/».row.f) = nommG lib gul t x «row6/».nomm :=
  «row6/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row6/».row_at row6_checked gul t hx

end Gen.RegisterTemplate
end Link
end Formalization
