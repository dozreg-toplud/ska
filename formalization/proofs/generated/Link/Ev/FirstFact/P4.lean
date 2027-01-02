import proofs.generated.Link.Ev.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/ev/last/$ s15/xeb/$ s8/ev/bat/$ s8/ev/built/$/^0/$+ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$+ s8/ev/has/$ s8/ev/slot/$/^0/$+ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$+ s8/ev/wide/$ s8/ev/edit/$/^0/$+ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$+ s8/chain-cape/$/^0/$+ s8/chain-cape/$+ s8/ev/code/$/^0/$+ s8/ev/code/$+ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$+ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$+ s8/ev/jet/$/^1/$+ s8/ev/jet/$+ s8/ev/peak/$ s8/ev/sock-of/$+ s8/ev/spring-of/$+ s8/ev-bat/$ s8/ev/go/$+ s8/ev/eval/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Ev

open Nock

open SkaModel

/-- The row of `s8/ev-bat/$`. -/
noncomputable abbrev «s8/ev-bat/$».row : Row := row32

theorem «s8/ev-bat/$».row_at : table.get 32 = some «s8/ev-bat/$».row := by kernel_rfl

/-- The nomm of `s8/ev-bat/$`, as the dump has it. -/
noncomputable def «s8/ev-bat/$».nomm : Nomm := (Nomm.n7 n197 n198)

theorem «s8/ev-bat/$».nomm_eq : nommOf store table «s8/ev-bat/$».row.c = «s8/ev-bat/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev-bat/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev-bat/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev-bat/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev-bat/$».row.f) = nommG lib gul t x «s8/ev-bat/$».nomm :=
  «s8/ev-bat/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev-bat/$».row_at row32_checked gul t hx

/-- the formula of row 32: s8/ev-bat/$ -/
noncomputable def formula32 : Noun := (C (A 8) x461)

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s8/ev/go/$`. -/
noncomputable abbrev «s8/ev/go/$».row : Row := row33

theorem «s8/ev/go/$».row_at : table.get 33 = some «s8/ev/go/$».row := by kernel_rfl

/-- The nomm of `s8/ev/go/$`, as the dump has it. -/
noncomputable def «s8/ev/go/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n1 (A 0)) n277)

theorem «s8/ev/go/$».nomm_eq : nommOf store table «s8/ev/go/$».row.c = «s8/ev/go/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/go/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/go/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/go/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/go/$».row.f) = nommG lib gul t x «s8/ev/go/$».nomm :=
  «s8/ev/go/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/go/$».row_at row33_checked gul t hx

/-- the formula of row 33: s8/ev/go/$ -/
noncomputable def formula33 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 7) x465))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 37: None -/
noncomputable def formula37 : Noun := Pill.by.put.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s8/ev/eval/$`. -/
noncomputable abbrev «s8/ev/eval/$».row : Row := row34

theorem «s8/ev/eval/$».row_at : table.get 34 = some «s8/ev/eval/$».row := by kernel_rfl

/-- The nomm of `s8/ev/eval/$`, as the dump has it. -/
noncomputable def «s8/ev/eval/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C x352 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5599) (C (A 0) (A 15)))) Pill.comp.h9e43c122f1d5)) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) x353)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x356))))))))) (some (Prod.mk (bellAt store table 35) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/ev/eval/$».nomm_eq : nommOf store table «s8/ev/eval/$».row.c = «s8/ev/eval/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/eval/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/eval/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/eval/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/eval/$».row.f) = nommG lib gul t x «s8/ev/eval/$».nomm :=
  «s8/ev/eval/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/eval/$».row_at row34_checked gul t hx

/-- the formula of row 34: s8/ev/eval/$ -/
noncomputable def formula34 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C x352 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5599) (C (A 0) (A 15)))) Pill.comp.h9e43c122f1d5)) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) x353)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x356))))))))))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 35: None -/
noncomputable def formula35 : Noun := (C (A 8) (C x352 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5599) (C (A 0) (A 15)))) Pill.comp.h9e43c122f1d5)) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) x353)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x356))))))))

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- The row of `row35/`. -/
noncomputable abbrev «row35/».row : Row := row35

theorem «row35/».row_at : table.get 35 = some «row35/».row := by kernel_rfl

/-- The nomm of `row35/`, as the dump has it. -/
noncomputable def «row35/».nomm : Nomm := (Nomm.n7 n282 n295)

theorem «row35/».nomm_eq : nommOf store table «row35/».row.c = «row35/».nomm := by kernel_rfl

/-- **The first fact of `row35/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row35/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row35/».row.k x) :
    minkR lib gul t x (store.env «row35/».row.f) = nommG lib gul t x «row35/».nomm :=
  «row35/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row35/».row_at row35_checked gul t hx

/-- the formula of row 48: s15/sy/$ -/
noncomputable def formula48 : Noun := (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) Pill.nh2f957d2c0088)) Pill.comp.hc5808a113229))))

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- the formula of row 49: s15/sy -/
noncomputable def formula49 : Noun := (C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1))))))

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- The row of `row40/`. -/
noncomputable abbrev «row40/».row : Row := row40

theorem «row40/».row_at : table.get 40 = some «row40/».row := by kernel_rfl

/-- The nomm of `row40/`, as the dump has it. -/
noncomputable def «row40/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 114)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.pi.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26992) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.pi.cons.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1936617315) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))) (store.env 1925))))

theorem «row40/».nomm_eq : nommOf store table «row40/».row.c = «row40/».nomm := by kernel_rfl

/-- **The first fact of `row40/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row40/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row40/».row.k x) :
    minkR lib gul t x (store.env «row40/».row.f) = nommG lib gul t x «row40/».nomm :=
  «row40/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row40/».row_at row40_checked gul t hx

/-- The row of `row41/`. -/
noncomputable abbrev «row41/».row : Row := row41

theorem «row41/».row_at : table.get 41 = some «row41/».row := by kernel_rfl

/-- The nomm of `row41/`, as the dump has it. -/
noncomputable def «row41/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 13)) n298)

theorem «row41/».nomm_eq : nommOf store table «row41/».row.c = «row41/».nomm := by kernel_rfl

/-- **The first fact of `row41/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row41/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row41/».row.k x) :
    minkR lib gul t x (store.env «row41/».row.f) = nommG lib gul t x «row41/».nomm :=
  «row41/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row41/».row_at row41_checked gul t hx

/-- The row of `row43/`. -/
noncomputable abbrev «row43/».row : Row := row43

theorem «row43/».row_at : table.get 43 = some «row43/».row := by kernel_rfl

/-- The nomm of `row43/`, as the dump has it. -/
noncomputable def «row43/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 28) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C x426 (C (A 6) x430)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))))

theorem «row43/».nomm_eq : nommOf store table «row43/».row.c = «row43/».nomm := by kernel_rfl

/-- **The first fact of `row43/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row43/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x (store.env «row43/».row.f) = nommG lib gul t x «row43/».nomm :=
  «row43/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row43/».row_at row43_checked gul t hx

/-- The row of `row44/`. -/
noncomputable abbrev «row44/».row : Row := row44

theorem «row44/».row_at : table.get 44 = some «row44/».row := by kernel_rfl

/-- The nomm of `row44/`, as the dump has it. -/
noncomputable def «row44/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) n309)

theorem «row44/».nomm_eq : nommOf store table «row44/».row.c = «row44/».nomm := by kernel_rfl

/-- **The first fact of `row44/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row44/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row44/».row.k x) :
    minkR lib gul t x (store.env «row44/».row.f) = nommG lib gul t x «row44/».nomm :=
  «row44/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row44/».row_at row44_checked gul t hx

/-- the formula of row 45: None -/
noncomputable def formula45 : Noun := Pill.by.has.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

end Gen.Ev
end Link
end Formalization
