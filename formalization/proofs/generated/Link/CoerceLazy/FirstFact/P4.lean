import proofs.generated.Link.CoerceLazy.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$ s7/sure/$ s7/lazy-ent/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/uses-up/$ s6/looks/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/comp/$/sure-require-look/$+ s6/comp/$/soft-rel/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-ask/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/axe-in-need/$/^0/$ s6/axe-in-need/$ s6/comp/$/lax-open/$/^0/$/^0/$ s6/comp/$/lax-open/$/^0/$ s6/comp/$/lax-open/$ s6/comp/$/whole-need/$ s6/comp/$/whole-pre/$/^0/$ s6/comp/$/whole-pre/$ s6/comp/$/coerce-sure/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^1/$ s6/comp/$/coerce-sure/$/^1/$ s6/comp/$/coerce-sure/$ s6/comp/$/coerce-lazy/$/^0/$ s6/comp/$/coerce-lazy/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceLazy

open Nock

open SkaModel

/-- The row of `s6/comp/$/whole-pre/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/whole-pre/$/^0/$».row : Row := row32

theorem «s6/comp/$/whole-pre/$/^0/$».row_at : table.get 32 = some «s6/comp/$/whole-pre/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-pre/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-pre/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 120)) n179 (Nomm.cons (Nomm.cons (Nomm.n0 60) (Nomm.n0 6)) (Nomm.n0 126)))

theorem «s6/comp/$/whole-pre/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/whole-pre/$/^0/$».row.c = «s6/comp/$/whole-pre/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-pre/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-pre/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-pre/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-pre/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/whole-pre/$/^0/$».nomm :=
  «s6/comp/$/whole-pre/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-pre/$/^0/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/whole-pre/$/^0/$ -/
noncomputable def formula32 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 6) x754)))) (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))))))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s6/comp/$/whole-pre/$`. -/
noncomputable abbrev «s6/comp/$/whole-pre/$».row : Row := row33

theorem «s6/comp/$/whole-pre/$».row_at : table.get 33 = some «s6/comp/$/whole-pre/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-pre/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-pre/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 6) x754)))) (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/whole-pre/$».nomm_eq : nommOf store table «s6/comp/$/whole-pre/$».row.c = «s6/comp/$/whole-pre/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-pre/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-pre/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-pre/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-pre/$».row.f) = nommG lib gul t x «s6/comp/$/whole-pre/$».nomm :=
  «s6/comp/$/whole-pre/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-pre/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/whole-pre/$ -/
noncomputable def formula33 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) x755)))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^0/$».row : Row := row34

theorem «s6/comp/$/coerce-sure/$/^0/$».row_at : table.get 34 = some «s6/comp/$/coerce-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x733))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 2039)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x736)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 508)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 74).fol) (some (Prod.mk (bellAt store table 74) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/coerce-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^0/$».row.c = «s6/comp/$/coerce-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^0/$».nomm :=
  «s6/comp/$/coerce-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^0/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/comp/$/coerce-sure/$/^0/$ -/
noncomputable def formula34 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 1535) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 2039)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 13)) x756)))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 74: None -/
noncomputable def formula74 : Noun := Pill.in.put.battery

@[link_gen] theorem bell74_formula : (bellAt store table 74).fol = formula74 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^1/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^1/$/^0/$».row : Row := row35

theorem «s6/comp/$/coerce-sure/$/^1/$/^0/$».row_at : table.get 35 = some «s6/comp/$/coerce-sure/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 254)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 1018) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 17179869183) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4086) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 70).fol) (some (Prod.mk (bellAt store table 70) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2039)))))

theorem «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.c = «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^1/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm :=
  «s6/comp/$/coerce-sure/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^1/$/^0/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/coerce-sure/$/^1/$/^0/$ -/
noncomputable def formula35 : Noun := x757

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^1/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^1/$/^1/$».row : Row := row36

theorem «s6/comp/$/coerce-sure/$/^1/$/^1/$».row_at : table.get 36 = some «s6/comp/$/coerce-sure/$/^1/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^1/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 6)) (Nomm.n0 2044) n190)

theorem «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^1/$/^1/$».row.c = «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^1/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^1/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^1/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm :=
  «s6/comp/$/coerce-sure/$/^1/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^1/$/^1/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/coerce-sure/$/^1/$/^1/$ -/
noncomputable def formula36 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 0) (A 2044)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 34359738367)))) Pill.comp.hc5808a113229)) (C (A 6) x758))))))

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^1/$».row : Row := row37

theorem «s6/comp/$/coerce-sure/$/^1/$».row_at : table.get 37 = some «s6/comp/$/coerce-sure/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n239)

theorem «s6/comp/$/coerce-sure/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^1/$».row.c = «s6/comp/$/coerce-sure/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^1/$».nomm :=
  «s6/comp/$/coerce-sure/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^1/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/comp/$/coerce-sure/$/^1/$ -/
noncomputable def formula37 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x765)))

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$».row : Row := row38

theorem «s6/comp/$/coerce-sure/$».row_at : table.get 38 = some «s6/comp/$/coerce-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$».nomm : Nomm := (Nomm.n7 n247 n276)

theorem «s6/comp/$/coerce-sure/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$».row.c = «s6/comp/$/coerce-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$».nomm :=
  «s6/comp/$/coerce-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$».row_at row38_checked gul t hx

/-- the formula of row 38: s6/comp/$/coerce-sure/$ -/
noncomputable def formula38 : Noun := (C (A 8) Pill.comp.hc1e62d60994b)

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 43: s15/roll/$ -/
noncomputable def formula43 : Noun := Pill.roll.battery

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- the formula of row 46: None -/
noncomputable def formula46 : Noun := Pill.by.get.battery

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-lazy/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-lazy/$/^0/$».row : Row := row39

theorem «s6/comp/$/coerce-lazy/$/^0/$».row_at : table.get 39 = some «s6/comp/$/coerce-lazy/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-lazy/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-lazy/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) Pill.comp.hc1e62d60994b)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 115) (Nomm.n0 1015)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 5)) (Nomm.n0 510) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.add_ops.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 35726700841268616967716958051) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))))))))

theorem «s6/comp/$/coerce-lazy/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-lazy/$/^0/$».row.c = «s6/comp/$/coerce-lazy/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-lazy/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-lazy/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-lazy/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-lazy/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-lazy/$/^0/$».nomm :=
  «s6/comp/$/coerce-lazy/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-lazy/$/^0/$».row_at row39_checked gul t hx

/-- the formula of row 39: s6/comp/$/coerce-lazy/$/^0/$ -/
noncomputable def formula39 : Noun := (C (A 7) x767)

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
