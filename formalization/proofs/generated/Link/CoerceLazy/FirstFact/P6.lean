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

/-- The row of `row61/`. -/
noncomputable abbrev «row61/».row : Row := row61

theorem «row61/».row_at : table.get 61 = some «row61/».row := by kernel_rfl

/-- The nomm of `row61/`, as the dump has it. -/
noncomputable def «row61/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row61/».nomm_eq : nommOf store table «row61/».row.c = «row61/».nomm := by kernel_rfl

/-- **The first fact of `row61/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row61/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row61/».row.k x) :
    minkR lib gul t x (store.env «row61/».row.f) = nommG lib gul t x «row61/».nomm :=
  «row61/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row61/».row_at row61_checked gul t hx

/-- The row of `row62/`. -/
noncomputable abbrev «row62/».row : Row := row62

theorem «row62/».row_at : table.get 62 = some «row62/».row := by kernel_rfl

/-- The nomm of `row62/`, as the dump has it. -/
noncomputable def «row62/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row62/».nomm_eq : nommOf store table «row62/».row.c = «row62/».nomm := by kernel_rfl

/-- **The first fact of `row62/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row62/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row62/».row.k x) :
    minkR lib gul t x (store.env «row62/».row.f) = nommG lib gul t x «row62/».nomm :=
  «row62/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row62/».row_at row62_checked gul t hx

/-- The row of `row77/`. -/
noncomputable abbrev «row77/».row : Row := row77

theorem «row77/».row_at : table.get 77 = some «row77/».row := by kernel_rfl

/-- The nomm of `row77/`, as the dump has it. -/
noncomputable def «row77/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 97).fol) (some (Prod.mk (bellAt store table 97) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 77).fol) (some (Prod.mk (bellAt store table 77) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 77).fol) (some (Prod.mk (bellAt store table 77) (Prod.mk none Sock.dunno))))))))

theorem «row77/».nomm_eq : nommOf store table «row77/».row.c = «row77/».nomm := by kernel_rfl

/-- **The first fact of `row77/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row77/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row77/».row.k x) :
    minkR lib gul t x (store.env «row77/».row.f) = nommG lib gul t x «row77/».nomm :=
  «row77/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row77/».row_at row77_checked gul t hx

/-- the formula of row 77: None -/
noncomputable def formula77 : Noun := Pill.by.get.loop

@[link_gen] theorem bell77_formula : (bellAt store table 77).fol = formula77 := by kernel_rfl

/-- the formula of row 97: s15/gor/$ -/
noncomputable def formula97 : Noun := Pill.gor.battery

@[link_gen] theorem bell97_formula : (bellAt store table 97).fol = formula97 := by kernel_rfl

/-- The row of `row84/`. -/
noncomputable abbrev «row84/».row : Row := row84

theorem «row84/».row_at : table.get 84 = some «row84/».row := by kernel_rfl

/-- The nomm of `row84/`, as the dump has it. -/
noncomputable def «row84/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row84/».nomm_eq : nommOf store table «row84/».row.c = «row84/».nomm := by kernel_rfl

/-- **The first fact of `row84/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row84/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row84/».row.k x) :
    minkR lib gul t x (store.env «row84/».row.f) = nommG lib gul t x «row84/».nomm :=
  «row84/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row84/».row_at row84_checked gul t hx

/-- the formula of row 84: None -/
noncomputable def formula84 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell84_formula : (bellAt store table 84).fol = formula84 := by kernel_rfl

/-- The row of `row87/`. -/
noncomputable abbrev «row87/».row : Row := row87

theorem «row87/».row_at : table.get 87 = some «row87/».row := by kernel_rfl

/-- The nomm of `row87/`, as the dump has it. -/
noncomputable def «row87/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row87/».nomm_eq : nommOf store table «row87/».row.c = «row87/».nomm := by kernel_rfl

/-- **The first fact of `row87/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row87/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row87/».row.k x) :
    minkR lib gul t x (store.env «row87/».row.f) = nommG lib gul t x «row87/».nomm :=
  «row87/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row87/».row_at row87_checked gul t hx

/-- the formula of row 87: None -/
noncomputable def formula87 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

/-- The row of `row88/`. -/
noncomputable abbrev «row88/».row : Row := row88

theorem «row88/».row_at : table.get 88 = some «row88/».row := by kernel_rfl

/-- The nomm of `row88/`, as the dump has it. -/
noncomputable def «row88/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 104).fol) (some (Prod.mk (bellAt store table 104) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 88).fol) (some (Prod.mk (bellAt store table 88) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 88).fol) (some (Prod.mk (bellAt store table 88) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row88/».nomm_eq : nommOf store table «row88/».row.c = «row88/».nomm := by kernel_rfl

/-- **The first fact of `row88/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row88/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row88/».row.k x) :
    minkR lib gul t x (store.env «row88/».row.f) = nommG lib gul t x «row88/».nomm :=
  «row88/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row88/».row_at row88_checked gul t hx

/-- the formula of row 104: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula104 : Noun := (C (A 8) x78)

@[link_gen] theorem bell104_formula : (bellAt store table 104).fol = formula104 := by kernel_rfl

/-- The row of `row90/`. -/
noncomputable abbrev «row90/».row : Row := row90

theorem «row90/».row_at : table.get 90 = some «row90/».row := by kernel_rfl

/-- The nomm of `row90/`, as the dump has it. -/
noncomputable def «row90/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n289)

theorem «row90/».nomm_eq : nommOf store table «row90/».row.c = «row90/».nomm := by kernel_rfl

/-- **The first fact of `row90/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row90/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row90/».row.k x) :
    minkR lib gul t x (store.env «row90/».row.f) = nommG lib gul t x «row90/».nomm :=
  «row90/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row90/».row_at row90_checked gul t hx

/-- the formula of row 90: None -/
noncomputable def formula90 : Noun := Pill.by.put.loop

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- the formula of row 106: s15/mor/$ -/
noncomputable def formula106 : Noun := Pill.mor.battery

@[link_gen] theorem bell106_formula : (bellAt store table 106).fol = formula106 := by kernel_rfl

/-- The row of `row99/`. -/
noncomputable abbrev «row99/».row : Row := row99

theorem «row99/».row_at : table.get 99 = some «row99/».row := by kernel_rfl

/-- The nomm of `row99/`, as the dump has it. -/
noncomputable def «row99/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n294)

theorem «row99/».nomm_eq : nommOf store table «row99/».row.c = «row99/».nomm := by kernel_rfl

/-- **The first fact of `row99/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row99/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row99/».row.k x) :
    minkR lib gul t x (store.env «row99/».row.f) = nommG lib gul t x «row99/».nomm :=
  «row99/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row99/».row_at row99_checked gul t hx

/-- the formula of row 99: None -/
noncomputable def formula99 : Noun := Pill.in.put.loop

@[link_gen] theorem bell99_formula : (bellAt store table 99).fol = formula99 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
