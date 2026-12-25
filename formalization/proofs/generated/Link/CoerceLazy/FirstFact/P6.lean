import proofs.generated.Link.CoerceLazy.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$ s7/sure/$ s7/lazy-ent/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/uses-up/$ s6/looks/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/comp/$/sure-require-look/$+ s6/comp/$/soft-rel/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-ask/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/axe-in-need/$/^0/$ s6/axe-in-need/$ s6/comp/$/lax-open/$/^0/$/^0/$ s6/comp/$/lax-open/$/^0/$ s6/comp/$/lax-open/$ s6/comp/$/coerce-sure/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^1/$ s6/comp/$/coerce-sure/$/^1/$ s6/comp/$/coerce-sure/$ s6/comp/$/coerce-lazy/$/^0/$ s6/comp/$/coerce-lazy/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceLazy

open Nock

open SkaModel

/-- The row of `row81/`. -/
noncomputable abbrev «row81/».row : Row := row81

theorem «row81/».row_at : table.get 81 = some «row81/».row := by kernel_rfl

/-- The nomm of `row81/`, as the dump has it. -/
noncomputable def «row81/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row81/».nomm_eq : nommOf store table «row81/».row.c = «row81/».nomm := by kernel_rfl

/-- **The first fact of `row81/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row81/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row81/».row.k x) :
    minkR lib gul t x (store.env «row81/».row.f) = nommG lib gul t x «row81/».nomm :=
  «row81/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row81/».row_at row81_checked gul t hx

/-- the formula of row 81: None -/
noncomputable def formula81 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell81_formula : (bellAt store table 81).fol = formula81 := by kernel_rfl

/-- The row of `row84/`. -/
noncomputable abbrev «row84/».row : Row := row84

theorem «row84/».row_at : table.get 84 = some «row84/».row := by kernel_rfl

/-- The nomm of `row84/`, as the dump has it. -/
noncomputable def «row84/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row84/».nomm_eq : nommOf store table «row84/».row.c = «row84/».nomm := by kernel_rfl

/-- **The first fact of `row84/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row84/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row84/».row.k x) :
    minkR lib gul t x (store.env «row84/».row.f) = nommG lib gul t x «row84/».nomm :=
  «row84/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row84/».row_at row84_checked gul t hx

/-- the formula of row 84: None -/
noncomputable def formula84 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell84_formula : (bellAt store table 84).fol = formula84 := by kernel_rfl

/-- The row of `row85/`. -/
noncomputable abbrev «row85/».row : Row := row85

theorem «row85/».row_at : table.get 85 = some «row85/».row := by kernel_rfl

/-- The nomm of `row85/`, as the dump has it. -/
noncomputable def «row85/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 101).fol) (some (Prod.mk (bellAt store table 101) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 85).fol) (some (Prod.mk (bellAt store table 85) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 85).fol) (some (Prod.mk (bellAt store table 85) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row85/».nomm_eq : nommOf store table «row85/».row.c = «row85/».nomm := by kernel_rfl

/-- **The first fact of `row85/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row85/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row85/».row.k x) :
    minkR lib gul t x (store.env «row85/».row.f) = nommG lib gul t x «row85/».nomm :=
  «row85/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row85/».row_at row85_checked gul t hx

/-- the formula of row 101: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula101 : Noun := (C (A 8) x53)

@[link_gen] theorem bell101_formula : (bellAt store table 101).fol = formula101 := by kernel_rfl

/-- The row of `row87/`. -/
noncomputable abbrev «row87/».row : Row := row87

theorem «row87/».row_at : table.get 87 = some «row87/».row := by kernel_rfl

/-- The nomm of `row87/`, as the dump has it. -/
noncomputable def «row87/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n233)

theorem «row87/».nomm_eq : nommOf store table «row87/».row.c = «row87/».nomm := by kernel_rfl

/-- **The first fact of `row87/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row87/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row87/».row.k x) :
    minkR lib gul t x (store.env «row87/».row.f) = nommG lib gul t x «row87/».nomm :=
  «row87/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row87/».row_at row87_checked gul t hx

/-- the formula of row 87: None -/
noncomputable def formula87 : Noun := Pill.by.put.loop

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

/-- the formula of row 103: s15/mor/$ -/
noncomputable def formula103 : Noun := Pill.mor.battery

@[link_gen] theorem bell103_formula : (bellAt store table 103).fol = formula103 := by kernel_rfl

/-- The row of `row96/`. -/
noncomputable abbrev «row96/».row : Row := row96

theorem «row96/».row_at : table.get 96 = some «row96/».row := by kernel_rfl

/-- The nomm of `row96/`, as the dump has it. -/
noncomputable def «row96/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n238)

theorem «row96/».nomm_eq : nommOf store table «row96/».row.c = «row96/».nomm := by kernel_rfl

/-- **The first fact of `row96/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row96/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row96/».row.k x) :
    minkR lib gul t x (store.env «row96/».row.f) = nommG lib gul t x «row96/».nomm :=
  «row96/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row96/».row_at row96_checked gul t hx

/-- the formula of row 96: None -/
noncomputable def formula96 : Noun := Pill.in.put.loop

@[link_gen] theorem bell96_formula : (bellAt store table 96).fol = formula96 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
