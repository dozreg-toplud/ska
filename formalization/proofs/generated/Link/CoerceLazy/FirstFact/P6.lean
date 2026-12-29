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

/-- The row of `row85/`. -/
noncomputable abbrev «row85/».row : Row := row85

theorem «row85/».row_at : table.get 85 = some «row85/».row := by kernel_rfl

/-- The nomm of `row85/`, as the dump has it. -/
noncomputable def «row85/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row85/».nomm_eq : nommOf store table «row85/».row.c = «row85/».nomm := by kernel_rfl

/-- **The first fact of `row85/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row85/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row85/».row.k x) :
    minkR lib gul t x (store.env «row85/».row.f) = nommG lib gul t x «row85/».nomm :=
  «row85/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row85/».row_at row85_checked gul t hx

/-- the formula of row 85: None -/
noncomputable def formula85 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell85_formula : (bellAt store table 85).fol = formula85 := by kernel_rfl

/-- The row of `row88/`. -/
noncomputable abbrev «row88/».row : Row := row88

theorem «row88/».row_at : table.get 88 = some «row88/».row := by kernel_rfl

/-- The nomm of `row88/`, as the dump has it. -/
noncomputable def «row88/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row88/».nomm_eq : nommOf store table «row88/».row.c = «row88/».nomm := by kernel_rfl

/-- **The first fact of `row88/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row88/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row88/».row.k x) :
    minkR lib gul t x (store.env «row88/».row.f) = nommG lib gul t x «row88/».nomm :=
  «row88/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row88/».row_at row88_checked gul t hx

/-- the formula of row 88: None -/
noncomputable def formula88 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell88_formula : (bellAt store table 88).fol = formula88 := by kernel_rfl

/-- The row of `row89/`. -/
noncomputable abbrev «row89/».row : Row := row89

theorem «row89/».row_at : table.get 89 = some «row89/».row := by kernel_rfl

/-- The nomm of `row89/`, as the dump has it. -/
noncomputable def «row89/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 104).fol) (some (Prod.mk (bellAt store table 104) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row89/».nomm_eq : nommOf store table «row89/».row.c = «row89/».nomm := by kernel_rfl

/-- **The first fact of `row89/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row89/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row89/».row.k x) :
    minkR lib gul t x (store.env «row89/».row.f) = nommG lib gul t x «row89/».nomm :=
  «row89/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row89/».row_at row89_checked gul t hx

/-- the formula of row 104: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula104 : Noun := (C (A 8) x52)

@[link_gen] theorem bell104_formula : (bellAt store table 104).fol = formula104 := by kernel_rfl

/-- The row of `row91/`. -/
noncomputable abbrev «row91/».row : Row := row91

theorem «row91/».row_at : table.get 91 = some «row91/».row := by kernel_rfl

/-- The nomm of `row91/`, as the dump has it. -/
noncomputable def «row91/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n235)

theorem «row91/».nomm_eq : nommOf store table «row91/».row.c = «row91/».nomm := by kernel_rfl

/-- **The first fact of `row91/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row91/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row91/».row.k x) :
    minkR lib gul t x (store.env «row91/».row.f) = nommG lib gul t x «row91/».nomm :=
  «row91/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row91/».row_at row91_checked gul t hx

/-- the formula of row 91: None -/
noncomputable def formula91 : Noun := Pill.by.put.loop

@[link_gen] theorem bell91_formula : (bellAt store table 91).fol = formula91 := by kernel_rfl

/-- the formula of row 106: s15/mor/$ -/
noncomputable def formula106 : Noun := Pill.mor.battery

@[link_gen] theorem bell106_formula : (bellAt store table 106).fol = formula106 := by kernel_rfl

/-- The row of `row98/`. -/
noncomputable abbrev «row98/».row : Row := row98

theorem «row98/».row_at : table.get 98 = some «row98/».row := by kernel_rfl

/-- The nomm of `row98/`, as the dump has it. -/
noncomputable def «row98/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n240)

theorem «row98/».nomm_eq : nommOf store table «row98/».row.c = «row98/».nomm := by kernel_rfl

/-- **The first fact of `row98/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row98/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row98/».row.k x) :
    minkR lib gul t x (store.env «row98/».row.f) = nommG lib gul t x «row98/».nomm :=
  «row98/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row98/».row_at row98_checked gul t hx

/-- the formula of row 98: None -/
noncomputable def formula98 : Noun := Pill.in.put.loop

@[link_gen] theorem bell98_formula : (bellAt store table 98).fol = formula98 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
