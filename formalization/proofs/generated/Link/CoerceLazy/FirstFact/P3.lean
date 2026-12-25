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

/-- The row of `s6/axe-in-less-cape/$/^0/$`. -/
noncomputable abbrev «s6/axe-in-less-cape/$/^0/$».row : Row := row24

theorem «s6/axe-in-less-cape/$/^0/$».row_at : table.get 24 = some «s6/axe-in-less-cape/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/axe-in-less-cape/$/^0/$`, as the dump has it. -/
noncomputable def «s6/axe-in-less-cape/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) (Nomm.n1 (A 0)) n114)

theorem «s6/axe-in-less-cape/$/^0/$».nomm_eq : nommOf store table «s6/axe-in-less-cape/$/^0/$».row.c = «s6/axe-in-less-cape/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/axe-in-less-cape/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/axe-in-less-cape/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/axe-in-less-cape/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/axe-in-less-cape/$/^0/$».row.f) = nommG lib gul t x «s6/axe-in-less-cape/$/^0/$».nomm :=
  «s6/axe-in-less-cape/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/axe-in-less-cape/$/^0/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/axe-in-less-cape/$/^0/$ -/
noncomputable def formula24 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh25f5ec000d44 (C (C (A 1) (A 1)) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x660))))))))))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/axe-in-less-cape/$`. -/
noncomputable abbrev «s6/axe-in-less-cape/$».row : Row := row25

theorem «s6/axe-in-less-cape/$».row_at : table.get 25 = some «s6/axe-in-less-cape/$».row := by kernel_rfl

/-- The nomm of `s6/axe-in-less-cape/$`, as the dump has it. -/
noncomputable def «s6/axe-in-less-cape/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nh25f5ec000d44 (C (C (A 1) (A 1)) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x660))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))))

theorem «s6/axe-in-less-cape/$».nomm_eq : nommOf store table «s6/axe-in-less-cape/$».row.c = «s6/axe-in-less-cape/$».nomm := by kernel_rfl

/-- **The first fact of `s6/axe-in-less-cape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/axe-in-less-cape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/axe-in-less-cape/$».row.k x) :
    minkR lib gul t x (store.env «s6/axe-in-less-cape/$».row.f) = nommG lib gul t x «s6/axe-in-less-cape/$».nomm :=
  «s6/axe-in-less-cape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/axe-in-less-cape/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/axe-in-less-cape/$ -/
noncomputable def formula25 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x661))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s6/axe-in-need/$/^0/$`. -/
noncomputable abbrev «s6/axe-in-need/$/^0/$».row : Row := row26

theorem «s6/axe-in-need/$/^0/$».row_at : table.get 26 = some «s6/axe-in-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/axe-in-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/axe-in-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) (Nomm.n1 (A 0)) n121)

theorem «s6/axe-in-need/$/^0/$».nomm_eq : nommOf store table «s6/axe-in-need/$/^0/$».row.c = «s6/axe-in-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/axe-in-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/axe-in-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/axe-in-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/axe-in-need/$/^0/$».row.f) = nommG lib gul t x «s6/axe-in-need/$/^0/$».nomm :=
  «s6/axe-in-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/axe-in-need/$/^0/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/axe-in-need/$/^0/$ -/
noncomputable def formula26 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x664)))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s6/axe-in-need/$`. -/
noncomputable abbrev «s6/axe-in-need/$».row : Row := row27

theorem «s6/axe-in-need/$».row_at : table.get 27 = some «s6/axe-in-need/$».row := by kernel_rfl

/-- The nomm of `s6/axe-in-need/$`, as the dump has it. -/
noncomputable def «s6/axe-in-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x664)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))))

theorem «s6/axe-in-need/$».nomm_eq : nommOf store table «s6/axe-in-need/$».row.c = «s6/axe-in-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/axe-in-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/axe-in-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/axe-in-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/axe-in-need/$».row.f) = nommG lib gul t x «s6/axe-in-need/$».nomm :=
  «s6/axe-in-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/axe-in-need/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/axe-in-need/$ -/
noncomputable def formula27 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x664)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/comp/$/lax-open/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lax-open/$/^0/$/^0/$».row : Row := row28

theorem «s6/comp/$/lax-open/$/^0/$/^0/$».row_at : table.get 28 = some «s6/comp/$/lax-open/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-open/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-open/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 n125 (Nomm.cons (Nomm.n0 58) (Nomm.n0 59)) n138)

theorem «s6/comp/$/lax-open/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lax-open/$/^0/$/^0/$».row.c = «s6/comp/$/lax-open/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-open/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-open/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-open/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-open/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lax-open/$/^0/$/^0/$».nomm :=
  «s6/comp/$/lax-open/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-open/$/^0/$/^0/$».row_at row28_checked gul t hx

/-- the formula of row 28: s6/comp/$/lax-open/$/^0/$/^0/$ -/
noncomputable def formula28 : Noun := (C (A 6) x669)

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 69: s16/lte/$ -/
noncomputable def formula69 : Noun := Pill.lte.battery

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `s6/comp/$/lax-open/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lax-open/$/^0/$».row : Row := row29

theorem «s6/comp/$/lax-open/$/^0/$».row_at : table.get 29 = some «s6/comp/$/lax-open/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-open/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-open/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x669)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/lax-open/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lax-open/$/^0/$».row.c = «s6/comp/$/lax-open/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-open/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-open/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-open/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-open/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lax-open/$/^0/$».nomm :=
  «s6/comp/$/lax-open/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-open/$/^0/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/comp/$/lax-open/$/^0/$ -/
noncomputable def formula29 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x669)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s6/comp/$/lax-open/$`. -/
noncomputable abbrev «s6/comp/$/lax-open/$».row : Row := row30

theorem «s6/comp/$/lax-open/$».row_at : table.get 30 = some «s6/comp/$/lax-open/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-open/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-open/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n144)

theorem «s6/comp/$/lax-open/$».nomm_eq : nommOf store table «s6/comp/$/lax-open/$».row.c = «s6/comp/$/lax-open/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-open/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-open/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-open/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-open/$».row.f) = nommG lib gul t x «s6/comp/$/lax-open/$».nomm :=
  «s6/comp/$/lax-open/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-open/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/lax-open/$ -/
noncomputable def formula30 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) x670))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 70: s15/roll/$ -/
noncomputable def formula70 : Noun := Pill.roll.battery

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-sure/$/^0/$».row : Row := row31

theorem «s6/comp/$/coerce-sure/$/^0/$».row_at : table.get 31 = some «s6/comp/$/coerce-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x661))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 2039)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 58)))) x664)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 508)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 71).fol) (some (Prod.mk (bellAt store table 71) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/coerce-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-sure/$/^0/$».row.c = «s6/comp/$/coerce-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-sure/$/^0/$».nomm :=
  «s6/comp/$/coerce-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-sure/$/^0/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/coerce-sure/$/^0/$ -/
noncomputable def formula31 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 1535) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 2039)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 13)) x671)))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 71: None -/
noncomputable def formula71 : Noun := Pill.in.put.battery

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
