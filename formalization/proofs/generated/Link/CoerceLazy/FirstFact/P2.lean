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

/-- The row of `s6/comp/$/uses-up/$`. -/
noncomputable abbrev «s6/comp/$/uses-up/$».row : Row := row16

theorem «s6/comp/$/uses-up/$».row_at : table.get 16 = some «s6/comp/$/uses-up/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/uses-up/$`, as the dump has it. -/
noncomputable def «s6/comp/$/uses-up/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 222)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) none)))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 223)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) none)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 26)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) none)))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) none)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (store.env 2370)))))) (Nomm.n1 (A 1))))

theorem «s6/comp/$/uses-up/$».nomm_eq : nommOf store table «s6/comp/$/uses-up/$».row.c = «s6/comp/$/uses-up/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/uses-up/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/uses-up/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/uses-up/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/uses-up/$».row.f) = nommG lib gul t x «s6/comp/$/uses-up/$».nomm :=
  «s6/comp/$/uses-up/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/uses-up/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/comp/$/uses-up/$ -/
noncomputable def formula16 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 6) x654) (C (A 1) (A 1))))))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/looks/$`. -/
noncomputable abbrev «s6/looks/$».row : Row := row17

theorem «s6/looks/$».row_at : table.get 17 = some «s6/looks/$».row := by kernel_rfl

/-- The nomm of `s6/looks/$`, as the dump has it. -/
noncomputable def «s6/looks/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sort.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953656691) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) none)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 62).fol) (some (Prod.mk (bellAt store table 62) none)))))

theorem «s6/looks/$».nomm_eq : nommOf store table «s6/looks/$».row.c = «s6/looks/$».nomm := by kernel_rfl

/-- **The first fact of `s6/looks/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/looks/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/looks/$».row.k x) :
    minkR lib gul t x (store.env «s6/looks/$».row.f) = nommG lib gul t x «s6/looks/$».nomm :=
  «s6/looks/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/looks/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/looks/$ -/
noncomputable def formula17 : Noun := (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x655))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 62: s15/sort/$ -/
noncomputable def formula62 : Noun := Pill.sort.battery

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- the formula of row 63: s15/by/tap -/
noncomputable def formula63 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$/^0/$».row : Row := row18

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at : table.get 18 = some «s6/comp/$/sure-require-look/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) n71 n88)

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/comp/$/sure-require-look/$/^0/$/^0/$ -/
noncomputable def formula18 : Noun := (C (A 6) x665)

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 64: s16/mas/$ -/
noncomputable def formula64 : Noun := Pill.mas.battery

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- the formula of row 65: s16/cap/$ -/
noncomputable def formula65 : Noun := Pill.cap.battery

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$».row : Row := row19

theorem «s6/comp/$/sure-require-look/$/^0/$».row_at : table.get 19 = some «s6/comp/$/sure-require-look/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 52) (Nomm.n0 53)) (Nomm.n0 126)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x665)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) none))))))))

theorem «s6/comp/$/sure-require-look/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/comp/$/sure-require-look/$/^0/$ -/
noncomputable def formula19 : Noun := (C (A 7) x666)

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$».row : Row := row20

theorem «s6/comp/$/sure-require-look/$».row_at : table.get 20 = some «s6/comp/$/sure-require-look/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n100)

theorem «s6/comp/$/sure-require-look/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$».row.c = «s6/comp/$/sure-require-look/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$».nomm :=
  «s6/comp/$/sure-require-look/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/sure-require-look/$ -/
noncomputable def formula20 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.h700d8ac5cc8b)))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 38: None -/
noncomputable def formula38 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 66: s15/roll/$ -/
noncomputable def formula66 : Noun := Pill.roll.battery

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- The row of `s6/comp/$/soft-rel/$`. -/
noncomputable abbrev «s6/comp/$/soft-rel/$».row : Row := row21

theorem «s6/comp/$/soft-rel/$».row_at : table.get 21 = some «s6/comp/$/soft-rel/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-rel/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-rel/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (C (A 0) (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x630))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x630))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.n0 61)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (C (A 0) (A 1))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 248) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 67).fol) (some (Prod.mk (bellAt store table 67) none))))) (Nomm.n1 (A 1))))) (Nomm.cons (Nomm.n0 56) (Nomm.n0 5)))))

theorem «s6/comp/$/soft-rel/$».nomm_eq : nommOf store table «s6/comp/$/soft-rel/$».row.c = «s6/comp/$/soft-rel/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-rel/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-rel/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-rel/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-rel/$».row.f) = nommG lib gul t x «s6/comp/$/soft-rel/$».nomm :=
  «s6/comp/$/soft-rel/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-rel/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/comp/$/soft-rel/$ -/
noncomputable def formula21 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x667) (C (C (A 0) (A 56)) (C (A 0) (A 5)))))))))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 67: s16/peg/$ -/
noncomputable def formula67 : Noun := Pill.peg.battery

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- The row of `s6/comp/$/soft-sane/$`. -/
noncomputable abbrev «s6/comp/$/soft-sane/$».row : Row := row22

theorem «s6/comp/$/soft-sane/$».row_at : table.get 22 = some «s6/comp/$/soft-sane/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-sane/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-sane/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x632))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 64510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 59).fol) (some (Prod.mk (bellAt store table 59) none)))))) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) none)))))

theorem «s6/comp/$/soft-sane/$».nomm_eq : nommOf store table «s6/comp/$/soft-sane/$».row.c = «s6/comp/$/soft-sane/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-sane/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-sane/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-sane/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-sane/$».row.f) = nommG lib gul t x «s6/comp/$/soft-sane/$».nomm :=
  «s6/comp/$/soft-sane/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-sane/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/soft-sane/$ -/
noncomputable def formula22 : Noun := (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s6/comp/$/soft-ask/$`. -/
noncomputable abbrev «s6/comp/$/soft-ask/$».row : Row := row23

theorem «s6/comp/$/soft-ask/$».row_at : table.get 23 = some «s6/comp/$/soft-ask/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-ask/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-ask/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n106)

theorem «s6/comp/$/soft-ask/$».nomm_eq : nommOf store table «s6/comp/$/soft-ask/$».row.c = «s6/comp/$/soft-ask/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-ask/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-ask/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-ask/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-ask/$».row.f) = nommG lib gul t x «s6/comp/$/soft-ask/$».nomm :=
  «s6/comp/$/soft-ask/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-ask/$».row_at row23_checked gul t hx

/-- the formula of row 23: s6/comp/$/soft-ask/$ -/
noncomputable def formula23 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x669))))))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 68: None -/
noncomputable def formula68 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
