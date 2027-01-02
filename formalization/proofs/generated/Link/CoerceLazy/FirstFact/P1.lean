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

/-- The row of `s15/set/$/^0/$#5`. -/
noncomputable abbrev «s15/set/$/^0/$#5».row : Row := row8

theorem «s15/set/$/^0/$#5».row_at : table.get 8 = some «s15/set/$/^0/$#5».row := by kernel_rfl

/-- The nomm of `s15/set/$/^0/$#5`, as the dump has it. -/
noncomputable def «s15/set/$/^0/$#5».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x698) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 62).fol) (some (Prod.mk (bellAt store table 62) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))) (Nomm.n0 1)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2) (Nomm.n0 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/set/$/^0/$#5».nomm_eq : nommOf store table «s15/set/$/^0/$#5».row.c = «s15/set/$/^0/$#5».nomm := by kernel_rfl

/-- **The first fact of `s15/set/$/^0/$#5`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/set/$/^0/$#5».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/set/$/^0/$#5».row.k x) :
    minkR lib gul t x (store.env «s15/set/$/^0/$#5».row.f) = nommG lib gul t x «s15/set/$/^0/$#5».nomm :=
  «s15/set/$/^0/$#5».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/set/$/^0/$#5».row_at row8_checked gul t hx

/-- the formula of row 8: s15/set/$/^0/$#5 -/
noncomputable def formula8 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 62: None -/
noncomputable def formula62 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- The row of `s7/sure/$`. -/
noncomputable abbrev «s7/sure/$».row : Row := row9

theorem «s7/sure/$».row_at : table.get 9 = some «s7/sure/$».row := by kernel_rfl

/-- The nomm of `s7/sure/$`, as the dump has it. -/
noncomputable def «s7/sure/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x696))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh5d1359d739c3)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x699 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/sure/$».nomm_eq : nommOf store table «s7/sure/$».row.c = «s7/sure/$».nomm := by kernel_rfl

/-- **The first fact of `s7/sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/sure/$».row.k x) :
    minkR lib gul t x (store.env «s7/sure/$».row.f) = nommG lib gul t x «s7/sure/$».nomm :=
  «s7/sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/sure/$».row_at row9_checked gul t hx

/-- the formula of row 9: s7/sure/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s7/lazy-ent/$`. -/
noncomputable abbrev «s7/lazy-ent/$».row : Row := row10

theorem «s7/lazy-ent/$».row_at : table.get 10 = some «s7/lazy-ent/$».row := by kernel_rfl

/-- The nomm of `s7/lazy-ent/$`, as the dump has it. -/
noncomputable def «s7/lazy-ent/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1869576053))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 7) x697) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/lazy-ent/$».nomm_eq : nommOf store table «s7/lazy-ent/$».row.c = «s7/lazy-ent/$».nomm := by kernel_rfl

/-- **The first fact of `s7/lazy-ent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/lazy-ent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/lazy-ent/$».row.k x) :
    minkR lib gul t x (store.env «s7/lazy-ent/$».row.f) = nommG lib gul t x «s7/lazy-ent/$».nomm :=
  «s7/lazy-ent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/lazy-ent/$».row_at row10_checked gul t hx

/-- the formula of row 10: s7/lazy-ent/$ -/
noncomputable def formula10 : Noun := (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- The row of `s6/comp/$/add-ops/$`. -/
noncomputable abbrev «s6/comp/$/add-ops/$».row : Row := row11

theorem «s6/comp/$/add-ops/$».row_at : table.get 11 = some «s6/comp/$/add-ops/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/add-ops/$`, as the dump has it. -/
noncomputable def «s6/comp/$/add-ops/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n25)

theorem «s6/comp/$/add-ops/$».nomm_eq : nommOf store table «s6/comp/$/add-ops/$».row.c = «s6/comp/$/add-ops/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/add-ops/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/add-ops/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/add-ops/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/add-ops/$».row.f) = nommG lib gul t x «s6/comp/$/add-ops/$».nomm :=
  «s6/comp/$/add-ops/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/add-ops/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/comp/$/add-ops/$ -/
noncomputable def formula11 : Noun := Pill.comp.add_ops.battery

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := Pill.by.got.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- the formula of row 45: s15/weld/$ -/
noncomputable def formula45 : Noun := Pill.weld.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 63: None -/
noncomputable def formula63 : Noun := Pill.by.put.battery

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- The row of `s6/comp/$/flatten-need/$`. -/
noncomputable abbrev «s6/comp/$/flatten-need/$».row : Row := row12

theorem «s6/comp/$/flatten-need/$».row_at : table.get 12 = some «s6/comp/$/flatten-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/flatten-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/flatten-need/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n32)

theorem «s6/comp/$/flatten-need/$».nomm_eq : nommOf store table «s6/comp/$/flatten-need/$».row.c = «s6/comp/$/flatten-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/flatten-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/flatten-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/flatten-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/flatten-need/$».row.f) = nommG lib gul t x «s6/comp/$/flatten-need/$».nomm :=
  «s6/comp/$/flatten-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/flatten-need/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/comp/$/flatten-need/$ -/
noncomputable def formula12 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x702))))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s6/comp/$/lax-whole/$`. -/
noncomputable abbrev «s6/comp/$/lax-whole/$».row : Row := row13

theorem «s6/comp/$/lax-whole/$».row_at : table.get 13 = some «s6/comp/$/lax-whole/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-whole/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-whole/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n40 (Nomm.n0 0))

theorem «s6/comp/$/lax-whole/$».nomm_eq : nommOf store table «s6/comp/$/lax-whole/$».row.c = «s6/comp/$/lax-whole/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-whole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-whole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-whole/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-whole/$».row.f) = nommG lib gul t x «s6/comp/$/lax-whole/$».nomm :=
  «s6/comp/$/lax-whole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-whole/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/comp/$/lax-whole/$ -/
noncomputable def formula13 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x704))) (C (A 0) (A 0)))))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 64: s15/turn/$ -/
noncomputable def formula64 : Noun := Pill.turn.battery

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$/^0/$».row : Row := row14

theorem «s6/comp/$/kern-need/$/^0/$».row_at : table.get 14 = some «s6/comp/$/kern-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 122)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 126)) n58)

theorem «s6/comp/$/kern-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$/^0/$».row.c = «s6/comp/$/kern-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$/^0/$».nomm :=
  «s6/comp/$/kern-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$/^0/$».row_at row14_checked gul t hx

/-- the formula of row 14: s6/comp/$/kern-need/$/^0/$ -/
noncomputable def formula14 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x714)))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$».row : Row := row15

theorem «s6/comp/$/kern-need/$».row_at : table.get 15 = some «s6/comp/$/kern-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x714)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/kern-need/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$».row.c = «s6/comp/$/kern-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$».nomm :=
  «s6/comp/$/kern-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/comp/$/kern-need/$ -/
noncomputable def formula15 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x714)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

end Gen.CoerceLazy
end Link
end Formalization
