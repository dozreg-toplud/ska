import proofs.generated.Link.CompileNary.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s3/compiled-mono/$+ s3/compiled-nary/$+ s3/compile-nary/$+ s3/compile-nary/$/^0/$+ s3/compile-nary/$/^0/$/^0/$+ s3/compile-nary/$/^0/$/^1/$+ s6/compile-body/$+ s6/compile-body/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CompileNary

open Nock

open SkaModel

/-- The row of `row462/`. -/
noncomputable abbrev «row462/».row : Row := row462

theorem «row462/».row_at : table.get 462 = some «row462/».row := by kernel_rfl

/-- The nomm of `row462/`, as the dump has it. -/
noncomputable def «row462/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.any.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 574).fol) (some (Prod.mk (bellAt store table 574) (Prod.mk none Sock.dunno))))))

theorem «row462/».nomm_eq : nommOf store table «row462/».row.c = «row462/».nomm := by kernel_rfl

/-- **The first fact of `row462/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row462/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row462/».row.k x) :
    minkR lib gul t x (store.env «row462/».row.f) = nommG lib gul t x «row462/».nomm :=
  «row462/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row462/».row_at row462_checked gul t hx

/-- the formula of row 462: None -/
noncomputable def formula462 : Noun := Pill.by.any.battery

@[link_gen] theorem bell462_formula : (bellAt store table 462).fol = formula462 := by kernel_rfl

/-- the formula of row 574: None -/
noncomputable def formula574 : Noun := Pill.by.any.loop

@[link_gen] theorem bell574_formula : (bellAt store table 574).fol = formula574 := by kernel_rfl

/-- The row of `row494/`. -/
noncomputable abbrev «row494/».row : Row := row494

theorem «row494/».row_at : table.get 494 = some «row494/».row := by kernel_rfl

/-- The nomm of `row494/`, as the dump has it. -/
noncomputable def «row494/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 62) (Nomm.cons (Nomm.cons (Nomm.n0 248) (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 601).fol) (some (Prod.mk (bellAt store table 601) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 494).fol) (some (Prod.mk (bellAt store table 494) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 494).fol) (some (Prod.mk (bellAt store table 494) (Prod.mk none Sock.dunno))))))))

theorem «row494/».nomm_eq : nommOf store table «row494/».row.c = «row494/».nomm := by kernel_rfl

/-- **The first fact of `row494/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row494/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row494/».row.k x) :
    minkR lib gul t x (store.env «row494/».row.f) = nommG lib gul t x «row494/».nomm :=
  «row494/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row494/».row_at row494_checked gul t hx

/-- the formula of row 494: None -/
noncomputable def formula494 : Noun := Pill.by.run.loop

@[link_gen] theorem bell494_formula : (bellAt store table 494).fol = formula494 := by kernel_rfl

/-- the formula of row 601: None -/
noncomputable def formula601 : Noun := (C (A 8) (C (C (A 0) (A 60)) Pill.comp.hc5808a113229))

@[link_gen] theorem bell601_formula : (bellAt store table 601).fol = formula601 := by kernel_rfl

/-- The row of `row495/`. -/
noncomputable abbrev «row495/».row : Row := row495

theorem «row495/».row_at : table.get 495 = some «row495/».row := by kernel_rfl

/-- The nomm of `row495/`, as the dump has it. -/
noncomputable def «row495/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row495/».nomm_eq : nommOf store table «row495/».row.c = «row495/».nomm := by kernel_rfl

/-- **The first fact of `row495/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row495/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row495/».row.k x) :
    minkR lib gul t x (store.env «row495/».row.f) = nommG lib gul t x «row495/».nomm :=
  «row495/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row495/».row_at row495_checked gul t hx

/-- the formula of row 495: None -/
noncomputable def formula495 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell495_formula : (bellAt store table 495).fol = formula495 := by kernel_rfl

/-- The row of `row499/`. -/
noncomputable abbrev «row499/».row : Row := row499

theorem «row499/».row_at : table.get 499 = some «row499/».row := by kernel_rfl

/-- The nomm of `row499/`, as the dump has it. -/
noncomputable def «row499/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row499/».nomm_eq : nommOf store table «row499/».row.c = «row499/».nomm := by kernel_rfl

/-- **The first fact of `row499/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row499/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row499/».row.k x) :
    minkR lib gul t x (store.env «row499/».row.f) = nommG lib gul t x «row499/».nomm :=
  «row499/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row499/».row_at row499_checked gul t hx

/-- the formula of row 499: None -/
noncomputable def formula499 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell499_formula : (bellAt store table 499).fol = formula499 := by kernel_rfl

/-- The row of `row510/`. -/
noncomputable abbrev «row510/».row : Row := row510

theorem «row510/».row_at : table.get 510 = some «row510/».row := by kernel_rfl

/-- The nomm of `row510/`, as the dump has it. -/
noncomputable def «row510/».nomm : Nomm := (Nomm.n7 n258 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row510/».nomm_eq : nommOf store table «row510/».row.c = «row510/».nomm := by kernel_rfl

/-- **The first fact of `row510/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row510/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row510/».row.k x) :
    minkR lib gul t x (store.env «row510/».row.f) = nommG lib gul t x «row510/».nomm :=
  «row510/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row510/».row_at row510_checked gul t hx

/-- the formula of row 510: None -/
noncomputable def formula510 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x671) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell510_formula : (bellAt store table 510).fol = formula510 := by kernel_rfl

/-- the formula of row 511: s15/set/$/^0/$ -/
noncomputable def formula511 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x669 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell511_formula : (bellAt store table 511).fol = formula511 := by kernel_rfl

/-- the formula of row 615: s15/map/$/^0/$ -/
noncomputable def formula615 : Noun := (C (A 8) (C (C (A 8) x668) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell615_formula : (bellAt store table 615).fol = formula615 := by kernel_rfl

/-- the formula of row 616: None -/
noncomputable def formula616 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell616_formula : (bellAt store table 616).fol = formula616 := by kernel_rfl

/-- the formula of row 617: None -/
noncomputable def formula617 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell617_formula : (bellAt store table 617).fol = formula617 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
