import proofs.generated.Link.Workers.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s3/compiled-mono/$+ s3/compiled-nary/$+ s3/workers/$+ s3/workers/$/^0/$+ s3/workers/$/^0/$/^0/$+ s3/workers/$/^0/$/^1/$+ s6/compile-body/$+ s6/compile-body/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Workers

open Nock

open SkaModel

/-- The row of `row471/`. -/
noncomputable abbrev «row471/».row : Row := row471

theorem «row471/».row_at : table.get 471 = some «row471/».row := by kernel_rfl

/-- The nomm of `row471/`, as the dump has it. -/
noncomputable def «row471/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.any.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 587).fol) (some (Prod.mk (bellAt store table 587) (Prod.mk none Sock.dunno))))))

theorem «row471/».nomm_eq : nommOf store table «row471/».row.c = «row471/».nomm := by kernel_rfl

/-- **The first fact of `row471/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row471/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row471/».row.k x) :
    minkR lib gul t x (store.env «row471/».row.f) = nommG lib gul t x «row471/».nomm :=
  «row471/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row471/».row_at row471_checked gul t hx

/-- the formula of row 471: None -/
noncomputable def formula471 : Noun := Pill.by.any.battery

@[link_gen] theorem bell471_formula : (bellAt store table 471).fol = formula471 := by kernel_rfl

/-- the formula of row 587: None -/
noncomputable def formula587 : Noun := Pill.by.any.loop

@[link_gen] theorem bell587_formula : (bellAt store table 587).fol = formula587 := by kernel_rfl

/-- The row of `row494/`. -/
noncomputable abbrev «row494/».row : Row := row494

theorem «row494/».row_at : table.get 494 = some «row494/».row := by kernel_rfl

/-- The nomm of `row494/`, as the dump has it. -/
noncomputable def «row494/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row494/».nomm_eq : nommOf store table «row494/».row.c = «row494/».nomm := by kernel_rfl

/-- **The first fact of `row494/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row494/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row494/».row.k x) :
    minkR lib gul t x (store.env «row494/».row.f) = nommG lib gul t x «row494/».nomm :=
  «row494/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row494/».row_at row494_checked gul t hx

/-- the formula of row 494: None -/
noncomputable def formula494 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell494_formula : (bellAt store table 494).fol = formula494 := by kernel_rfl

/-- The row of `row495/`. -/
noncomputable abbrev «row495/».row : Row := row495

theorem «row495/».row_at : table.get 495 = some «row495/».row := by kernel_rfl

/-- The nomm of `row495/`, as the dump has it. -/
noncomputable def «row495/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 62) (Nomm.cons (Nomm.cons (Nomm.n0 248) (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 601).fol) (some (Prod.mk (bellAt store table 601) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 495).fol) (some (Prod.mk (bellAt store table 495) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 495).fol) (some (Prod.mk (bellAt store table 495) (Prod.mk none Sock.dunno))))))))

theorem «row495/».nomm_eq : nommOf store table «row495/».row.c = «row495/».nomm := by kernel_rfl

/-- **The first fact of `row495/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row495/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row495/».row.k x) :
    minkR lib gul t x (store.env «row495/».row.f) = nommG lib gul t x «row495/».nomm :=
  «row495/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row495/».row_at row495_checked gul t hx

/-- the formula of row 495: None -/
noncomputable def formula495 : Noun := Pill.by.run.loop

@[link_gen] theorem bell495_formula : (bellAt store table 495).fol = formula495 := by kernel_rfl

/-- the formula of row 601: None -/
noncomputable def formula601 : Noun := (C (A 8) (C (C (A 0) (A 60)) Pill.comp.hc5808a113229))

@[link_gen] theorem bell601_formula : (bellAt store table 601).fol = formula601 := by kernel_rfl

/-- The row of `row497/`. -/
noncomputable abbrev «row497/».row : Row := row497

theorem «row497/».row_at : table.get 497 = some «row497/».row := by kernel_rfl

/-- The nomm of `row497/`, as the dump has it. -/
noncomputable def «row497/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row497/».nomm_eq : nommOf store table «row497/».row.c = «row497/».nomm := by kernel_rfl

/-- **The first fact of `row497/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row497/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row497/».row.k x) :
    minkR lib gul t x (store.env «row497/».row.f) = nommG lib gul t x «row497/».nomm :=
  «row497/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row497/».row_at row497_checked gul t hx

/-- the formula of row 497: None -/
noncomputable def formula497 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell497_formula : (bellAt store table 497).fol = formula497 := by kernel_rfl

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

end Gen.Workers
end Link
end Formalization
