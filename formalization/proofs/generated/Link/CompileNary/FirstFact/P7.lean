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

/-- The row of `row468/`. -/
noncomputable abbrev «row468/».row : Row := row468

theorem «row468/».row_at : table.get 468 = some «row468/».row := by kernel_rfl

/-- The nomm of `row468/`, as the dump has it. -/
noncomputable def «row468/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.any.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 585).fol) (some (Prod.mk (bellAt store table 585) (Prod.mk none Sock.dunno))))))

theorem «row468/».nomm_eq : nommOf store table «row468/».row.c = «row468/».nomm := by kernel_rfl

/-- **The first fact of `row468/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row468/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row468/».row.k x) :
    minkR lib gul t x (store.env «row468/».row.f) = nommG lib gul t x «row468/».nomm :=
  «row468/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row468/».row_at row468_checked gul t hx

/-- the formula of row 468: None -/
noncomputable def formula468 : Noun := Pill.by.any.battery

@[link_gen] theorem bell468_formula : (bellAt store table 468).fol = formula468 := by kernel_rfl

/-- the formula of row 585: None -/
noncomputable def formula585 : Noun := Pill.by.any.loop

@[link_gen] theorem bell585_formula : (bellAt store table 585).fol = formula585 := by kernel_rfl

/-- The row of `row495/`. -/
noncomputable abbrev «row495/».row : Row := row495

theorem «row495/».row_at : table.get 495 = some «row495/».row := by kernel_rfl

/-- The nomm of `row495/`, as the dump has it. -/
noncomputable def «row495/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 62) (Nomm.cons (Nomm.cons (Nomm.n0 248) (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 602).fol) (some (Prod.mk (bellAt store table 602) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 495).fol) (some (Prod.mk (bellAt store table 495) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 495).fol) (some (Prod.mk (bellAt store table 495) (Prod.mk none Sock.dunno))))))))

theorem «row495/».nomm_eq : nommOf store table «row495/».row.c = «row495/».nomm := by kernel_rfl

/-- **The first fact of `row495/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row495/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row495/».row.k x) :
    minkR lib gul t x (store.env «row495/».row.f) = nommG lib gul t x «row495/».nomm :=
  «row495/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row495/».row_at row495_checked gul t hx

/-- the formula of row 495: None -/
noncomputable def formula495 : Noun := Pill.by.run.loop

@[link_gen] theorem bell495_formula : (bellAt store table 495).fol = formula495 := by kernel_rfl

/-- the formula of row 602: None -/
noncomputable def formula602 : Noun := (C (A 8) (C (C (A 0) (A 60)) Pill.comp.hc5808a113229))

@[link_gen] theorem bell602_formula : (bellAt store table 602).fol = formula602 := by kernel_rfl

/-- The row of `row496/`. -/
noncomputable abbrev «row496/».row : Row := row496

theorem «row496/».row_at : table.get 496 = some «row496/».row := by kernel_rfl

/-- The nomm of `row496/`, as the dump has it. -/
noncomputable def «row496/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row496/».nomm_eq : nommOf store table «row496/».row.c = «row496/».nomm := by kernel_rfl

/-- **The first fact of `row496/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row496/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row496/».row.k x) :
    minkR lib gul t x (store.env «row496/».row.f) = nommG lib gul t x «row496/».nomm :=
  «row496/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row496/».row_at row496_checked gul t hx

/-- the formula of row 496: None -/
noncomputable def formula496 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell496_formula : (bellAt store table 496).fol = formula496 := by kernel_rfl

/-- The row of `row504/`. -/
noncomputable abbrev «row504/».row : Row := row504

theorem «row504/».row_at : table.get 504 = some «row504/».row := by kernel_rfl

/-- The nomm of `row504/`, as the dump has it. -/
noncomputable def «row504/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row504/».nomm_eq : nommOf store table «row504/».row.c = «row504/».nomm := by kernel_rfl

/-- **The first fact of `row504/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row504/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row504/».row.k x) :
    minkR lib gul t x (store.env «row504/».row.f) = nommG lib gul t x «row504/».nomm :=
  «row504/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row504/».row_at row504_checked gul t hx

/-- the formula of row 504: None -/
noncomputable def formula504 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell504_formula : (bellAt store table 504).fol = formula504 := by kernel_rfl

/-- The row of `row511/`. -/
noncomputable abbrev «row511/».row : Row := row511

theorem «row511/».row_at : table.get 511 = some «row511/».row := by kernel_rfl

/-- The nomm of `row511/`, as the dump has it. -/
noncomputable def «row511/».nomm : Nomm := (Nomm.n7 n258 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row511/».nomm_eq : nommOf store table «row511/».row.c = «row511/».nomm := by kernel_rfl

/-- **The first fact of `row511/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row511/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row511/».row.k x) :
    minkR lib gul t x (store.env «row511/».row.f) = nommG lib gul t x «row511/».nomm :=
  «row511/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row511/».row_at row511_checked gul t hx

/-- the formula of row 511: None -/
noncomputable def formula511 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x671) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell511_formula : (bellAt store table 511).fol = formula511 := by kernel_rfl

/-- the formula of row 512: s15/set/$/^0/$ -/
noncomputable def formula512 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x669 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell512_formula : (bellAt store table 512).fol = formula512 := by kernel_rfl

/-- the formula of row 616: s15/map/$/^0/$ -/
noncomputable def formula616 : Noun := (C (A 8) (C (C (A 8) x668) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell616_formula : (bellAt store table 616).fol = formula616 := by kernel_rfl

/-- the formula of row 617: None -/
noncomputable def formula617 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell617_formula : (bellAt store table 617).fol = formula617 := by kernel_rfl

/-- the formula of row 618: None -/
noncomputable def formula618 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell618_formula : (bellAt store table 618).fol = formula618 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
