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

/-- The row of `row400/`. -/
noncomputable abbrev «row400/».row : Row := row400

theorem «row400/».row_at : table.get 400 = some «row400/».row := by kernel_rfl

/-- The nomm of `row400/`, as the dump has it. -/
noncomputable def «row400/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row400/».nomm_eq : nommOf store table «row400/».row.c = «row400/».nomm := by kernel_rfl

/-- **The first fact of `row400/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row400/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row400/».row.k x) :
    minkR lib gul t x (store.env «row400/».row.f) = nommG lib gul t x «row400/».nomm :=
  «row400/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row400/».row_at row400_checked gul t hx

/-- the formula of row 400: None -/
noncomputable def formula400 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell400_formula : (bellAt store table 400).fol = formula400 := by kernel_rfl

/-- The row of `row401/`. -/
noncomputable abbrev «row401/».row : Row := row401

theorem «row401/».row_at : table.get 401 = some «row401/».row := by kernel_rfl

/-- The nomm of `row401/`, as the dump has it. -/
noncomputable def «row401/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 538).fol) (some (Prod.mk (bellAt store table 538) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 401).fol) (some (Prod.mk (bellAt store table 401) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 401).fol) (some (Prod.mk (bellAt store table 401) (Prod.mk none Sock.dunno))))))

theorem «row401/».nomm_eq : nommOf store table «row401/».row.c = «row401/».nomm := by kernel_rfl

/-- **The first fact of `row401/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row401/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row401/».row.k x) :
    minkR lib gul t x (store.env «row401/».row.f) = nommG lib gul t x «row401/».nomm :=
  «row401/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row401/».row_at row401_checked gul t hx

/-- the formula of row 401: None -/
noncomputable def formula401 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell401_formula : (bellAt store table 401).fol = formula401 := by kernel_rfl

/-- the formula of row 538: None -/
noncomputable def formula538 : Noun := (C (A 7) x134)

@[link_gen] theorem bell538_formula : (bellAt store table 538).fol = formula538 := by kernel_rfl

/-- The row of `row402/`. -/
noncomputable abbrev «row402/».row : Row := row402

theorem «row402/».row_at : table.get 402 = some «row402/».row := by kernel_rfl

/-- The nomm of `row402/`, as the dump has it. -/
noncomputable def «row402/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4072) (Nomm.n0 4076)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 402).fol) (some (Prod.mk (bellAt store table 402) (Prod.mk none Sock.dunno))))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 402).fol) (some (Prod.mk (bellAt store table 402) (Prod.mk none Sock.dunno))))) (Nomm.n0 507)))))

theorem «row402/».nomm_eq : nommOf store table «row402/».row.c = «row402/».nomm := by kernel_rfl

/-- **The first fact of `row402/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row402/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row402/».row.k x) :
    minkR lib gul t x (store.env «row402/».row.f) = nommG lib gul t x «row402/».nomm :=
  «row402/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row402/».row_at row402_checked gul t hx

/-- The row of `row403/`. -/
noncomputable abbrev «row403/».row : Row := row403

theorem «row403/».row_at : table.get 403 = some «row403/».row := by kernel_rfl

/-- The nomm of `row403/`, as the dump has it. -/
noncomputable def «row403/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 237).fol) (some (Prod.mk (bellAt store table 237) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 237).fol) (some (Prod.mk (bellAt store table 237) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row403/».nomm_eq : nommOf store table «row403/».row.c = «row403/».nomm := by kernel_rfl

/-- **The first fact of `row403/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row403/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row403/».row.k x) :
    minkR lib gul t x (store.env «row403/».row.f) = nommG lib gul t x «row403/».nomm :=
  «row403/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row403/».row_at row403_checked gul t hx

/-- the formula of row 237: s10/ca/all/$ -/
noncomputable def formula237 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell237_formula : (bellAt store table 237).fol = formula237 := by kernel_rfl

/-- the formula of row 403: None -/
noncomputable def formula403 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell403_formula : (bellAt store table 403).fol = formula403 := by kernel_rfl

/-- The row of `row404/`. -/
noncomputable abbrev «row404/».row : Row := row404

theorem «row404/».row_at : table.get 404 = some «row404/».row := by kernel_rfl

/-- The nomm of `row404/`, as the dump has it. -/
noncomputable def «row404/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 539).fol) (some (Prod.mk (bellAt store table 539) (Prod.mk none Sock.dunno)))))))

theorem «row404/».nomm_eq : nommOf store table «row404/».row.c = «row404/».nomm := by kernel_rfl

/-- **The first fact of `row404/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row404/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row404/».row.k x) :
    minkR lib gul t x (store.env «row404/».row.f) = nommG lib gul t x «row404/».nomm :=
  «row404/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row404/».row_at row404_checked gul t hx

/-- the formula of row 404: None -/
noncomputable def formula404 : Noun := Pill.in.has.gate

@[link_gen] theorem bell404_formula : (bellAt store table 404).fol = formula404 := by kernel_rfl

/-- the formula of row 539: None -/
noncomputable def formula539 : Noun := Pill.in.has.loop

@[link_gen] theorem bell539_formula : (bellAt store table 539).fol = formula539 := by kernel_rfl

/-- The row of `row426/`. -/
noncomputable abbrev «row426/».row : Row := row426

theorem «row426/».row_at : table.get 426 = some «row426/».row := by kernel_rfl

/-- The nomm of `row426/`, as the dump has it. -/
noncomputable def «row426/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0)))))))))))))))))))))

theorem «row426/».nomm_eq : nommOf store table «row426/».row.c = «row426/».nomm := by kernel_rfl

/-- **The first fact of `row426/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row426/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row426/».row.k x) :
    minkR lib gul t x (store.env «row426/».row.f) = nommG lib gul t x «row426/».nomm :=
  «row426/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row426/».row_at row426_checked gul t hx

/-- the formula of row 426: None -/
noncomputable def formula426 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell426_formula : (bellAt store table 426).fol = formula426 := by kernel_rfl

/-- The row of `row429/`. -/
noncomputable abbrev «row429/».row : Row := row429

theorem «row429/».row_at : table.get 429 = some «row429/».row := by kernel_rfl

/-- The nomm of `row429/`, as the dump has it. -/
noncomputable def «row429/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row429/».nomm_eq : nommOf store table «row429/».row.c = «row429/».nomm := by kernel_rfl

/-- **The first fact of `row429/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row429/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row429/».row.k x) :
    minkR lib gul t x (store.env «row429/».row.f) = nommG lib gul t x «row429/».nomm :=
  «row429/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row429/».row_at row429_checked gul t hx

/-- the formula of row 429: None -/
noncomputable def formula429 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell429_formula : (bellAt store table 429).fol = formula429 := by kernel_rfl

/-- The row of `row434/`. -/
noncomputable abbrev «row434/».row : Row := row434

theorem «row434/».row_at : table.get 434 = some «row434/».row := by kernel_rfl

/-- The nomm of `row434/`, as the dump has it. -/
noncomputable def «row434/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n236)

theorem «row434/».nomm_eq : nommOf store table «row434/».row.c = «row434/».nomm := by kernel_rfl

/-- **The first fact of `row434/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row434/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row434/».row.k x) :
    minkR lib gul t x (store.env «row434/».row.f) = nommG lib gul t x «row434/».nomm :=
  «row434/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row434/».row_at row434_checked gul t hx

/-- the formula of row 258: s16/dec/$ -/
noncomputable def formula258 : Noun := Pill.dec.battery

@[link_gen] theorem bell258_formula : (bellAt store table 258).fol = formula258 := by kernel_rfl

/-- the formula of row 268: s6/sound-far/$ -/
noncomputable def formula268 : Noun := (C (A 6) x665)

@[link_gen] theorem bell268_formula : (bellAt store table 268).fol = formula268 := by kernel_rfl

/-- the formula of row 434: None -/
noncomputable def formula434 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x664))))

@[link_gen] theorem bell434_formula : (bellAt store table 434).fol = formula434 := by kernel_rfl

/-- the formula of row 555: s6/need-ord-edit/$ -/
noncomputable def formula555 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x180))

@[link_gen] theorem bell555_formula : (bellAt store table 555).fol = formula555 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
