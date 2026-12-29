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

/-- The row of `row399/`. -/
noncomputable abbrev «row399/».row : Row := row399

theorem «row399/».row_at : table.get 399 = some «row399/».row := by kernel_rfl

/-- The nomm of `row399/`, as the dump has it. -/
noncomputable def «row399/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 536).fol) (some (Prod.mk (bellAt store table 536) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 399).fol) (some (Prod.mk (bellAt store table 399) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 399).fol) (some (Prod.mk (bellAt store table 399) (Prod.mk none Sock.dunno))))))

theorem «row399/».nomm_eq : nommOf store table «row399/».row.c = «row399/».nomm := by kernel_rfl

/-- **The first fact of `row399/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row399/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row399/».row.k x) :
    minkR lib gul t x (store.env «row399/».row.f) = nommG lib gul t x «row399/».nomm :=
  «row399/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row399/».row_at row399_checked gul t hx

/-- the formula of row 399: None -/
noncomputable def formula399 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell399_formula : (bellAt store table 399).fol = formula399 := by kernel_rfl

/-- the formula of row 536: s6/comp/$/to-straight/$/^3/$/^0/$ -/
noncomputable def formula536 : Noun := (C (A 6) x128)

@[link_gen] theorem bell536_formula : (bellAt store table 536).fol = formula536 := by kernel_rfl

/-- The row of `row401/`. -/
noncomputable abbrev «row401/».row : Row := row401

theorem «row401/».row_at : table.get 401 = some «row401/».row := by kernel_rfl

/-- The nomm of `row401/`, as the dump has it. -/
noncomputable def «row401/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row401/».nomm_eq : nommOf store table «row401/».row.c = «row401/».nomm := by kernel_rfl

/-- **The first fact of `row401/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row401/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row401/».row.k x) :
    minkR lib gul t x (store.env «row401/».row.f) = nommG lib gul t x «row401/».nomm :=
  «row401/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row401/».row_at row401_checked gul t hx

/-- the formula of row 401: None -/
noncomputable def formula401 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell401_formula : (bellAt store table 401).fol = formula401 := by kernel_rfl

/-- The row of `row402/`. -/
noncomputable abbrev «row402/».row : Row := row402

theorem «row402/».row_at : table.get 402 = some «row402/».row := by kernel_rfl

/-- The nomm of `row402/`, as the dump has it. -/
noncomputable def «row402/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4072) (Nomm.n0 4076)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 402).fol) (some (Prod.mk (bellAt store table 402) (Prod.mk none Sock.dunno))))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 402).fol) (some (Prod.mk (bellAt store table 402) (Prod.mk none Sock.dunno))))) (Nomm.n0 507)))))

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

/-- The row of `row407/`. -/
noncomputable abbrev «row407/».row : Row := row407

theorem «row407/».row_at : table.get 407 = some «row407/».row := by kernel_rfl

/-- The nomm of `row407/`, as the dump has it. -/
noncomputable def «row407/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 539).fol) (some (Prod.mk (bellAt store table 539) (Prod.mk none Sock.dunno)))))))

theorem «row407/».nomm_eq : nommOf store table «row407/».row.c = «row407/».nomm := by kernel_rfl

/-- **The first fact of `row407/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row407/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row407/».row.k x) :
    minkR lib gul t x (store.env «row407/».row.f) = nommG lib gul t x «row407/».nomm :=
  «row407/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row407/».row_at row407_checked gul t hx

/-- the formula of row 407: None -/
noncomputable def formula407 : Noun := Pill.in.has.gate

@[link_gen] theorem bell407_formula : (bellAt store table 407).fol = formula407 := by kernel_rfl

/-- the formula of row 539: None -/
noncomputable def formula539 : Noun := Pill.in.has.loop

@[link_gen] theorem bell539_formula : (bellAt store table 539).fol = formula539 := by kernel_rfl

/-- The row of `row425/`. -/
noncomputable abbrev «row425/».row : Row := row425

theorem «row425/».row_at : table.get 425 = some «row425/».row := by kernel_rfl

/-- The nomm of `row425/`, as the dump has it. -/
noncomputable def «row425/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0)))))))))))))))))))))

theorem «row425/».nomm_eq : nommOf store table «row425/».row.c = «row425/».nomm := by kernel_rfl

/-- **The first fact of `row425/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row425/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row425/».row.k x) :
    minkR lib gul t x (store.env «row425/».row.f) = nommG lib gul t x «row425/».nomm :=
  «row425/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row425/».row_at row425_checked gul t hx

/-- the formula of row 425: None -/
noncomputable def formula425 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell425_formula : (bellAt store table 425).fol = formula425 := by kernel_rfl

/-- The row of `row428/`. -/
noncomputable abbrev «row428/».row : Row := row428

theorem «row428/».row_at : table.get 428 = some «row428/».row := by kernel_rfl

/-- The nomm of `row428/`, as the dump has it. -/
noncomputable def «row428/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row428/».nomm_eq : nommOf store table «row428/».row.c = «row428/».nomm := by kernel_rfl

/-- **The first fact of `row428/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row428/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row428/».row.k x) :
    minkR lib gul t x (store.env «row428/».row.f) = nommG lib gul t x «row428/».nomm :=
  «row428/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row428/».row_at row428_checked gul t hx

/-- the formula of row 428: None -/
noncomputable def formula428 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell428_formula : (bellAt store table 428).fol = formula428 := by kernel_rfl

/-- The row of `row433/`. -/
noncomputable abbrev «row433/».row : Row := row433

theorem «row433/».row_at : table.get 433 = some «row433/».row := by kernel_rfl

/-- The nomm of `row433/`, as the dump has it. -/
noncomputable def «row433/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n228)

theorem «row433/».nomm_eq : nommOf store table «row433/».row.c = «row433/».nomm := by kernel_rfl

/-- **The first fact of `row433/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row433/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row433/».row.k x) :
    minkR lib gul t x (store.env «row433/».row.f) = nommG lib gul t x «row433/».nomm :=
  «row433/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row433/».row_at row433_checked gul t hx

/-- the formula of row 259: s16/dec/$ -/
noncomputable def formula259 : Noun := Pill.dec.battery

@[link_gen] theorem bell259_formula : (bellAt store table 259).fol = formula259 := by kernel_rfl

/-- the formula of row 272: s6/sound-far/$ -/
noncomputable def formula272 : Noun := (C (A 6) x657)

@[link_gen] theorem bell272_formula : (bellAt store table 272).fol = formula272 := by kernel_rfl

/-- the formula of row 433: None -/
noncomputable def formula433 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x656))))

@[link_gen] theorem bell433_formula : (bellAt store table 433).fol = formula433 := by kernel_rfl

/-- the formula of row 554: s6/need-ord-edit/$ -/
noncomputable def formula554 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x179))

@[link_gen] theorem bell554_formula : (bellAt store table 554).fol = formula554 := by kernel_rfl

end Gen.Workers
end Link
end Formalization
