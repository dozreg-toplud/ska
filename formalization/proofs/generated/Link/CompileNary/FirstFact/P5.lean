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

/-- The row of `row405/`. -/
noncomputable abbrev «row405/».row : Row := row405

theorem «row405/».row_at : table.get 405 = some «row405/».row := by kernel_rfl

/-- The nomm of `row405/`, as the dump has it. -/
noncomputable def «row405/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 540).fol) (some (Prod.mk (bellAt store table 540) (Prod.mk none Sock.dunno)))))))

theorem «row405/».nomm_eq : nommOf store table «row405/».row.c = «row405/».nomm := by kernel_rfl

/-- **The first fact of `row405/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row405/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row405/».row.k x) :
    minkR lib gul t x (store.env «row405/».row.f) = nommG lib gul t x «row405/».nomm :=
  «row405/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row405/».row_at row405_checked gul t hx

/-- the formula of row 405: None -/
noncomputable def formula405 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell405_formula : (bellAt store table 405).fol = formula405 := by kernel_rfl

/-- the formula of row 540: s15/by/apt -/
noncomputable def formula540 : Noun := Pill.by.apt.arm

@[link_gen] theorem bell540_formula : (bellAt store table 540).fol = formula540 := by kernel_rfl

/-- The row of `row406/`. -/
noncomputable abbrev «row406/».row : Row := row406

theorem «row406/».row_at : table.get 406 = some «row406/».row := by kernel_rfl

/-- The nomm of `row406/`, as the dump has it. -/
noncomputable def «row406/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row406/».nomm_eq : nommOf store table «row406/».row.c = «row406/».nomm := by kernel_rfl

/-- **The first fact of `row406/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row406/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row406/».row.k x) :
    minkR lib gul t x (store.env «row406/».row.f) = nommG lib gul t x «row406/».nomm :=
  «row406/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row406/».row_at row406_checked gul t hx

/-- the formula of row 406: None -/
noncomputable def formula406 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell406_formula : (bellAt store table 406).fol = formula406 := by kernel_rfl

/-- The row of `row407/`. -/
noncomputable abbrev «row407/».row : Row := row407

theorem «row407/».row_at : table.get 407 = some «row407/».row := by kernel_rfl

/-- The nomm of `row407/`, as the dump has it. -/
noncomputable def «row407/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 541).fol) (some (Prod.mk (bellAt store table 541) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 407).fol) (some (Prod.mk (bellAt store table 407) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 407).fol) (some (Prod.mk (bellAt store table 407) (Prod.mk none Sock.dunno))))))

theorem «row407/».nomm_eq : nommOf store table «row407/».row.c = «row407/».nomm := by kernel_rfl

/-- **The first fact of `row407/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row407/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row407/».row.k x) :
    minkR lib gul t x (store.env «row407/».row.f) = nommG lib gul t x «row407/».nomm :=
  «row407/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row407/».row_at row407_checked gul t hx

/-- the formula of row 407: None -/
noncomputable def formula407 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell407_formula : (bellAt store table 407).fol = formula407 := by kernel_rfl

/-- the formula of row 541: s6/comp/$/to-straight/$/^3/$/^0/$ -/
noncomputable def formula541 : Noun := (C (A 6) x130)

@[link_gen] theorem bell541_formula : (bellAt store table 541).fol = formula541 := by kernel_rfl

/-- The row of `row409/`. -/
noncomputable abbrev «row409/».row : Row := row409

theorem «row409/».row_at : table.get 409 = some «row409/».row := by kernel_rfl

/-- The nomm of `row409/`, as the dump has it. -/
noncomputable def «row409/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row409/».nomm_eq : nommOf store table «row409/».row.c = «row409/».nomm := by kernel_rfl

/-- **The first fact of `row409/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row409/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row409/».row.k x) :
    minkR lib gul t x (store.env «row409/».row.f) = nommG lib gul t x «row409/».nomm :=
  «row409/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row409/».row_at row409_checked gul t hx

/-- the formula of row 409: None -/
noncomputable def formula409 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell409_formula : (bellAt store table 409).fol = formula409 := by kernel_rfl

/-- The row of `row410/`. -/
noncomputable abbrev «row410/».row : Row := row410

theorem «row410/».row_at : table.get 410 = some «row410/».row := by kernel_rfl

/-- The nomm of `row410/`, as the dump has it. -/
noncomputable def «row410/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4072) (Nomm.n0 4076)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 226).fol) (some (Prod.mk (bellAt store table 226) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 410).fol) (some (Prod.mk (bellAt store table 410) (Prod.mk none Sock.dunno))))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 410).fol) (some (Prod.mk (bellAt store table 410) (Prod.mk none Sock.dunno))))) (Nomm.n0 507)))))

theorem «row410/».nomm_eq : nommOf store table «row410/».row.c = «row410/».nomm := by kernel_rfl

/-- **The first fact of `row410/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row410/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row410/».row.k x) :
    minkR lib gul t x (store.env «row410/».row.f) = nommG lib gul t x «row410/».nomm :=
  «row410/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row410/».row_at row410_checked gul t hx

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

/-- The row of `row436/`. -/
noncomputable abbrev «row436/».row : Row := row436

theorem «row436/».row_at : table.get 436 = some «row436/».row := by kernel_rfl

/-- The nomm of `row436/`, as the dump has it. -/
noncomputable def «row436/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n228)

theorem «row436/».nomm_eq : nommOf store table «row436/».row.c = «row436/».nomm := by kernel_rfl

/-- **The first fact of `row436/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row436/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row436/».row.k x) :
    minkR lib gul t x (store.env «row436/».row.f) = nommG lib gul t x «row436/».nomm :=
  «row436/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row436/».row_at row436_checked gul t hx

/-- the formula of row 258: s16/dec/$ -/
noncomputable def formula258 : Noun := Pill.dec.battery

@[link_gen] theorem bell258_formula : (bellAt store table 258).fol = formula258 := by kernel_rfl

/-- the formula of row 274: s6/sound-far/$ -/
noncomputable def formula274 : Noun := (C (A 6) x657)

@[link_gen] theorem bell274_formula : (bellAt store table 274).fol = formula274 := by kernel_rfl

/-- the formula of row 436: None -/
noncomputable def formula436 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x656))))

@[link_gen] theorem bell436_formula : (bellAt store table 436).fol = formula436 := by kernel_rfl

/-- the formula of row 562: s6/need-ord-edit/$ -/
noncomputable def formula562 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x180))

@[link_gen] theorem bell562_formula : (bellAt store table 562).fol = formula562 := by kernel_rfl

end Gen.CompileNary
end Link
end Formalization
