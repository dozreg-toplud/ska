import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row401/`. -/
noncomputable abbrev «row401/».row : Row := row401

theorem «row401/».row_at : table.get 401 = some «row401/».row := by kernel_rfl

/-- The nomm of `row401/`, as the dump has it. -/
noncomputable def «row401/».nomm : Nomm := (Nomm.n6 (Nomm.n0 2046) n2080 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 252) (Nomm.n0 13)) (Nomm.n1 (C (A 0) (A 0)))))

theorem «row401/».nomm_eq : nommOf store table «row401/».row.c = «row401/».nomm := by kernel_rfl

/-- **The first fact of `row401/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row401/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row401/».row.k x) :
    minkR lib gul t x (store.env «row401/».row.f) = nommG lib gul t x «row401/».nomm :=
  «row401/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row401/».row_at row401_checked gul t hx

/-- the formula of row 390: s6/comp/$/to-straight/$ -/
noncomputable def formula390 : Noun := (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x966)))

@[link_gen] theorem bell390_formula : (bellAt store table 390).fol = formula390 := by kernel_rfl

/-- the formula of row 401: None -/
noncomputable def formula401 : Noun := (C (A 6) (C (C (A 0) (A 2046)) x981))

@[link_gen] theorem bell401_formula : (bellAt store table 401).fol = formula401 := by kernel_rfl

/-- the formula of row 409: s6/comp/$/coerce-lazy/$ -/
noncomputable def formula409 : Noun := (C (A 7) x959)

@[link_gen] theorem bell409_formula : (bellAt store table 409).fol = formula409 := by kernel_rfl

/-- the formula of row 410: s6/comp/$/coerce-soft/$ -/
noncomputable def formula410 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x975)))))

@[link_gen] theorem bell410_formula : (bellAt store table 410).fol = formula410 := by kernel_rfl

/-- the formula of row 411: s15/turn/$ -/
noncomputable def formula411 : Noun := Pill.turn.battery

@[link_gen] theorem bell411_formula : (bellAt store table 411).fol = formula411 := by kernel_rfl

/-- the formula of row 412: s6/comp/$/soft-done -/
noncomputable def formula412 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x982))))))

@[link_gen] theorem bell412_formula : (bellAt store table 412).fol = formula412 := by kernel_rfl

/-- The row of `row420/`. -/
noncomputable abbrev «row420/».row : Row := row420

theorem «row420/».row_at : table.get 420 = some «row420/».row := by kernel_rfl

/-- The nomm of `row420/`, as the dump has it. -/
noncomputable def «row420/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 471).fol) (some (Prod.mk (bellAt store table 471) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a))) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 470).fol) (some (Prod.mk (bellAt store table 470) (Prod.mk none Sock.dunno))))))

theorem «row420/».nomm_eq : nommOf store table «row420/».row.c = «row420/».nomm := by kernel_rfl

/-- **The first fact of `row420/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row420/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row420/».row.k x) :
    minkR lib gul t x (store.env «row420/».row.f) = nommG lib gul t x «row420/».nomm :=
  «row420/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row420/».row_at row420_checked gul t hx

/-- the formula of row 470: s13/mole/$ -/
noncomputable def formula470 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) Pill.nhaf95c33bf956)))))

@[link_gen] theorem bell470_formula : (bellAt store table 470).fol = formula470 := by kernel_rfl

/-- the formula of row 471: s13/mole -/
noncomputable def formula471 : Noun := (C (A 7) (C (C (A 9) (C (A 22526) (C (A 0) (A 1)))) (C (A 9) (C (A 22) (C (A 0) (A 1))))))

@[link_gen] theorem bell471_formula : (bellAt store table 471).fol = formula471 := by kernel_rfl

/-- The row of `row423/`. -/
noncomputable abbrev «row423/».row : Row := row423

theorem «row423/».row_at : table.get 423 = some «row423/».row := by kernel_rfl

/-- The nomm of `row423/`, as the dump has it. -/
noncomputable def «row423/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0)))))))))))))))))))))

theorem «row423/».nomm_eq : nommOf store table «row423/».row.c = «row423/».nomm := by kernel_rfl

/-- **The first fact of `row423/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row423/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row423/».row.k x) :
    minkR lib gul t x (store.env «row423/».row.f) = nommG lib gul t x «row423/».nomm :=
  «row423/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row423/».row_at row423_checked gul t hx

/-- the formula of row 423: None -/
noncomputable def formula423 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 105) (C (A 118) (C (A 105) (C (A 100) (C (A 101) (C (A 45) (C (A 98) (C (A 121) (C (A 45) (C (A 122) (C (A 101) (C (A 114) (C (A 111) (A 0))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell423_formula : (bellAt store table 423).fol = formula423 := by kernel_rfl

/-- The row of `row426/`. -/
noncomputable abbrev «row426/».row : Row := row426

theorem «row426/».row_at : table.get 426 = some «row426/».row := by kernel_rfl

/-- The nomm of `row426/`, as the dump has it. -/
noncomputable def «row426/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n1 (A 0)) n2096)

theorem «row426/».nomm_eq : nommOf store table «row426/».row.c = «row426/».nomm := by kernel_rfl

/-- **The first fact of `row426/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row426/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row426/».row.k x) :
    minkR lib gul t x (store.env «row426/».row.f) = nommG lib gul t x «row426/».nomm :=
  «row426/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row426/».row_at row426_checked gul t hx

/-- The row of `row429/`. -/
noncomputable abbrev «row429/».row : Row := row429

theorem «row429/».row_at : table.get 429 = some «row429/».row := by kernel_rfl

/-- The nomm of `row429/`, as the dump has it. -/
noncomputable def «row429/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n2112 (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.purr.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 498).fol) (some (Prod.mk (bellAt store table 498) (Prod.mk none Sock.dunno)))))))

theorem «row429/».nomm_eq : nommOf store table «row429/».row.c = «row429/».nomm := by kernel_rfl

/-- **The first fact of `row429/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row429/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row429/».row.k x) :
    minkR lib gul t x (store.env «row429/».row.f) = nommG lib gul t x «row429/».nomm :=
  «row429/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row429/».row_at row429_checked gul t hx

/-- the formula of row 429: None -/
noncomputable def formula429 : Noun := (C (A 6) x984)

@[link_gen] theorem bell429_formula : (bellAt store table 429).fol = formula429 := by kernel_rfl

/-- the formula of row 498: s10/so/purr/$/^0/$ -/
noncomputable def formula498 : Noun := Pill.so.purr.loop

@[link_gen] theorem bell498_formula : (bellAt store table 498).fol = formula498 := by kernel_rfl

/-- The row of `row430/`. -/
noncomputable abbrev «row430/».row : Row := row430

theorem «row430/».row_at : table.get 430 = some «row430/».row := by kernel_rfl

/-- The nomm of `row430/`, as the dump has it. -/
noncomputable def «row430/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 374).fol) (some (Prod.mk (bellAt store table 374) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 374).fol) (some (Prod.mk (bellAt store table 374) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 120)) (Nomm.n6 (Nomm.n5 (Nomm.n0 4) (Nomm.n0 121)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 30) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 5))))) (Nomm.n0 0))))

theorem «row430/».nomm_eq : nommOf store table «row430/».row.c = «row430/».nomm := by kernel_rfl

/-- **The first fact of `row430/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row430/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row430/».row.k x) :
    minkR lib gul t x (store.env «row430/».row.f) = nommG lib gul t x «row430/».nomm :=
  «row430/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row430/».row_at row430_checked gul t hx

/-- the formula of row 430: None -/
noncomputable def formula430 : Noun := (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef (C (A 6) (C Pill.nh3c8e7557d37d (C (C (A 6) (C Pill.nhbbcaca505966 x786)) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell430_formula : (bellAt store table 430).fol = formula430 := by kernel_rfl

/-- The row of `row432/`. -/
noncomputable abbrev «row432/».row : Row := row432

theorem «row432/».row_at : table.get 432 = some «row432/».row := by kernel_rfl

/-- The nomm of `row432/`, as the dump has it. -/
noncomputable def «row432/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 500).fol) (some (Prod.mk (bellAt store table 500) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 432).fol) (some (Prod.mk (bellAt store table 432) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 432).fol) (some (Prod.mk (bellAt store table 432) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))

theorem «row432/».nomm_eq : nommOf store table «row432/».row.c = «row432/».nomm := by kernel_rfl

/-- **The first fact of `row432/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row432/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row432/».row.k x) :
    minkR lib gul t x (store.env «row432/».row.f) = nommG lib gul t x «row432/».nomm :=
  «row432/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row432/».row_at row432_checked gul t hx

/-- the formula of row 500: s6/compile-scc-in/$/^7/$/^0/$/^0/$ -/
noncomputable def formula500 : Noun := (C (A 8) x985)

@[link_gen] theorem bell500_formula : (bellAt store table 500).fol = formula500 := by kernel_rfl

/-- The row of `row437/`. -/
noncomputable abbrev «row437/».row : Row := row437

theorem «row437/».row_at : table.get 437 = some «row437/».row := by kernel_rfl

/-- The nomm of `row437/`, as the dump has it. -/
noncomputable def «row437/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n2127)

theorem «row437/».nomm_eq : nommOf store table «row437/».row.c = «row437/».nomm := by kernel_rfl

/-- **The first fact of `row437/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row437/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row437/».row.k x) :
    minkR lib gul t x (store.env «row437/».row.f) = nommG lib gul t x «row437/».nomm :=
  «row437/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row437/».row_at row437_checked gul t hx

/-- the formula of row 504: None -/
noncomputable def formula504 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell504_formula : (bellAt store table 504).fol = formula504 := by kernel_rfl

/-- the formula of row 505: None -/
noncomputable def formula505 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4078)))) (C (C (A 0) (A 0)) (C (A 0) (A 4078))))))) (C (A 7) (C (C (A 10) (C (C (A 8174) (C (A 0) (A 5))) (C (A 0) (A 1)))) x987))))))))

@[link_gen] theorem bell505_formula : (bellAt store table 505).fol = formula505 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
