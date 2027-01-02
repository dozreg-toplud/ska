import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/rets-need/$ s6/comp/$/run/$/^0/mine s6/comp/$/run/$/^0/done-next s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/spread/$ s6/comp/$/whole-of/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row326/`. -/
noncomputable abbrev «row326/».row : Row := row326

theorem «row326/».row_at : table.get 326 = some «row326/».row := by kernel_rfl

/-- The nomm of `row326/`, as the dump has it. -/
noncomputable def «row326/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 393).fol) (some (Prod.mk (bellAt store table 393) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 326).fol) (some (Prod.mk (bellAt store table 326) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 326).fol) (some (Prod.mk (bellAt store table 326) (Prod.mk none Sock.dunno))))))

theorem «row326/».nomm_eq : nommOf store table «row326/».row.c = «row326/».nomm := by kernel_rfl

/-- **The first fact of `row326/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row326/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row326/».row.k x) :
    minkR lib gul t x (store.env «row326/».row.f) = nommG lib gul t x «row326/».nomm :=
  «row326/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row326/».row_at row326_checked gul t hx

/-- the formula of row 326: None -/
noncomputable def formula326 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell326_formula : (bellAt store table 326).fol = formula326 := by kernel_rfl

/-- the formula of row 393: s6/compile-scc-in/$/^1/$ -/
noncomputable def formula393 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x71) Pill.comp.h50171f255803)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell393_formula : (bellAt store table 393).fol = formula393 := by kernel_rfl

/-- The row of `row337/`. -/
noncomputable abbrev «row337/».row : Row := row337

theorem «row337/».row_at : table.get 337 = some «row337/».row := by kernel_rfl

/-- The nomm of `row337/`, as the dump has it. -/
noncomputable def «row337/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n2043)

theorem «row337/».nomm_eq : nommOf store table «row337/».row.c = «row337/».nomm := by kernel_rfl

/-- **The first fact of `row337/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row337/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row337/».row.k x) :
    minkR lib gul t x (store.env «row337/».row.f) = nommG lib gul t x «row337/».nomm :=
  «row337/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row337/».row_at row337_checked gul t hx

/-- the formula of row 337: None -/
noncomputable def formula337 : Noun := Pill.in.put.loop

@[link_gen] theorem bell337_formula : (bellAt store table 337).fol = formula337 := by kernel_rfl

/-- The row of `row342/`. -/
noncomputable abbrev «row342/».row : Row := row342

theorem «row342/».row_at : table.get 342 = some «row342/».row := by kernel_rfl

/-- The nomm of `row342/`, as the dump has it. -/
noncomputable def «row342/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row342/».nomm_eq : nommOf store table «row342/».row.c = «row342/».nomm := by kernel_rfl

/-- **The first fact of `row342/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row342/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row342/».row.k x) :
    minkR lib gul t x (store.env «row342/».row.f) = nommG lib gul t x «row342/».nomm :=
  «row342/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row342/».row_at row342_checked gul t hx

/-- the formula of row 342: None -/
noncomputable def formula342 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell342_formula : (bellAt store table 342).fol = formula342 := by kernel_rfl

/-- The row of `row345/`. -/
noncomputable abbrev «row345/».row : Row := row345

theorem «row345/».row_at : table.get 345 = some «row345/».row := by kernel_rfl

/-- The nomm of `row345/`, as the dump has it. -/
noncomputable def «row345/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row345/».nomm_eq : nommOf store table «row345/».row.c = «row345/».nomm := by kernel_rfl

/-- **The first fact of `row345/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row345/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row345/».row.k x) :
    minkR lib gul t x (store.env «row345/».row.f) = nommG lib gul t x «row345/».nomm :=
  «row345/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row345/».row_at row345_checked gul t hx

/-- the formula of row 345: None -/
noncomputable def formula345 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell345_formula : (bellAt store table 345).fol = formula345 := by kernel_rfl

/-- The row of `row347/`. -/
noncomputable abbrev «row347/».row : Row := row347

theorem «row347/».row_at : table.get 347 = some «row347/».row := by kernel_rfl

/-- The nomm of `row347/`, as the dump has it. -/
noncomputable def «row347/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 126)) (Nomm.n0 6) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 30) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 508) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 403).fol) (some (Prod.mk (bellAt store table 403) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 234).fol) (some (Prod.mk (bellAt store table 234) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n10 126 (Nomm.n0 506) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 347).fol) (some (Prod.mk (bellAt store table 347) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 507) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 347).fol) (some (Prod.mk (bellAt store table 347) (Prod.mk none Sock.dunno))))))))

theorem «row347/».nomm_eq : nommOf store table «row347/».row.c = «row347/».nomm := by kernel_rfl

/-- **The first fact of `row347/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row347/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row347/».row.k x) :
    minkR lib gul t x (store.env «row347/».row.f) = nommG lib gul t x «row347/».nomm :=
  «row347/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row347/».row_at row347_checked gul t hx

/-- the formula of row 403: s6/comp/$/from-sure/$/^0/$ -/
noncomputable def formula403 : Noun := (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell403_formula : (bellAt store table 403).fol = formula403 := by kernel_rfl

/-- The row of `row352/`. -/
noncomputable abbrev «row352/».row : Row := row352

theorem «row352/».row_at : table.get 352 = some «row352/».row := by kernel_rfl

/-- The nomm of `row352/`, as the dump has it. -/
noncomputable def «row352/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 406).fol) (some (Prod.mk (bellAt store table 406) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 301).fol) (some (Prod.mk (bellAt store table 301) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 352).fol) (some (Prod.mk (bellAt store table 352) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 352).fol) (some (Prod.mk (bellAt store table 352) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row352/».nomm_eq : nommOf store table «row352/».row.c = «row352/».nomm := by kernel_rfl

/-- **The first fact of `row352/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row352/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row352/».row.k x) :
    minkR lib gul t x (store.env «row352/».row.f) = nommG lib gul t x «row352/».nomm :=
  «row352/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row352/».row_at row352_checked gul t hx

/-- the formula of row 352: None -/
noncomputable def formula352 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell352_formula : (bellAt store table 352).fol = formula352 := by kernel_rfl

/-- the formula of row 406: None -/
noncomputable def formula406 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell406_formula : (bellAt store table 406).fol = formula406 := by kernel_rfl

/-- The row of `row353/`. -/
noncomputable abbrev «row353/».row : Row := row353

theorem «row353/».row_at : table.get 353 = some «row353/».row := by kernel_rfl

/-- The nomm of `row353/`, as the dump has it. -/
noncomputable def «row353/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 407).fol) (some (Prod.mk (bellAt store table 407) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 353).fol) (some (Prod.mk (bellAt store table 353) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 353).fol) (some (Prod.mk (bellAt store table 353) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row353/».nomm_eq : nommOf store table «row353/».row.c = «row353/».nomm := by kernel_rfl

/-- **The first fact of `row353/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row353/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row353/».row.k x) :
    minkR lib gul t x (store.env «row353/».row.f) = nommG lib gul t x «row353/».nomm :=
  «row353/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row353/».row_at row353_checked gul t hx

/-- the formula of row 407: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula407 : Noun := (C (A 8) x130)

@[link_gen] theorem bell407_formula : (bellAt store table 407).fol = formula407 := by kernel_rfl

/-- The row of `row359/`. -/
noncomputable abbrev «row359/».row : Row := row359

theorem «row359/».row_at : table.get 359 = some «row359/».row := by kernel_rfl

/-- The nomm of `row359/`, as the dump has it. -/
noncomputable def «row359/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n2059 (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.purr.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 409).fol) (some (Prod.mk (bellAt store table 409) (Prod.mk none Sock.dunno)))))))

theorem «row359/».nomm_eq : nommOf store table «row359/».row.c = «row359/».nomm := by kernel_rfl

/-- **The first fact of `row359/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row359/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row359/».row.k x) :
    minkR lib gul t x (store.env «row359/».row.f) = nommG lib gul t x «row359/».nomm :=
  «row359/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row359/».row_at row359_checked gul t hx

/-- the formula of row 359: None -/
noncomputable def formula359 : Noun := (C (A 6) x1175)

@[link_gen] theorem bell359_formula : (bellAt store table 359).fol = formula359 := by kernel_rfl

/-- the formula of row 409: s10/so/purr/$/^0/$ -/
noncomputable def formula409 : Noun := Pill.so.purr.loop

@[link_gen] theorem bell409_formula : (bellAt store table 409).fol = formula409 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
