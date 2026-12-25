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

/-- The row of `s6/comp/$/cell-sound/$`. -/
noncomputable abbrev «s6/comp/$/cell-sound/$».row : Row := row88

theorem «s6/comp/$/cell-sound/$».row_at : table.get 88 = some «s6/comp/$/cell-sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/cell-sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/cell-sound/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)))) (Nomm.n1 (A 0)) n1251)

theorem «s6/comp/$/cell-sound/$».nomm_eq : nommOf store table «s6/comp/$/cell-sound/$».row.c = «s6/comp/$/cell-sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/cell-sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/cell-sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/cell-sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/cell-sound/$».row.f) = nommG lib gul t x «s6/comp/$/cell-sound/$».nomm :=
  «s6/comp/$/cell-sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/cell-sound/$».row_at row88_checked gul t hx

/-- The row of `s6/comp/$/laze-past-if/$`. -/
noncomputable abbrev «s6/comp/$/laze-past-if/$».row : Row := row408

theorem «s6/comp/$/laze-past-if/$».row_at : table.get 408 = some «s6/comp/$/laze-past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past-if/$».nomm : Nomm := (Nomm.n6 n1252 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n1253)

theorem «s6/comp/$/laze-past-if/$».nomm_eq : nommOf store table «s6/comp/$/laze-past-if/$».row.c = «s6/comp/$/laze-past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past-if/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past-if/$».nomm :=
  «s6/comp/$/laze-past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past-if/$».row_at row408_checked gul t hx

/-- the formula of row 408: s6/comp/$/laze-past-if/$ -/
noncomputable def formula408 : Noun := (C (A 6) (C (C (A 6) x781) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x782))))))))))

@[link_gen] theorem bell408_formula : (bellAt store table 408).fol = formula408 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$/^0/$».row : Row := row428

theorem «s8/eval-finalized/$/^0/have/$/^0/$».row_at : table.get 428 = some «s8/eval-finalized/$/^0/have/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 29)) (Nomm.n1 (A 0)) n1268)

theorem «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$/^0/$».row.c = «s8/eval-finalized/$/^0/have/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$/^0/$».row_at row428_checked gul t hx

/-- the formula of row 428: s8/eval-finalized/$/^0/have/$/^0/$ -/
noncomputable def formula428 : Noun := (C (A 6) x785)

@[link_gen] theorem bell428_formula : (bellAt store table 428).fol = formula428 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$».row : Row := row371

theorem «s8/eval-finalized/$/^0/have/$».row_at : table.get 371 = some «s8/eval-finalized/$/^0/have/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x785)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 428).fol) (some (Prod.mk (bellAt store table 428) (Prod.mk none Sock.dunno)))))))

theorem «s8/eval-finalized/$/^0/have/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$».row.c = «s8/eval-finalized/$/^0/have/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm :=
  «s8/eval-finalized/$/^0/have/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$».row_at row371_checked gul t hx

/-- the formula of row 371: s8/eval-finalized/$/^0/have/$ -/
noncomputable def formula371 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x785)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell371_formula : (bellAt store table 371).fol = formula371 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/$».row : Row := row322

theorem «s8/eval-finalized/$/^0/$».row_at : table.get 322 = some «s8/eval-finalized/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1300)

theorem «s8/eval-finalized/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/$».row.c = «s8/eval-finalized/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/$».row_at row322_checked gul t hx

/-- the formula of row 322: s8/eval-finalized/$/^0/$ -/
noncomputable def formula322 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x788) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x789) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh6f949715a81b)))))))))))))

@[link_gen] theorem bell322_formula : (bellAt store table 322).fol = formula322 := by kernel_rfl

/-- the formula of row 370: s10/so/pull/$ -/
noncomputable def formula370 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell370_formula : (bellAt store table 370).fol = formula370 := by kernel_rfl

/-- the formula of row 372: s10/so/knit-fold/$ -/
noncomputable def formula372 : Noun := Pill.so.knit_fold.battery

@[link_gen] theorem bell372_formula : (bellAt store table 372).fol = formula372 := by kernel_rfl

/-- the formula of row 373: s10/so/purr/$ -/
noncomputable def formula373 : Noun := Pill.so.purr.battery

@[link_gen] theorem bell373_formula : (bellAt store table 373).fol = formula373 := by kernel_rfl

/-- the formula of row 374: s8/fold-dark/$ -/
noncomputable def formula374 : Noun := (C (A 6) x787)

@[link_gen] theorem bell374_formula : (bellAt store table 374).fol = formula374 := by kernel_rfl

/-- the formula of row 375: s10/so/darn/$ -/
noncomputable def formula375 : Noun := Pill.so.darn.battery

@[link_gen] theorem bell375_formula : (bellAt store table 375).fol = formula375 := by kernel_rfl

/-- The row of `s8/eval-finalized/$`. -/
noncomputable abbrev «s8/eval-finalized/$».row : Row := row240

theorem «s8/eval-finalized/$».row_at : table.get 240 = some «s8/eval-finalized/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 91).fol) (some (Prod.mk (bellAt store table 91) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x790) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 322).fol) (some (Prod.mk (bellAt store table 322) (Prod.mk none Sock.dunno))))))))

theorem «s8/eval-finalized/$».nomm_eq : nommOf store table «s8/eval-finalized/$».row.c = «s8/eval-finalized/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$».row.f) = nommG lib gul t x «s8/eval-finalized/$».nomm :=
  «s8/eval-finalized/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$».row_at row240_checked gul t hx

/-- the formula of row 240: s8/eval-finalized/$ -/
noncomputable def formula240 : Noun := (C (A 8) x791)

@[link_gen] theorem bell240_formula : (bellAt store table 240).fol = formula240 := by kernel_rfl

/-- The row of `s6/comp/$/mean-konst/$`. -/
noncomputable abbrev «s6/comp/$/mean-konst/$».row : Row := row136

theorem «s6/comp/$/mean-konst/$».row_at : table.get 136 = some «s6/comp/$/mean-konst/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mean-konst/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mean-konst/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x791)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036280889399329874453754349188709) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 2036)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 240).fol) (some (Prod.mk (bellAt store table 240) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 10) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 24) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 239).fol) (some (Prod.mk (bellAt store table 239) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 9)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/mean-konst/$».nomm_eq : nommOf store table «s6/comp/$/mean-konst/$».row.c = «s6/comp/$/mean-konst/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mean-konst/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mean-konst/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mean-konst/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mean-konst/$».row.f) = nommG lib gul t x «s6/comp/$/mean-konst/$».nomm :=
  «s6/comp/$/mean-konst/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mean-konst/$».row_at row136_checked gul t hx

/-- the formula of row 239: s10/ca/all/$ -/
noncomputable def formula239 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell239_formula : (bellAt store table 239).fol = formula239 := by kernel_rfl

/-- The row of `s6/comp/$/soft-make/$`. -/
noncomputable abbrev «s6/comp/$/soft-make/$».row : Row := row278

theorem «s6/comp/$/soft-make/$».row_at : table.get 278 = some «s6/comp/$/soft-make/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-make/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-make/$».nomm : Nomm := (Nomm.n6 n1305 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) n1308)

theorem «s6/comp/$/soft-make/$».nomm_eq : nommOf store table «s6/comp/$/soft-make/$».row.c = «s6/comp/$/soft-make/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-make/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-make/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-make/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-make/$».row.f) = nommG lib gul t x «s6/comp/$/soft-make/$».nomm :=
  «s6/comp/$/soft-make/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-make/$».row_at row278_checked gul t hx

/-- the formula of row 278: s6/comp/$/soft-make/$ -/
noncomputable def formula278 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.hee3f3036228f)) x794))

@[link_gen] theorem bell278_formula : (bellAt store table 278).fol = formula278 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
