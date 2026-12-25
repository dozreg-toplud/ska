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

/-- The row of `row334/`. -/
noncomputable abbrev «row334/».row : Row := row334

theorem «row334/».row_at : table.get 334 = some «row334/».row := by kernel_rfl

/-- The nomm of `row334/`, as the dump has it. -/
noncomputable def «row334/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))))

theorem «row334/».nomm_eq : nommOf store table «row334/».row.c = «row334/».nomm := by kernel_rfl

/-- **The first fact of `row334/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row334/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row334/».row.k x) :
    minkR lib gul t x (store.env «row334/».row.f) = nommG lib gul t x «row334/».nomm :=
  «row334/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row334/».row_at row334_checked gul t hx

/-- The row of `row335/`. -/
noncomputable abbrev «row335/».row : Row := row335

theorem «row335/».row_at : table.get 335 = some «row335/».row := by kernel_rfl

/-- The nomm of `row335/`, as the dump has it. -/
noncomputable def «row335/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row335/».nomm_eq : nommOf store table «row335/».row.c = «row335/».nomm := by kernel_rfl

/-- **The first fact of `row335/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row335/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row335/».row.k x) :
    minkR lib gul t x (store.env «row335/».row.f) = nommG lib gul t x «row335/».nomm :=
  «row335/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row335/».row_at row335_checked gul t hx

/-- The row of `row336/`. -/
noncomputable abbrev «row336/».row : Row := row336

theorem «row336/».row_at : table.get 336 = some «row336/».row := by kernel_rfl

/-- The nomm of `row336/`, as the dump has it. -/
noncomputable def «row336/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row336/».nomm_eq : nommOf store table «row336/».row.c = «row336/».nomm := by kernel_rfl

/-- **The first fact of `row336/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row336/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row336/».row.k x) :
    minkR lib gul t x (store.env «row336/».row.f) = nommG lib gul t x «row336/».nomm :=
  «row336/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row336/».row_at row336_checked gul t hx

/-- The row of `row341/`. -/
noncomputable abbrev «row341/».row : Row := row341

theorem «row341/».row_at : table.get 341 = some «row341/».row := by kernel_rfl

/-- The nomm of `row341/`, as the dump has it. -/
noncomputable def «row341/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row341/».nomm_eq : nommOf store table «row341/».row.c = «row341/».nomm := by kernel_rfl

/-- **The first fact of `row341/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row341/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row341/».row.k x) :
    minkR lib gul t x (store.env «row341/».row.f) = nommG lib gul t x «row341/».nomm :=
  «row341/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row341/».row_at row341_checked gul t hx

/-- The row of `row342/`. -/
noncomputable abbrev «row342/».row : Row := row342

theorem «row342/».row_at : table.get 342 = some «row342/».row := by kernel_rfl

/-- The nomm of `row342/`, as the dump has it. -/
noncomputable def «row342/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row342/».nomm_eq : nommOf store table «row342/».row.c = «row342/».nomm := by kernel_rfl

/-- **The first fact of `row342/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row342/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row342/».row.k x) :
    minkR lib gul t x (store.env «row342/».row.f) = nommG lib gul t x «row342/».nomm :=
  «row342/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row342/».row_at row342_checked gul t hx

/-- The row of `row343/`. -/
noncomputable abbrev «row343/».row : Row := row343

theorem «row343/».row_at : table.get 343 = some «row343/».row := by kernel_rfl

/-- The nomm of `row343/`, as the dump has it. -/
noncomputable def «row343/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 386).fol) (some (Prod.mk (bellAt store table 386) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 343).fol) (some (Prod.mk (bellAt store table 343) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 343).fol) (some (Prod.mk (bellAt store table 343) (Prod.mk none Sock.dunno))))))

theorem «row343/».nomm_eq : nommOf store table «row343/».row.c = «row343/».nomm := by kernel_rfl

/-- **The first fact of `row343/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row343/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row343/».row.k x) :
    minkR lib gul t x (store.env «row343/».row.f) = nommG lib gul t x «row343/».nomm :=
  «row343/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row343/».row_at row343_checked gul t hx

/-- the formula of row 343: None -/
noncomputable def formula343 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell343_formula : (bellAt store table 343).fol = formula343 := by kernel_rfl

/-- the formula of row 386: None -/
noncomputable def formula386 : Noun := (C (A 6) (C Pill.nh90a21972b4da (C (C (A 0) (A 13)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 3)))))))

@[link_gen] theorem bell386_formula : (bellAt store table 386).fol = formula386 := by kernel_rfl

/-- The row of `row349/`. -/
noncomputable abbrev «row349/».row : Row := row349

theorem «row349/».row_at : table.get 349 = some «row349/».row := by kernel_rfl

/-- The nomm of `row349/`, as the dump has it. -/
noncomputable def «row349/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 254)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 508)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 1020)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 1018) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 349).fol) (some (Prod.mk (bellAt store table 349) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 1019) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 349).fol) (some (Prod.mk (bellAt store table 349) (Prod.mk none Sock.dunno))))))))

theorem «row349/».nomm_eq : nommOf store table «row349/».row.c = «row349/».nomm := by kernel_rfl

/-- **The first fact of `row349/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row349/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row349/».row.k x) :
    minkR lib gul t x (store.env «row349/».row.f) = nommG lib gul t x «row349/».nomm :=
  «row349/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row349/».row_at row349_checked gul t hx

/-- The row of `row350/`. -/
noncomputable abbrev «row350/».row : Row := row350

theorem «row350/».row_at : table.get 350 = some «row350/».row := by kernel_rfl

/-- The nomm of `row350/`, as the dump has it. -/
noncomputable def «row350/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 418).fol) (some (Prod.mk (bellAt store table 418) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 350).fol) (some (Prod.mk (bellAt store table 350) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 350).fol) (some (Prod.mk (bellAt store table 350) (Prod.mk none Sock.dunno))))))

theorem «row350/».nomm_eq : nommOf store table «row350/».row.c = «row350/».nomm := by kernel_rfl

/-- **The first fact of `row350/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row350/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row350/».row.k x) :
    minkR lib gul t x (store.env «row350/».row.f) = nommG lib gul t x «row350/».nomm :=
  «row350/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row350/».row_at row350_checked gul t hx

/-- the formula of row 350: None -/
noncomputable def formula350 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell350_formula : (bellAt store table 350).fol = formula350 := by kernel_rfl

/-- the formula of row 418: s6/scc-of/$/^0/$/^0/$ -/
noncomputable def formula418 : Noun := (C (A 6) x525)

@[link_gen] theorem bell418_formula : (bellAt store table 418).fol = formula418 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
