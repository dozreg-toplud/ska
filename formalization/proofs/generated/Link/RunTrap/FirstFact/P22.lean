import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-need/$ s6/comp/$/nary-shape/$ s6/comp/$/local-sure/$ s6/lay-fits/$ s6/lay-fits-local/$ s6/bake-need-ord/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ s6/comp/$/laze-past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/soft-make/$ s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$+ s6/comp/$/into-need/$/^0/$+ s6/comp/$/into-need/$+ s6/comp/$/into-sure/$/^0/$+ s6/comp/$/into-sure/$+ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/look-ord/$+ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row278/`. -/
noncomputable abbrev «row278/».row : Row := row278

theorem «row278/».row_at : table.get 278 = some «row278/».row := by kernel_rfl

/-- The nomm of `row278/`, as the dump has it. -/
noncomputable def «row278/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n2011)

theorem «row278/».nomm_eq : nommOf store table «row278/».row.c = «row278/».nomm := by kernel_rfl

/-- **The first fact of `row278/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row278/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row278/».row.k x) :
    minkR lib gul t x (store.env «row278/».row.f) = nommG lib gul t x «row278/».nomm :=
  «row278/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row278/».row_at row278_checked gul t hx

/-- the formula of row 278: None -/
noncomputable def formula278 : Noun := Pill.by.put.loop

@[link_gen] theorem bell278_formula : (bellAt store table 278).fol = formula278 := by kernel_rfl

/-- The row of `row292/`. -/
noncomputable abbrev «row292/».row : Row := row292

theorem «row292/».row_at : table.get 292 = some «row292/».row := by kernel_rfl

/-- The nomm of `row292/`, as the dump has it. -/
noncomputable def «row292/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 360).fol) (some (Prod.mk (bellAt store table 360) (Prod.mk none Sock.dunno)))))))

theorem «row292/».nomm_eq : nommOf store table «row292/».row.c = «row292/».nomm := by kernel_rfl

/-- **The first fact of `row292/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row292/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row292/».row.k x) :
    minkR lib gul t x (store.env «row292/».row.f) = nommG lib gul t x «row292/».nomm :=
  «row292/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row292/».row_at row292_checked gul t hx

/-- the formula of row 292: None -/
noncomputable def formula292 : Noun := Pill.in.has.gate

@[link_gen] theorem bell292_formula : (bellAt store table 292).fol = formula292 := by kernel_rfl

/-- the formula of row 360: None -/
noncomputable def formula360 : Noun := Pill.in.has.loop

@[link_gen] theorem bell360_formula : (bellAt store table 360).fol = formula360 := by kernel_rfl

/-- The row of `row300/`. -/
noncomputable abbrev «row300/».row : Row := row300

theorem «row300/».row_at : table.get 300 = some «row300/».row := by kernel_rfl

/-- The nomm of `row300/`, as the dump has it. -/
noncomputable def «row300/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n2016)

theorem «row300/».nomm_eq : nommOf store table «row300/».row.c = «row300/».nomm := by kernel_rfl

/-- **The first fact of `row300/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row300/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row300/».row.k x) :
    minkR lib gul t x (store.env «row300/».row.f) = nommG lib gul t x «row300/».nomm :=
  «row300/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row300/».row_at row300_checked gul t hx

/-- the formula of row 300: None -/
noncomputable def formula300 : Noun := Pill.in.put.loop

@[link_gen] theorem bell300_formula : (bellAt store table 300).fol = formula300 := by kernel_rfl

/-- The row of `row305/`. -/
noncomputable abbrev «row305/».row : Row := row305

theorem «row305/».row_at : table.get 305 = some «row305/».row := by kernel_rfl

/-- The nomm of `row305/`, as the dump has it. -/
noncomputable def «row305/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row305/».nomm_eq : nommOf store table «row305/».row.c = «row305/».nomm := by kernel_rfl

/-- **The first fact of `row305/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row305/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row305/».row.k x) :
    minkR lib gul t x (store.env «row305/».row.f) = nommG lib gul t x «row305/».nomm :=
  «row305/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row305/».row_at row305_checked gul t hx

/-- the formula of row 305: None -/
noncomputable def formula305 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell305_formula : (bellAt store table 305).fol = formula305 := by kernel_rfl

/-- The row of `row308/`. -/
noncomputable abbrev «row308/».row : Row := row308

theorem «row308/».row_at : table.get 308 = some «row308/».row := by kernel_rfl

/-- The nomm of `row308/`, as the dump has it. -/
noncomputable def «row308/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row308/».nomm_eq : nommOf store table «row308/».row.c = «row308/».nomm := by kernel_rfl

/-- **The first fact of `row308/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row308/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row308/».row.k x) :
    minkR lib gul t x (store.env «row308/».row.f) = nommG lib gul t x «row308/».nomm :=
  «row308/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row308/».row_at row308_checked gul t hx

/-- the formula of row 308: None -/
noncomputable def formula308 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell308_formula : (bellAt store table 308).fol = formula308 := by kernel_rfl

/-- The row of `row310/`. -/
noncomputable abbrev «row310/».row : Row := row310

theorem «row310/».row_at : table.get 310 = some «row310/».row := by kernel_rfl

/-- The nomm of `row310/`, as the dump has it. -/
noncomputable def «row310/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 126)) (Nomm.n0 6) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 30) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 508) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 366).fol) (some (Prod.mk (bellAt store table 366) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 154).fol) (some (Prod.mk (bellAt store table 154) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n10 126 (Nomm.n0 506) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 310).fol) (some (Prod.mk (bellAt store table 310) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 507) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 310).fol) (some (Prod.mk (bellAt store table 310) (Prod.mk none Sock.dunno))))))))

theorem «row310/».nomm_eq : nommOf store table «row310/».row.c = «row310/».nomm := by kernel_rfl

/-- **The first fact of `row310/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row310/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row310/».row.k x) :
    minkR lib gul t x (store.env «row310/».row.f) = nommG lib gul t x «row310/».nomm :=
  «row310/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row310/».row_at row310_checked gul t hx

/-- the formula of row 366: s6/comp/$/from-sure/$/^0/$ -/
noncomputable def formula366 : Noun := (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell366_formula : (bellAt store table 366).fol = formula366 := by kernel_rfl

/-- The row of `row315/`. -/
noncomputable abbrev «row315/».row : Row := row315

theorem «row315/».row_at : table.get 315 = some «row315/».row := by kernel_rfl

/-- The nomm of `row315/`, as the dump has it. -/
noncomputable def «row315/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 369).fol) (some (Prod.mk (bellAt store table 369) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 272).fol) (some (Prod.mk (bellAt store table 272) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 315).fol) (some (Prod.mk (bellAt store table 315) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 315).fol) (some (Prod.mk (bellAt store table 315) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row315/».nomm_eq : nommOf store table «row315/».row.c = «row315/».nomm := by kernel_rfl

/-- **The first fact of `row315/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row315/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row315/».row.k x) :
    minkR lib gul t x (store.env «row315/».row.f) = nommG lib gul t x «row315/».nomm :=
  «row315/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row315/».row_at row315_checked gul t hx

/-- the formula of row 315: None -/
noncomputable def formula315 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell315_formula : (bellAt store table 315).fol = formula315 := by kernel_rfl

/-- the formula of row 369: None -/
noncomputable def formula369 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell369_formula : (bellAt store table 369).fol = formula369 := by kernel_rfl

/-- The row of `row316/`. -/
noncomputable abbrev «row316/».row : Row := row316

theorem «row316/».row_at : table.get 316 = some «row316/».row := by kernel_rfl

/-- The nomm of `row316/`, as the dump has it. -/
noncomputable def «row316/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 370).fol) (some (Prod.mk (bellAt store table 370) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 316).fol) (some (Prod.mk (bellAt store table 316) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 316).fol) (some (Prod.mk (bellAt store table 316) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row316/».nomm_eq : nommOf store table «row316/».row.c = «row316/».nomm := by kernel_rfl

/-- **The first fact of `row316/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row316/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row316/».row.k x) :
    minkR lib gul t x (store.env «row316/».row.f) = nommG lib gul t x «row316/».nomm :=
  «row316/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row316/».row_at row316_checked gul t hx

/-- the formula of row 370: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula370 : Noun := (C (A 8) x18)

@[link_gen] theorem bell370_formula : (bellAt store table 370).fol = formula370 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
