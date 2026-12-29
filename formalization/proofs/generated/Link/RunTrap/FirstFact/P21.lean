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

/-- The row of `row244/`. -/
noncomputable abbrev «row244/».row : Row := row244

theorem «row244/».row_at : table.get 244 = some «row244/».row := by kernel_rfl

/-- The nomm of `row244/`, as the dump has it. -/
noncomputable def «row244/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row244/».nomm_eq : nommOf store table «row244/».row.c = «row244/».nomm := by kernel_rfl

/-- **The first fact of `row244/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row244/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row244/».row.k x) :
    minkR lib gul t x (store.env «row244/».row.f) = nommG lib gul t x «row244/».nomm :=
  «row244/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row244/».row_at row244_checked gul t hx

/-- The row of `row245/`. -/
noncomputable abbrev «row245/».row : Row := row245

theorem «row245/».row_at : table.get 245 = some «row245/».row := by kernel_rfl

/-- The nomm of `row245/`, as the dump has it. -/
noncomputable def «row245/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row245/».nomm_eq : nommOf store table «row245/».row.c = «row245/».nomm := by kernel_rfl

/-- **The first fact of `row245/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row245/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row245/».row.k x) :
    minkR lib gul t x (store.env «row245/».row.f) = nommG lib gul t x «row245/».nomm :=
  «row245/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row245/».row_at row245_checked gul t hx

/-- The row of `row252/`. -/
noncomputable abbrev «row252/».row : Row := row252

theorem «row252/».row_at : table.get 252 = some «row252/».row := by kernel_rfl

/-- The nomm of `row252/`, as the dump has it. -/
noncomputable def «row252/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row252/».nomm_eq : nommOf store table «row252/».row.c = «row252/».nomm := by kernel_rfl

/-- **The first fact of `row252/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row252/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row252/».row.k x) :
    minkR lib gul t x (store.env «row252/».row.f) = nommG lib gul t x «row252/».nomm :=
  «row252/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row252/».row_at row252_checked gul t hx

/-- the formula of row 252: None -/
noncomputable def formula252 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell252_formula : (bellAt store table 252).fol = formula252 := by kernel_rfl

/-- The row of `row253/`. -/
noncomputable abbrev «row253/».row : Row := row253

theorem «row253/».row_at : table.get 253 = some «row253/».row := by kernel_rfl

/-- The nomm of `row253/`, as the dump has it. -/
noncomputable def «row253/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2006)

theorem «row253/».nomm_eq : nommOf store table «row253/».row.c = «row253/».nomm := by kernel_rfl

/-- **The first fact of `row253/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row253/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row253/».row.k x) :
    minkR lib gul t x (store.env «row253/».row.f) = nommG lib gul t x «row253/».nomm :=
  «row253/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row253/».row_at row253_checked gul t hx

/-- the formula of row 253: None -/
noncomputable def formula253 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell253_formula : (bellAt store table 253).fol = formula253 := by kernel_rfl

/-- the formula of row 272: s15/gor/$ -/
noncomputable def formula272 : Noun := Pill.gor.battery

@[link_gen] theorem bell272_formula : (bellAt store table 272).fol = formula272 := by kernel_rfl

/-- the formula of row 333: s15/mor/$ -/
noncomputable def formula333 : Noun := Pill.mor.battery

@[link_gen] theorem bell333_formula : (bellAt store table 333).fol = formula333 := by kernel_rfl

/-- The row of `row262/`. -/
noncomputable abbrev «row262/».row : Row := row262

theorem «row262/».row_at : table.get 262 = some «row262/».row := by kernel_rfl

/-- The nomm of `row262/`, as the dump has it. -/
noncomputable def «row262/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 272).fol) (some (Prod.mk (bellAt store table 272) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 262).fol) (some (Prod.mk (bellAt store table 262) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 262).fol) (some (Prod.mk (bellAt store table 262) (Prod.mk none Sock.dunno))))))))

theorem «row262/».nomm_eq : nommOf store table «row262/».row.c = «row262/».nomm := by kernel_rfl

/-- **The first fact of `row262/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row262/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row262/».row.k x) :
    minkR lib gul t x (store.env «row262/».row.f) = nommG lib gul t x «row262/».nomm :=
  «row262/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row262/».row_at row262_checked gul t hx

/-- the formula of row 262: None -/
noncomputable def formula262 : Noun := Pill.by.get.loop

@[link_gen] theorem bell262_formula : (bellAt store table 262).fol = formula262 := by kernel_rfl

/-- The row of `row270/`. -/
noncomputable abbrev «row270/».row : Row := row270

theorem «row270/».row_at : table.get 270 = some «row270/».row := by kernel_rfl

/-- The nomm of `row270/`, as the dump has it. -/
noncomputable def «row270/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 149).fol) (some (Prod.mk (bellAt store table 149) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 270).fol) (some (Prod.mk (bellAt store table 270) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 270).fol) (some (Prod.mk (bellAt store table 270) (Prod.mk none Sock.dunno))))))

theorem «row270/».nomm_eq : nommOf store table «row270/».row.c = «row270/».nomm := by kernel_rfl

/-- **The first fact of `row270/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row270/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row270/».row.k x) :
    minkR lib gul t x (store.env «row270/».row.f) = nommG lib gul t x «row270/».nomm :=
  «row270/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row270/».row_at row270_checked gul t hx

/-- the formula of row 270: None -/
noncomputable def formula270 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell270_formula : (bellAt store table 270).fol = formula270 := by kernel_rfl

/-- The row of `row271/`. -/
noncomputable abbrev «row271/».row : Row := row271

theorem «row271/».row_at : table.get 271 = some «row271/».row := by kernel_rfl

/-- The nomm of `row271/`, as the dump has it. -/
noncomputable def «row271/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 148).fol) (some (Prod.mk (bellAt store table 148) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) (Prod.mk none Sock.dunno))))))

theorem «row271/».nomm_eq : nommOf store table «row271/».row.c = «row271/».nomm := by kernel_rfl

/-- **The first fact of `row271/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row271/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row271/».row.k x) :
    minkR lib gul t x (store.env «row271/».row.f) = nommG lib gul t x «row271/».nomm :=
  «row271/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row271/».row_at row271_checked gul t hx

/-- the formula of row 271: None -/
noncomputable def formula271 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell271_formula : (bellAt store table 271).fol = formula271 := by kernel_rfl

/-- The row of `row273/`. -/
noncomputable abbrev «row273/».row : Row := row273

theorem «row273/».row_at : table.get 273 = some «row273/».row := by kernel_rfl

/-- The nomm of `row273/`, as the dump has it. -/
noncomputable def «row273/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x283)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 337).fol) (some (Prod.mk (bellAt store table 337) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 273).fol) (some (Prod.mk (bellAt store table 273) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 273).fol) (some (Prod.mk (bellAt store table 273) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 338).fol) (some (Prod.mk (bellAt store table 338) (Prod.mk none Sock.dunno)))))))) (store.env 20634))))

theorem «row273/».nomm_eq : nommOf store table «row273/».row.c = «row273/».nomm := by kernel_rfl

/-- **The first fact of `row273/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row273/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row273/».row.k x) :
    minkR lib gul t x (store.env «row273/».row.f) = nommG lib gul t x «row273/».nomm :=
  «row273/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row273/».row_at row273_checked gul t hx

/-- the formula of row 273: None -/
noncomputable def formula273 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell273_formula : (bellAt store table 273).fol = formula273 := by kernel_rfl

/-- the formula of row 337: None -/
noncomputable def formula337 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x283)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell337_formula : (bellAt store table 337).fol = formula337 := by kernel_rfl

/-- the formula of row 338: None -/
noncomputable def formula338 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell338_formula : (bellAt store table 338).fol = formula338 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
