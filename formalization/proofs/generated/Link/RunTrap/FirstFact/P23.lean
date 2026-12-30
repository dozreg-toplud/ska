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

/-- The row of `row319/`. -/
noncomputable abbrev «row319/».row : Row := row319

theorem «row319/».row_at : table.get 319 = some «row319/».row := by kernel_rfl

/-- The nomm of `row319/`, as the dump has it. -/
noncomputable def «row319/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n2032 (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.purr.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 372).fol) (some (Prod.mk (bellAt store table 372) (Prod.mk none Sock.dunno)))))))

theorem «row319/».nomm_eq : nommOf store table «row319/».row.c = «row319/».nomm := by kernel_rfl

/-- **The first fact of `row319/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row319/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x (store.env «row319/».row.f) = nommG lib gul t x «row319/».nomm :=
  «row319/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row319/».row_at row319_checked gul t hx

/-- the formula of row 319: None -/
noncomputable def formula319 : Noun := (C (A 6) x945)

@[link_gen] theorem bell319_formula : (bellAt store table 319).fol = formula319 := by kernel_rfl

/-- the formula of row 372: s10/so/purr/$/^0/$ -/
noncomputable def formula372 : Noun := Pill.so.purr.loop

@[link_gen] theorem bell372_formula : (bellAt store table 372).fol = formula372 := by kernel_rfl

/-- The row of `row320/`. -/
noncomputable abbrev «row320/».row : Row := row320

theorem «row320/».row_at : table.get 320 = some «row320/».row := by kernel_rfl

/-- The nomm of `row320/`, as the dump has it. -/
noncomputable def «row320/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 232).fol) (some (Prod.mk (bellAt store table 232) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 232).fol) (some (Prod.mk (bellAt store table 232) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 120)) (Nomm.n6 (Nomm.n5 (Nomm.n0 4) (Nomm.n0 121)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 30) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 5))))) (Nomm.n0 0))))

theorem «row320/».nomm_eq : nommOf store table «row320/».row.c = «row320/».nomm := by kernel_rfl

/-- **The first fact of `row320/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row320/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row320/».row.k x) :
    minkR lib gul t x (store.env «row320/».row.f) = nommG lib gul t x «row320/».nomm :=
  «row320/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row320/».row_at row320_checked gul t hx

/-- the formula of row 320: None -/
noncomputable def formula320 : Noun := (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef (C (A 6) (C Pill.nh3c8e7557d37d (C (C (A 6) (C Pill.nhbbcaca505966 x786)) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell320_formula : (bellAt store table 320).fol = formula320 := by kernel_rfl

/-- The row of `row321/`. -/
noncomputable abbrev «row321/».row : Row := row321

theorem «row321/».row_at : table.get 321 = some «row321/».row := by kernel_rfl

/-- The nomm of `row321/`, as the dump has it. -/
noncomputable def «row321/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 233).fol) (some (Prod.mk (bellAt store table 233) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 233).fol) (some (Prod.mk (bellAt store table 233) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «row321/».nomm_eq : nommOf store table «row321/».row.c = «row321/».nomm := by kernel_rfl

/-- **The first fact of `row321/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row321/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row321/».row.k x) :
    minkR lib gul t x (store.env «row321/».row.f) = nommG lib gul t x «row321/».nomm :=
  «row321/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row321/».row_at row321_checked gul t hx

/-- the formula of row 321: None -/
noncomputable def formula321 : Noun := (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell321_formula : (bellAt store table 321).fol = formula321 := by kernel_rfl

/-- The row of `row327/`. -/
noncomputable abbrev «row327/».row : Row := row327

theorem «row327/».row_at : table.get 327 = some «row327/».row := by kernel_rfl

/-- The nomm of `row327/`, as the dump has it. -/
noncomputable def «row327/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 152).fol) (some (Prod.mk (bellAt store table 152) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 327).fol) (some (Prod.mk (bellAt store table 327) (Prod.mk none Sock.dunno))))))

theorem «row327/».nomm_eq : nommOf store table «row327/».row.c = «row327/».nomm := by kernel_rfl

/-- **The first fact of `row327/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row327/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row327/».row.k x) :
    minkR lib gul t x (store.env «row327/».row.f) = nommG lib gul t x «row327/».nomm :=
  «row327/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row327/».row_at row327_checked gul t hx

/-- the formula of row 327: None -/
noncomputable def formula327 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell327_formula : (bellAt store table 327).fol = formula327 := by kernel_rfl

/-- The row of `row333/`. -/
noncomputable abbrev «row333/».row : Row := row333

theorem «row333/».row_at : table.get 333 = some «row333/».row := by kernel_rfl

/-- The nomm of `row333/`, as the dump has it. -/
noncomputable def «row333/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 154).fol) (some (Prod.mk (bellAt store table 154) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 333).fol) (some (Prod.mk (bellAt store table 333) (Prod.mk none Sock.dunno))))))

theorem «row333/».nomm_eq : nommOf store table «row333/».row.c = «row333/».nomm := by kernel_rfl

/-- **The first fact of `row333/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row333/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row333/».row.k x) :
    minkR lib gul t x (store.env «row333/».row.f) = nommG lib gul t x «row333/».nomm :=
  «row333/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row333/».row_at row333_checked gul t hx

/-- the formula of row 333: None -/
noncomputable def formula333 : Noun := Pill.in.gas.loop

@[link_gen] theorem bell333_formula : (bellAt store table 333).fol = formula333 := by kernel_rfl

/-- The row of `row335/`. -/
noncomputable abbrev «row335/».row : Row := row335

theorem «row335/».row_at : table.get 335 = some «row335/».row := by kernel_rfl

/-- The nomm of `row335/`, as the dump has it. -/
noncomputable def «row335/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x288)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 374).fol) (some (Prod.mk (bellAt store table 374) (Prod.mk none Sock.dunno))))))

theorem «row335/».nomm_eq : nommOf store table «row335/».row.c = «row335/».nomm := by kernel_rfl

/-- **The first fact of `row335/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row335/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row335/».row.k x) :
    minkR lib gul t x (store.env «row335/».row.f) = nommG lib gul t x «row335/».nomm :=
  «row335/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row335/».row_at row335_checked gul t hx

/-- the formula of row 374: None -/
noncomputable def formula374 : Noun := (C (A 6) x288)

@[link_gen] theorem bell374_formula : (bellAt store table 374).fol = formula374 := by kernel_rfl

/-- The row of `row336/`. -/
noncomputable abbrev «row336/».row : Row := row336

theorem «row336/».row_at : table.get 336 = some «row336/».row := by kernel_rfl

/-- The nomm of `row336/`, as the dump has it. -/
noncomputable def «row336/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 56)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 332).fol) (some (Prod.mk (bellAt store table 332) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 59) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 336).fol) (some (Prod.mk (bellAt store table 336) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 336).fol) (some (Prod.mk (bellAt store table 336) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)))))

theorem «row336/».nomm_eq : nommOf store table «row336/».row.c = «row336/».nomm := by kernel_rfl

/-- **The first fact of `row336/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row336/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row336/».row.k x) :
    minkR lib gul t x (store.env «row336/».row.f) = nommG lib gul t x «row336/».nomm :=
  «row336/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row336/».row_at row336_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
