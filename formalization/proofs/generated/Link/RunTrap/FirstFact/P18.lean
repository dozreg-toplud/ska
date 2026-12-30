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

/-- The row of `s6/lax-ord/$`. -/
noncomputable abbrev «s6/lax-ord/$».row : Row := row144

theorem «s6/lax-ord/$».row_at : table.get 144 = some «s6/lax-ord/$».row := by kernel_rfl

/-- The nomm of `s6/lax-ord/$`, as the dump has it. -/
noncomputable def «s6/lax-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n0 12) n1845)

theorem «s6/lax-ord/$».nomm_eq : nommOf store table «s6/lax-ord/$».row.c = «s6/lax-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lax-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lax-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lax-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/lax-ord/$».row.f) = nommG lib gul t x «s6/lax-ord/$».nomm :=
  «s6/lax-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lax-ord/$».row_at row144_checked gul t hx

/-- the formula of row 144: s6/lax-ord/$ -/
noncomputable def formula144 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x930))))

@[link_gen] theorem bell144_formula : (bellAt store table 144).fol = formula144 := by kernel_rfl

/-- The row of `s6/comp/$/lerf/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lerf/$/^0/$».row : Row := row145

theorem «s6/comp/$/lerf/$/^0/$».row_at : table.get 145 = some «s6/comp/$/lerf/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lerf/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lerf/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 27) (Nomm.n0 1)) n1866)

theorem «s6/comp/$/lerf/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lerf/$/^0/$».row.c = «s6/comp/$/lerf/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lerf/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lerf/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lerf/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lerf/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lerf/$/^0/$».nomm :=
  «s6/comp/$/lerf/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lerf/$/^0/$».row_at row145_checked gul t hx

/-- The row of `s6/comp/$/lerf/$`. -/
noncomputable abbrev «s6/comp/$/lerf/$».row : Row := row146

theorem «s6/comp/$/lerf/$».row_at : table.get 146 = some «s6/comp/$/lerf/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lerf/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lerf/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n10 2 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 50)) (Nomm.n0 1)) n1884)

theorem «s6/comp/$/lerf/$».nomm_eq : nommOf store table «s6/comp/$/lerf/$».row.c = «s6/comp/$/lerf/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lerf/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lerf/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lerf/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lerf/$».row.f) = nommG lib gul t x «s6/comp/$/lerf/$».nomm :=
  «s6/comp/$/lerf/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lerf/$».row_at row146_checked gul t hx

/-- The row of `s6/comp/$/sect/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^0/$».row : Row := row147

theorem «s6/comp/$/sect/$/^0/$».row_at : table.get 147 = some «s6/comp/$/sect/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lien.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852139884) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 247).fol) (some (Prod.mk (bellAt store table 247) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sect/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^0/$».row.c = «s6/comp/$/sect/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^0/$».nomm :=
  «s6/comp/$/sect/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^0/$».row_at row147_checked gul t hx

/-- the formula of row 147: s6/comp/$/sect/$/^0/$ -/
noncomputable def formula147 : Noun := (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell147_formula : (bellAt store table 147).fol = formula147 := by kernel_rfl

/-- the formula of row 247: s15/lien/$ -/
noncomputable def formula247 : Noun := Pill.lien.battery

@[link_gen] theorem bell247_formula : (bellAt store table 247).fol = formula247 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$/^2/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^2/$».row : Row := row148

theorem «s6/comp/$/sect/$/^2/$».row_at : table.get 148 = some «s6/comp/$/sect/$/^2/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^2/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 7 (Nomm.n0 13) (Nomm.n0 1)) n1896)

theorem «s6/comp/$/sect/$/^2/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^2/$».row.c = «s6/comp/$/sect/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^2/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^2/$».nomm :=
  «s6/comp/$/sect/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^2/$».row_at row148_checked gul t hx

/-- the formula of row 148: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula148 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x932))))))

@[link_gen] theorem bell148_formula : (bellAt store table 148).fol = formula148 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$/^4/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^4/$».row : Row := row149

theorem «s6/comp/$/sect/$/^4/$».row_at : table.get 149 = some «s6/comp/$/sect/$/^4/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^4/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^4/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 7 (Nomm.n0 13) (Nomm.n0 1)) n1910)

theorem «s6/comp/$/sect/$/^4/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^4/$».row.c = «s6/comp/$/sect/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^4/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^4/$».nomm :=
  «s6/comp/$/sect/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^4/$».row_at row149_checked gul t hx

/-- the formula of row 149: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula149 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x934))))))

@[link_gen] theorem bell149_formula : (bellAt store table 149).fol = formula149 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$`. -/
noncomputable abbrev «s6/comp/$/sect/$».row : Row := row150

theorem «s6/comp/$/sect/$».row_at : table.get 150 = some «s6/comp/$/sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 222)) n1964 (Nomm.n0 0))

theorem «s6/comp/$/sect/$».nomm_eq : nommOf store table «s6/comp/$/sect/$».row.c = «s6/comp/$/sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$».nomm :=
  «s6/comp/$/sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$».row_at row150_checked gul t hx

/-- the formula of row 192: None -/
noncomputable def formula192 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell192_formula : (bellAt store table 192).fol = formula192 := by kernel_rfl

/-- the formula of row 193: None -/
noncomputable def formula193 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell193_formula : (bellAt store table 193).fol = formula193 := by kernel_rfl

/-- the formula of row 194: None -/
noncomputable def formula194 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell194_formula : (bellAt store table 194).fol = formula194 := by kernel_rfl

/-- the formula of row 195: None -/
noncomputable def formula195 : Noun := Pill.by.dif.battery

@[link_gen] theorem bell195_formula : (bellAt store table 195).fol = formula195 := by kernel_rfl

/-- the formula of row 196: None -/
noncomputable def formula196 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell196_formula : (bellAt store table 196).fol = formula196 := by kernel_rfl

/-- the formula of row 197: None -/
noncomputable def formula197 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell197_formula : (bellAt store table 197).fol = formula197 := by kernel_rfl

/-- The row of `row153/`. -/
noncomputable abbrev «row153/».row : Row := row153

theorem «row153/».row_at : table.get 153 = some «row153/».row := by kernel_rfl

/-- The nomm of `row153/`, as the dump has it. -/
noncomputable def «row153/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row153/».nomm_eq : nommOf store table «row153/».row.c = «row153/».nomm := by kernel_rfl

/-- **The first fact of `row153/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row153/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row153/».row.k x) :
    minkR lib gul t x (store.env «row153/».row.f) = nommG lib gul t x «row153/».nomm :=
  «row153/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row153/».row_at row153_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
