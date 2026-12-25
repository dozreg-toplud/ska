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

/-- The row of `s6/comp/$/meet-lax/$`. -/
noncomputable abbrev «s6/comp/$/meet-lax/$».row : Row := row175

theorem «s6/comp/$/meet-lax/$».row_at : table.get 175 = some «s6/comp/$/meet-lax/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-lax/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-lax/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n1726 (Nomm.n0 0))

theorem «s6/comp/$/meet-lax/$».nomm_eq : nommOf store table «s6/comp/$/meet-lax/$».row.c = «s6/comp/$/meet-lax/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-lax/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-lax/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-lax/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-lax/$».row.f) = nommG lib gul t x «s6/comp/$/meet-lax/$».nomm :=
  «s6/comp/$/meet-lax/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-lax/$».row_at row175_checked gul t hx

/-- the formula of row 169: s6/comp/$/meet/$ -/
noncomputable def formula169 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x884) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x885))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x892))))))))

@[link_gen] theorem bell169_formula : (bellAt store table 169).fol = formula169 := by kernel_rfl

/-- the formula of row 175: s6/comp/$/meet-lax/$ -/
noncomputable def formula175 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x900))) (C (A 0) (A 0)))))

@[link_gen] theorem bell175_formula : (bellAt store table 175).fol = formula175 := by kernel_rfl

/-- The row of `s6/comp/$/whole-into/$`. -/
noncomputable abbrev «s6/comp/$/whole-into/$».row : Row := row177

theorem «s6/comp/$/whole-into/$».row_at : table.get 177 = some «s6/comp/$/whole-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-into/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n11d 1851876717 (Nomm.n1 (A 478996186023041499621495)) (Nomm.n0 0) (store.env 2)) n1744)

theorem «s6/comp/$/whole-into/$».nomm_eq : nommOf store table «s6/comp/$/whole-into/$».row.c = «s6/comp/$/whole-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-into/$».row.f) = nommG lib gul t x «s6/comp/$/whole-into/$».nomm :=
  «s6/comp/$/whole-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-into/$».row_at row177_checked gul t hx

/-- the formula of row 177: s6/comp/$/whole-into/$ -/
noncomputable def formula177 : Noun := (C (A 6) x907)

@[link_gen] theorem bell177_formula : (bellAt store table 177).fol = formula177 := by kernel_rfl

/-- The row of `s6/comp/$/meet/$`. -/
noncomputable abbrev «s6/comp/$/meet/$».row : Row := row169

theorem «s6/comp/$/meet/$».row_at : table.get 169 = some «s6/comp/$/meet/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 54)) (Nomm.n0 30) n1771)

theorem «s6/comp/$/meet/$».nomm_eq : nommOf store table «s6/comp/$/meet/$».row.c = «s6/comp/$/meet/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet/$».row.f) = nommG lib gul t x «s6/comp/$/meet/$».nomm :=
  «s6/comp/$/meet/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet/$».row_at row169_checked gul t hx

/-- The row of `s6/comp/$/lazy-soft-ok/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lazy-soft-ok/$/^0/$».row : Row := row382

theorem «s6/comp/$/lazy-soft-ok/$/^0/$».row_at : table.get 382 = some «s6/comp/$/lazy-soft-ok/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-soft-ok/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-soft-ok/$/^0/$».nomm : Nomm := (Nomm.n6 n1772 (Nomm.n1 (A 0)) n1775)

theorem «s6/comp/$/lazy-soft-ok/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lazy-soft-ok/$/^0/$».row.c = «s6/comp/$/lazy-soft-ok/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-soft-ok/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-soft-ok/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-soft-ok/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-soft-ok/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-soft-ok/$/^0/$».nomm :=
  «s6/comp/$/lazy-soft-ok/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-soft-ok/$/^0/$».row_at row382_checked gul t hx

/-- the formula of row 382: s6/comp/$/lazy-soft-ok/$/^0/$ -/
noncomputable def formula382 : Noun := (C (A 6) x909)

@[link_gen] theorem bell382_formula : (bellAt store table 382).fol = formula382 := by kernel_rfl

/-- The row of `s6/comp/$/lazy-soft-ok/$`. -/
noncomputable abbrev «s6/comp/$/lazy-soft-ok/$».row : Row := row151

theorem «s6/comp/$/lazy-soft-ok/$».row_at : table.get 151 = some «s6/comp/$/lazy-soft-ok/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-soft-ok/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-soft-ok/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x909)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 251).fol) (some (Prod.mk (bellAt store table 251) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/lazy-soft-ok/$».nomm_eq : nommOf store table «s6/comp/$/lazy-soft-ok/$».row.c = «s6/comp/$/lazy-soft-ok/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-soft-ok/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-soft-ok/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-soft-ok/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-soft-ok/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-soft-ok/$».nomm :=
  «s6/comp/$/lazy-soft-ok/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-soft-ok/$».row_at row151_checked gul t hx

/-- the formula of row 151: s6/comp/$/lazy-soft-ok/$ -/
noncomputable def formula151 : Noun := (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) (C (A 6) x909)) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell151_formula : (bellAt store table 151).fol = formula151 := by kernel_rfl

/-- the formula of row 251: s15/levy/$ -/
noncomputable def formula251 : Noun := Pill.levy.battery

@[link_gen] theorem bell251_formula : (bellAt store table 251).fol = formula251 := by kernel_rfl

/-- The row of `s6/uni-need-ord/$`. -/
noncomputable abbrev «s6/uni-need-ord/$».row : Row := row255

theorem «s6/uni-need-ord/$».row_at : table.get 255 = some «s6/uni-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/uni-need-ord/$`, as the dump has it. -/
noncomputable def «s6/uni-need-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 12) n1785)

theorem «s6/uni-need-ord/$».nomm_eq : nommOf store table «s6/uni-need-ord/$».row.c = «s6/uni-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/uni-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/uni-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/uni-need-ord/$».row.f) = nommG lib gul t x «s6/uni-need-ord/$».nomm :=
  «s6/uni-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/uni-need-ord/$».row_at row255_checked gul t hx

/-- the formula of row 255: s6/uni-need-ord/$ -/
noncomputable def formula255 : Noun := (C (A 6) x918)

@[link_gen] theorem bell255_formula : (bellAt store table 255).fol = formula255 := by kernel_rfl

/-- the formula of row 330: None -/
noncomputable def formula330 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x910)))

@[link_gen] theorem bell330_formula : (bellAt store table 330).fol = formula330 := by kernel_rfl

/-- the formula of row 331: None -/
noncomputable def formula331 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell331_formula : (bellAt store table 331).fol = formula331 := by kernel_rfl

/-- the formula of row 332: None -/
noncomputable def formula332 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell332_formula : (bellAt store table 332).fol = formula332 := by kernel_rfl

/-- the formula of row 333: None -/
noncomputable def formula333 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell333_formula : (bellAt store table 333).fol = formula333 := by kernel_rfl

/-- The row of `s6/lazy-want/$/^0/$`. -/
noncomputable abbrev «s6/lazy-want/$/^0/$».row : Row := row381

theorem «s6/lazy-want/$/^0/$».row_at : table.get 381 = some «s6/lazy-want/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-want/$/^0/$`, as the dump has it. -/
noncomputable def «s6/lazy-want/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x918)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x879)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x735)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 521287272613397182259271341728687470) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 230) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 84).fol) (some (Prod.mk (bellAt store table 84) (Prod.mk none Sock.dunno))))))) (Nomm.n0 231)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 249).fol) (some (Prod.mk (bellAt store table 249) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) (Prod.mk none Sock.dunno))))))

theorem «s6/lazy-want/$/^0/$».nomm_eq : nommOf store table «s6/lazy-want/$/^0/$».row.c = «s6/lazy-want/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-want/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-want/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-want/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-want/$/^0/$».row.f) = nommG lib gul t x «s6/lazy-want/$/^0/$».nomm :=
  «s6/lazy-want/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-want/$/^0/$».row_at row381_checked gul t hx

/-- the formula of row 381: s6/lazy-want/$/^0/$ -/
noncomputable def formula381 : Noun := (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x919 (C (A 0) (A 2))))))))

@[link_gen] theorem bell381_formula : (bellAt store table 381).fol = formula381 := by kernel_rfl

/-- The row of `s6/lazy-want/$`. -/
noncomputable abbrev «s6/lazy-want/$».row : Row := row150

theorem «s6/lazy-want/$».row_at : table.get 150 = some «s6/lazy-want/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-want/$`, as the dump has it. -/
noncomputable def «s6/lazy-want/$».nomm : Nomm := (Nomm.n7 n1795 n1796)

theorem «s6/lazy-want/$».nomm_eq : nommOf store table «s6/lazy-want/$».row.c = «s6/lazy-want/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-want/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-want/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-want/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-want/$».row.f) = nommG lib gul t x «s6/lazy-want/$».nomm :=
  «s6/lazy-want/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-want/$».row_at row150_checked gul t hx

/-- the formula of row 150: s6/lazy-want/$ -/
noncomputable def formula150 : Noun := (C (A 8) x921)

@[link_gen] theorem bell150_formula : (bellAt store table 150).fol = formula150 := by kernel_rfl

/-- the formula of row 250: s15/roll/$ -/
noncomputable def formula250 : Noun := Pill.roll.battery

@[link_gen] theorem bell250_formula : (bellAt store table 250).fol = formula250 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
