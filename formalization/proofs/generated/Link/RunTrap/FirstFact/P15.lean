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

/-- The row of `s6/comp/$/crash-need/$`. -/
noncomputable abbrev «s6/comp/$/crash-need/$».row : Row := row120

theorem «s6/comp/$/crash-need/$».row_at : table.get 120 = some «s6/comp/$/crash-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/crash-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/crash-need/$».nomm : Nomm := (Nomm.n7 n1533 n1547)

theorem «s6/comp/$/crash-need/$».nomm_eq : nommOf store table «s6/comp/$/crash-need/$».row.c = «s6/comp/$/crash-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/crash-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/crash-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/crash-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/crash-need/$».row.f) = nommG lib gul t x «s6/comp/$/crash-need/$».nomm :=
  «s6/comp/$/crash-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/crash-need/$».row_at row120_checked gul t hx

/-- the formula of row 120: s6/comp/$/crash-need/$ -/
noncomputable def formula120 : Noun := (C (A 8) (C (C (A 8) (C Pill.comp.hdd729f2b546f Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) x867) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C Pill.comp.ha5658211f050 x868)) (C (A 11) x872))))))))

@[link_gen] theorem bell120_formula : (bellAt store table 120).fol = formula120 := by kernel_rfl

/-- the formula of row 237: s15/murn/$ -/
noncomputable def formula237 : Noun := Pill.murn.battery

@[link_gen] theorem bell237_formula : (bellAt store table 237).fol = formula237 := by kernel_rfl

/-- The row of `s6/comp/$/mede/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mede/$/^0/$/^0/$».row : Row := row121

theorem «s6/comp/$/mede/$/^0/$/^0/$».row_at : table.get 121 = some «s6/comp/$/mede/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mede/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mede/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 56)) (Nomm.n0 8190) n1572)

theorem «s6/comp/$/mede/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mede/$/^0/$/^0/$».row.c = «s6/comp/$/mede/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mede/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mede/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mede/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mede/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mede/$/^0/$/^0/$».nomm :=
  «s6/comp/$/mede/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mede/$/^0/$/^0/$».row_at row121_checked gul t hx

/-- the formula of row 121: s6/comp/$/mede/$/^0/$/^0/$ -/
noncomputable def formula121 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x860)))))

@[link_gen] theorem bell121_formula : (bellAt store table 121).fol = formula121 := by kernel_rfl

/-- The row of `s6/comp/$/mede/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mede/$/^0/$».row : Row := row122

theorem «s6/comp/$/mede/$/^0/$».row_at : table.get 122 = some «s6/comp/$/mede/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mede/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mede/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 27) (Nomm.n0 1)) n1581)

theorem «s6/comp/$/mede/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mede/$/^0/$».row.c = «s6/comp/$/mede/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mede/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mede/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mede/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mede/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mede/$/^0/$».nomm :=
  «s6/comp/$/mede/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mede/$/^0/$».row_at row122_checked gul t hx

/-- The row of `s6/comp/$/mede/$`. -/
noncomputable abbrev «s6/comp/$/mede/$».row : Row := row123

theorem «s6/comp/$/mede/$».row_at : table.get 123 = some «s6/comp/$/mede/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mede/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mede/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1584)

theorem «s6/comp/$/mede/$».nomm_eq : nommOf store table «s6/comp/$/mede/$».row.c = «s6/comp/$/mede/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mede/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mede/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mede/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mede/$».row.f) = nommG lib gul t x «s6/comp/$/mede/$».nomm :=
  «s6/comp/$/mede/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mede/$».row_at row123_checked gul t hx

/-- The row of `s6/comp/$/collapse-lazy-atom/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/collapse-lazy-atom/$/^0/$».row : Row := row124

theorem «s6/comp/$/collapse-lazy-atom/$/^0/$».row_at : table.get 124 = some «s6/comp/$/collapse-lazy-atom/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/collapse-lazy-atom/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/collapse-lazy-atom/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 27) (Nomm.n0 1)) n1609)

theorem «s6/comp/$/collapse-lazy-atom/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/collapse-lazy-atom/$/^0/$».row.c = «s6/comp/$/collapse-lazy-atom/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/collapse-lazy-atom/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/collapse-lazy-atom/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/collapse-lazy-atom/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/collapse-lazy-atom/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/collapse-lazy-atom/$/^0/$».nomm :=
  «s6/comp/$/collapse-lazy-atom/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/collapse-lazy-atom/$/^0/$».row_at row124_checked gul t hx

/-- The row of `s6/comp/$/collapse-lazy-atom/$`. -/
noncomputable abbrev «s6/comp/$/collapse-lazy-atom/$».row : Row := row125

theorem «s6/comp/$/collapse-lazy-atom/$».row_at : table.get 125 = some «s6/comp/$/collapse-lazy-atom/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/collapse-lazy-atom/$`, as the dump has it. -/
noncomputable def «s6/comp/$/collapse-lazy-atom/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) n1632 (Nomm.n0 0))

theorem «s6/comp/$/collapse-lazy-atom/$».nomm_eq : nommOf store table «s6/comp/$/collapse-lazy-atom/$».row.c = «s6/comp/$/collapse-lazy-atom/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/collapse-lazy-atom/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/collapse-lazy-atom/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/collapse-lazy-atom/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/collapse-lazy-atom/$».row.f) = nommG lib gul t x «s6/comp/$/collapse-lazy-atom/$».nomm :=
  «s6/comp/$/collapse-lazy-atom/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/collapse-lazy-atom/$».row_at row125_checked gul t hx

/-- The row of `s6/look-ord/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/look-ord/$/^0/$/^0/$».row : Row := row126

theorem «s6/look-ord/$/^0/$/^0/$».row_at : table.get 126 = some «s6/look-ord/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/look-ord/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/look-ord/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 58)) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n0 29)) n1640)

theorem «s6/look-ord/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/look-ord/$/^0/$/^0/$».row.c = «s6/look-ord/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/look-ord/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/look-ord/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/look-ord/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/look-ord/$/^0/$/^0/$».nomm :=
  «s6/look-ord/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/look-ord/$/^0/$/^0/$».row_at row126_checked gul t hx

/-- the formula of row 126: s6/look-ord/$/^0/$/^0/$ -/
noncomputable def formula126 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x873) (C (A 8) x875))))))

@[link_gen] theorem bell126_formula : (bellAt store table 126).fol = formula126 := by kernel_rfl

/-- The row of `s6/look-ord/$/^0/$`. -/
noncomputable abbrev «s6/look-ord/$/^0/$».row : Row := row127

theorem «s6/look-ord/$/^0/$».row_at : table.get 127 = some «s6/look-ord/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/look-ord/$/^0/$`, as the dump has it. -/
noncomputable def «s6/look-ord/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x873) (C (A 8) x875))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 126).fol) (some (Prod.mk (bellAt store table 126) (Prod.mk none Sock.dunno)))))))

theorem «s6/look-ord/$/^0/$».nomm_eq : nommOf store table «s6/look-ord/$/^0/$».row.c = «s6/look-ord/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/look-ord/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/look-ord/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/look-ord/$/^0/$».row.f) = nommG lib gul t x «s6/look-ord/$/^0/$».nomm :=
  «s6/look-ord/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/look-ord/$/^0/$».row_at row127_checked gul t hx

/-- the formula of row 127: s6/look-ord/$/^0/$ -/
noncomputable def formula127 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x876))

@[link_gen] theorem bell127_formula : (bellAt store table 127).fol = formula127 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
