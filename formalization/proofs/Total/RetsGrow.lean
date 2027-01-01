import proofs.Total.ShapeGrow

/-!
# The table of shapes of the driver only grows over a poke that adds code

`+rets-scc` at the SCC of every bell of the code table gives the driver its table of shapes (`drvRets`,
`proofs/Total/RetsDrv.lean`).  Over a poke that only adds code (`GrowS`: the code table keeps its entries) the table
made at the state before is inside the table made at the state behind, whatever `rets.cache` each of the two starts
from, as long as each has (RETS-GOOD) at its state.

* `drvRets_grow_sc`: the inclusion at any two readings of the classes (`SccT`), with the model of `+inlined` at the
  depth "number of bells of the code table".
* **`drvRets_grow`**: the inclusion at the tables of the instance (`tabX0`, `ordX`), the form of the equation of
  `RunAt` (`NeedKeeps.lean`).

Why it holds: a key `a` of the old table has code (`RetsGood.dom`), so it has code behind the poke and the new table
has an entry at it (`drvRets_has`); both tables are good at their state (`retsTab_good`), and two good tables at
tables that agree at the old bells (`retsTabs_scan`, `ShapeGrow.lean`: an old bell keeps its class, its nomm of
`+inlined` and its callees) give a bell one shape (`RetsGood.agree_tabs`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M]

/-- **The table of shapes of the driver at the old state is inside the one at the new state**, at any two readings
of the classes: the code table grows and keeps its old entries whole (`hold`); `rets` and `rets'` are two tables of
the state with (RETS-GOOD), each at its own state, with no relation between them. -/
theorem drvRets_grow_sc {lib : Lib} {L L' : LongB M} {j j' : JX M Regs} (hB : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hB' : InvB lib L') (hcov' : CallsCover L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    {sc sc' : Bell → List Bell} (hsc : SccT L.code sc) (hsc' : SccT L'.code sc')
    {rets rets' : M Bell Rets} (hg : RetsGoodX L j rets) (hg' : RetsGoodX L' j' rets') {rt rt' : RTbl}
    (h : drvRets (withInl (tab0X L j) (sccOrd (tab0X L j) sc) (fun _ => (Treap.tap L.code).length))
      (sccOrd (tab0X L j) sc) ((Treap.tap L.code).length + 1) (tapKeys L.code) (Treap.tap rets) = some rt)
    (h' : drvRets (withInl (tab0X L' j') (sccOrd (tab0X L' j') sc') (fun _ => (Treap.tap L'.code).length))
      (sccOrd (tab0X L' j') sc') ((Treap.tap L'.code).length + 1) (tapKeys L'.code) (Treap.tap rets') = some rt') :
    ∀ a v, Drv.get rt a = some v → Drv.get rt' a = some v := by
  have hs : SccIs L.code sc := sccT_is hsc
  have hs' : SccIs L'.code sc' := sccT_is hsc'
  have e : withInl (tab0X L j) (sccOrd (tab0X L j) sc) (fun _ => (Treap.tap L.code).length) = tabRk L j sc :=
    withInl_const hB hcov hs _ _ (Nat.le_refl _)
  have e' : withInl (tab0X L' j') (sccOrd (tab0X L' j') sc') (fun _ => (Treap.tap L'.code).length) =
      tabRk L' j' sc' :=
    withInl_const hB' hcov' hs' _ _ (Nat.le_refl _)
  rw [e] at h
  rw [e'] at h'
  have hK := kidRank_rk (j := j) hB hcov hs
  have hK' := kidRank_rk (j := j') hB' hcov' hs'
  have hbs : ∀ b, b ∈ tapKeys L.code → ∃ m, realOf L.code b = some m := fun _ hb => tapKeys_code.mp hb
  have hbs' : ∀ b, b ∈ tapKeys L'.code → ∃ m, realOf L'.code b = some m := fun _ hb => tapKeys_code.mp hb
  obtain ⟨hgood, -, -⟩ := retsTab_good hK (allSccs_cls hK hbs) (hg _ hsc) h
  obtain ⟨hgood', -, -⟩ := retsTab_good hK' (allSccs_cls hK' hbs') (hg' _ hsc') h'
  intro a v hv
  have hv1 : rget rt a = some v := by rw [rget_eq_get]; exact hv
  have hDa : ∃ m, realOf L.code a = some m := hgood.dom a (by unfold RetsHas; rw [hv1]; rfl)
  obtain ⟨w, hw⟩ := (drvRets_has hK' hbs' (hg' _ hsc') h' (tapKeys_code.mpr (realOf_old hold a hDa))).1
  have hw1 : rget rt' a = some w := by rw [rget_eq_get]; exact hw
  rw [hw]
  exact congrArg some
    (RetsGood.agree_tabs hK (retsTabs_scan hB hcov hin hB' hcov' hold hsc hsc') (realOf_old hold) hK'
      (fun _ _ hm _ hc => retsKids_inl hm hc) hgood hgood' hv1 hw1).symm

/-- **The table of shapes of the driver only grows over a poke that adds code**, at the tables of the instance (the
equation of `RunAt`): over `GrowS` with the scan invariants at both states, `rets` with (RETS-GOOD) at the old state
and `rets'` with (RETS-GOOD) at the new one, every entry of the table `+rets-scc` gives at the old state from `rets`
is an entry of the table it gives at the new state from `rets'`. -/
theorem drvRets_grow {lib : Lib} {L L' : LongB M} {j j' : JX M Regs} {sccs sccs' : M Bell (M Bell Unit)}
    {scc scc' : M Bell Unit} (hB : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hB' : InvB lib L') (hcov' : CallsCover L'.code) (_hin' : CallsIn L'.code) (hG : GrowS L j L' j')
    (hsc : SccT L.code (sccX sccFuelX L sccs scc)) (hsc' : SccT L'.code (sccX sccFuelX L' sccs' scc'))
    {rets rets' : M Bell Rets} (hg : RetsGoodX L j rets) (hg' : RetsGoodX L' j' rets') {rt rt' : RTbl}
    (h : drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (tapKeys L.code) (Treap.tap rets) = some rt)
    (h' : drvRets (tabX0 sccFuelX L' j' sccs' scc') (ordX sccFuelX L' j' sccs' scc')
      ((Treap.tap L'.code).length + 1) (tapKeys L'.code) (Treap.tap rets') = some rt') :
    ∀ a v, Drv.get rt a = some v → Drv.get rt' a = some v :=
  drvRets_grow_sc hB hcov hin hB' hcov' hG.code hsc hsc' hg hg' h h'

end Formalization.SkaModel.Total
