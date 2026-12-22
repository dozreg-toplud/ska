import lemmas.Fin.FinShapeIds

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The fork join: `+fork-sure` against the goal that `+run-shape` hands to both branches (track FIN, run twelve)

At `%6` under a goal `[%next laz]` whose `laz` has no entry, `+run` forks the sure need (`+fork-sure`, Hoon's
`+fork-need`): the two branches get two needs of the shape of the goal's need, with fresh registers, and the
looks of the goal; a join block is emitted.  `+run-shape` hands the goal itself to both branches (`sixBranch`).

`forkNeedGo_ord`: both needs that `+fork-need` makes have the shape of the need.  `fork_rel`: where the goal of
`+run-shape` is related by blocks to the goal of `+run`, it is related to both forked goals, and `+fork-sure`
makes one block (the join).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

theorem re_inv {g g' : Gen TM} {r : Nat} (h : re g = some (r, g')) : g'.bo = g.bo := by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (r, g') := h
  cases h'
  rfl

theorem emir_inv {o : Nat} {b : Blob} {g g' : Gen TM} {u : Unit} (h : emir o b g = some (u, g')) :
    g'.bo = g.bo := by
  have h' : some ((), if g.drop = true then g else ({ g with blocks := HoonMap.put g.blocks o b } : Gen TM)) =
      some (u, g') := h
  cases h'
  split <;> rfl

theorem pureC_inv {α : Type} {a b : α} {g g' : Gen TM} (h : (pure a : CM TM α) g = some (b, g')) :
    a = b ∧ g = g' := by
  have h' : some (a, g) = some (b, g') := h
  cases h'
  exact ⟨rfl, rfl⟩

/-- **Both needs of `+fork-need` have the shape of the need**, and the walk makes no block. -/
theorem forkNeedGo_ord : ∀ (n : Need) {g g' : Gen TM} {n0 n1 : Need},
    forkNeedGo n g = some ((n0, n1), g') →
    needToOrd n0 = needToOrd n ∧ needToOrd n1 = needToOrd n ∧ g'.bo = g.bo
  | Need.none, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨e, rfl⟩ := pureC_inv h
    cases e
    exact ⟨rfl, rfl, rfl⟩
  | Need.this _, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨r0, g1, e1, h⟩ := bindC_some h
    obtain ⟨r1, g2, e2, h⟩ := bindC_some h
    obtain ⟨e, rfl⟩ := pureC_inv h
    cases e
    exact ⟨rfl, rfl, by rw [re_inv e2, re_inv e1]⟩
  | Need.pair p q, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨e, rfl⟩ := pureC_inv h
    cases e
    obtain ⟨a1, a2, a3⟩ := forkNeedGo_ord p e1
    obtain ⟨b1, b2, b3⟩ := forkNeedGo_ord q e2
    exact ⟨by simp only [needToOrd, a1, b1], by simp only [needToOrd, a2, b2], by rw [b3, a3]⟩
  | Need.both _ p q, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨r0, g01, e01, h⟩ := bindC_some h
    obtain ⟨r1, g02, e02, h⟩ := bindC_some h
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨e, rfl⟩ := pureC_inv h
    cases e
    obtain ⟨a1, a2, a3⟩ := forkNeedGo_ord p e1
    obtain ⟨b1, b2, b3⟩ := forkNeedGo_ord q e2
    exact ⟨by simp only [needToOrd, a1, b1], by simp only [needToOrd, a2, b2],
      by rw [b3, a3, re_inv e02, re_inv e01]⟩
  | Need.lax _ _ p q, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨k0, g001, e001, h⟩ := bindC_some h
    obtain ⟨k1, g002, e002, h⟩ := bindC_some h
    obtain ⟨r0, g01, e01, h⟩ := bindC_some h
    obtain ⟨r1, g02, e02, h⟩ := bindC_some h
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨e, rfl⟩ := pureC_inv h
    cases e
    obtain ⟨a1, a2, a3⟩ := forkNeedGo_ord p e1
    obtain ⟨b1, b2, b3⟩ := forkNeedGo_ord q e2
    exact ⟨by simp only [needToOrd, a1, b1], by simp only [needToOrd, a2, b2],
      by rw [b3, a3, re_inv e02, re_inv e01, re_inv e002, re_inv e001]⟩

/-- `+fork-need`: the two needs have the shape of the need, and one block (the join) is made. -/
theorem forkNeed_ord {n n0 n1 : Need} {o o0 o1 : Nat} {g g' : Gen TM}
    (h : forkNeed n o o0 o1 g = some ((n0, n1), g')) :
    needToOrd n0 = needToOrd n ∧ needToOrd n1 = needToOrd n ∧ g'.bo = g.bo + 1 := by
  simp only [forkNeed] at h
  obtain ⟨⟨m0, m1⟩, g1, e1, h⟩ := bindC_some h
  obtain ⟨barg, g2, e2, h⟩ := bindC_some h
  obtain ⟨u1, g3, e3, h⟩ := bindC_some h
  obtain ⟨u2, g4, e4, h⟩ := bindC_some h
  obtain ⟨e, rfl⟩ := pureC_inv h
  cases e
  obtain ⟨a1, a2, a3⟩ := forkNeedGo_ord n e1
  exact ⟨a1, a2, by rw [emir_inv e4, emir_inv e3, (emit_inv e2).2, a3]⟩

/-- **The fork join.**  The goal of `+run-shape` at `%6`, related by blocks to the goal of `+run` (neither has
an entry), is related to both goals that `+fork-sure` makes for the branches; `+fork-sure` makes one block. -/
theorem fork_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {s : SureO LS} {sur s0 s1 : Sure LS}
    {o o0 o1 : Nat} {g g' : Gen TM} (hR : RelB sofs sofp ρ ⟨s, []⟩ ⟨sur, []⟩)
    (hrun : forkSure sur o o0 o1 g = some ((s0, s1), g')) :
    RelB sofs sofp ρ ⟨s, []⟩ ⟨s0, []⟩ ∧ RelB sofs sofp ρ ⟨s, []⟩ ⟨s1, []⟩ ∧ g'.bo = g.bo + 1 := by
  simp only [forkSure] at hrun
  obtain ⟨⟨m0, m1⟩, g1, e1, h⟩ := bindC_some hrun
  obtain ⟨e, rfl⟩ := pureC_inv h
  cases e
  obtain ⟨a1, a2, a3⟩ := forkNeed_ord e1
  exact ⟨⟨hR.ned.trans a1.symm, hR.lok, BlkE.nil⟩, ⟨hR.ned.trans a2.symm, hR.lok, BlkE.nil⟩, a3⟩

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.forkNeedGo_ord
#print axioms Formalization.SkaModel.RunSpec.Drv.fork_rel
