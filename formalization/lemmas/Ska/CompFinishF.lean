import lemmas.Ska.CompCond
import lemmas.Ska.CompStraightMap
import lemmas.Ska.CompSix

/-!
# The final pass with the whole of `+to-straight`

`finishLF` is `finishL` with `toStraightF`, the model of `+to-straight` that
tests for proxy registers and has the map path.  When the run leaves `cond`
empty and nothing is baked, `+to-straight` takes its renaming path, so
`finishLF` is `finishL` (`finishLF_eq`).  On the fragment `Frag6` the run
leaves `cond` empty (`runL_cond_frag6`), so the theorems proved of
`finishL` hold of `finishLF` (`finishLF_bellContract6`,
`six_crash_iffF`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The final pass of `member` in `+compile-scc-in`** for a function
alone in its SCC, as `finishL`, ending with the whole of `+to-straight`
on the proxy map the run left.

The input `nm` is the nomm that `+comp` receives, that is the output of
`+know` under the bake (the model has no `+know`).  The contract theorems
(`finishLF_bellContractP`, `crash_iffP`) ask of it only what can be checked
on that output: `nm.pure`, `Annot lib code (Fits bl.less) bl.fol nm`, a
shape (`FragP`), at most 255 `%6`, no baked registers and a normal cape.
`+know` supplies `Annot` of its output from `Annot` of its input when the
bake implies the code requirement (`know_annot_of_implies`), and the shape is
a property of the output's syntax.  No property of the folding itself is
used: a constant test is compiled like any other (`[1 0]` for `%pick` hops
to the yes block), and a constant part such as `[3 [1 1]]` is a nomm of
`Frag`.  The inputs that `+know` folds and this model does not were found
only on goals whose lazy need has forks, which no theorem here covers yet. -/
def finishLF (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (Straight Map) :=
  (runL nm (CGoalL.done : CGoalL S) [] gen0).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyL nedFinal less nex.th.there nex.laz g2).bind fun (_, g3) =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3).bind fun (_, g4) =>
          toStraightF g4.cond g4.blocks bak.1 nex.th.there

/-- **When the run leaves no proxy and nothing is baked, the final pass
is `finishL`.** -/
theorem finishLF_eq {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} (hbake : ∀ ned, bake ned = (ned, []))
    (hrun : ∀ nex g1, runL nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = some (nex, g1) →
      g1.cond = (gen0 : Gen Map).cond) :
    finishLF (S := S) (Map := Map) nm ord less bake = finishL (S := S) nm ord less bake := by
  unfold finishLF finishL
  cases h1 : runL nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) with
  | none => rfl
  | some p =>
    obtain ⟨nex, g1⟩ := p
    simp only [Option.bind_some]
    have c1 := hrun nex g1 h1
    split
    · rfl
    cases h2 : needOrdAllocRegs ord g1 with
    | none => rfl
    | some q =>
      obtain ⟨nedF, g2⟩ := q
      simp only [Option.bind_some, hbake, List.map_nil]
      have c2 := (kc_needOrdAllocRegs ord).keep g1 nedF g2 h2
      have hr := isRun_needOrdAllocRegs h2
      cases h3 : coerceLazyL nedF less nex.th.there nex.laz g2 with
      | none => rfl
      | some r =>
        obtain ⟨u, g3⟩ := r
        simp only [Option.bind_some]
        have c3 := (kc_coerceLazyL nedF less _ _).keep g2 u g3 h3
        cases h4 : addOps nex.th.there [] g3 with
        | none => rfl
        | some w =>
          obtain ⟨u4, g4⟩ := w
          simp only [Option.bind_some]
          have c4 := (KC.addOps' _ _).keep g3 u4 g4 h4
          apply toStraightF_eq _ hr
          intro k; rw [c4, c3, c2, c1]; exact HoonMap.get_empty k

theorem tagged_cond (g : Gen Map) (o : Nat) (region : List Nat) : (g.tagged o region).cond = g.cond := by
  unfold Gen.tagged; split <;> rfl

theorem emitted_cond (g : Gen Map) (b : Blob) : (g.emitted b).cond = g.cond := rfl

end Comp
end SkaModel
end Formalization
