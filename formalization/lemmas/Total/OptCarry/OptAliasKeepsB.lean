import lemmas.Total.OptCarry.OptAliasBack
import lemmas.Ska.AnaInv

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasKeepsB.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# `KeepsB` for the model of `+alias`

**`alias_keeps_of`**: under the driver's invariant (`DInvS` of the blocks,
`TopoInvR` of `topo` and `rev`) and a `pick` that picks a member of its list,
the blocks `g.new` of the walk of `+alias` over `topo` keep the code
(`Keeps c (withBlocks c g.new)`).  At the entry the two configurations are
related (`alias_entry`: the same register file, `old` the identity at the
start of the walk, so `AKept` and presence are trivial), in the live mode at
place `0` of block `0`, or in the pending mode when block `0` has parameters
(both stuck).  Then the forward simulation (`alias_fwd`) gives every end of
the code before to the code after, and the backward one (`alias_bwd`, to the
normal form, with `alias_bwd_end`) every end of the code after to the code
before; `alias_reads`, `alias_args`, `alias_local` give `EntryOK` of the code
after.

**`alias_keepsB`**: `KeepsB bl bl'` for `aliasM pick n bl rev topo = some (f, bl')`,
the first conjunct of `AliasFieldSSAB`; **`alias_keepsB_pickR`**: the same
with the choice of the Hoon (`pickR`, the first key of `rap` of the `+silt`).
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock

set_option linter.unusedSectionVars false

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **Block `0` of the walk**: it is walked from the initial state, not
dropped, and its block after is its parameters, the ops kept from its body
from the start state (whose `old` is the identity) and the end made. -/
theorem alias_zero {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)}
    (ht : TopoOK bl topo) {g : AGen Map} (h : aliasWalk pick nargs bl topo (aliasInit rev) = some g) :
    ∃ l g2 b0 st0 rb rf, topo = [] ++ 0 :: l ∧ aliasBlock pick nargs bl (aliasInit rev) 0 = some g2 ∧
      HoonMap.get bl 0 = some b0 ∧ aStart nargs (aliasInit rev) 0 b0 = some st0 ∧ st0.old = id ∧
      aliasBody pick b0.body st0 = some rb ∧
      aliasFin rb.2.old rb.2.loc (aliasInit (Map := Map) rev).rev (aliasInit (Map := Map) rev).folded 0 b0.fin = some rf ∧
      HoonMap.get g.new 0 = some { par := b0.par, body := rb.1, fin := rf.1 } := by
  obtain ⟨hnd, h0, hin, -⟩ := ht
  cases topo with
  | nil => cases h0
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp (hin 0 List.mem_cons_self)
    simp only [aliasWalk] at h
    obtain ⟨g2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st0, rb, rf, hA, hold, hrb, hrf, hg2⟩ :=
      aStart_some (c := ⟨NeedOrd.none, 0, bl⟩) h2 (fun e => e.2 rfl) hb0
    have hl0 : (0 : Nat) ∉ l := (List.nodup_cons.mp hnd).1
    refine ⟨l, g2, b0, st0, rb, rf, rfl, h2, hb0, hA, hold, hrb, hrf, ?_⟩
    rw [((awk_walk l g2 g h3).2 0 hl0).2.2, hg2]
    simp only [HoonMap.get_put, if_true]

section
variable {σ : Type} {lib : Lib} {O : Oracle σ} {gul : Noun}

end

end Opt
end TotOpt
end SkaModel
end Formalization
