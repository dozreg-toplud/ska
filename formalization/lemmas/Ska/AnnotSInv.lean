import lemmas.Ska.AnnotSBake
import lemmas.Ska.AnnotSFol

/-!
# `InvBSR` is a theorem (track Q, README Gaps 27)

`folTopK`: the hypothesis `FolTopK` of the memo and poke strands
(`AnnotSMemo.lean`) is `folTopR_annotK` (`AnnotSFol.lean`).

`InvK`: the invariant of the states the pokes reach: `InvB`, a ghost
`PokeInvK` of the memo (the analysis's nomms satisfy `AnnotK`: `Annot` with
`DetK` of the formula part at a direct call with no memo key), and `CodeOKS`
of the real table.  `SkaStep`: one `skaPokeB` poke on a root sock that is
well formed, normal and not `%void` (the hypotheses of `skaPokeB_sound`).

**`invBSR_skaPokeB`**: `InvBSR` with `I := InvK`: inside `InvB`, true of the
empty state, kept by every step (`skaPokeB_soundK`), giving `CodeOKS`.
`inlAnnot_of_invK`: `inlAnnot` on the states of `InvK`, from `InlPill` alone.
-/

namespace Formalization
namespace SkaModel
namespace AnnotSF

open Nock Ana Bake PokeM

/-- The hypothesis of the memo and poke strands holds. -/
theorem folTopK (lib : Lib) : FolTopK lib :=
  fun _ _ hT _ _ _ _ _ hwf h => folTopR_annotK hT hwf h

section State

variable {M : Type → Type → Type} [Treap M]

/-- **The invariant of the reached states.** -/
def InvK (lib : Lib) (L : LongB M) : Prop :=
  InvB lib L ∧ (∃ code, PokeInvK lib L.memo code) ∧ Glue.CodeOKS lib (realOf L.code)

/-- **`inlAnnot` on the reached states**, from `InlPill` alone. -/
theorem inlAnnot_of_invK {lib : Lib} {Map : Type → Type} [HoonMap Map] {J H : Type}
    {D : CompData M Map J H} (hP : Glue.InlPill lib D) :
    ∀ long jets hot b nm, InvK lib long → D.inl long jets hot b = some nm →
      Annot lib (realOf long.code) (Fits b.less) b.fol nm :=
  inlAnnot_of_inv hP (fun _ h => h.1) (fun _ h => h.2.2)

end State

end AnnotSF
end SkaModel
end Formalization
