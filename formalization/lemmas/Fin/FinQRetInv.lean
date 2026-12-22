import lemmas.Fin.FinQRetBake
import lemmas.Fin.FinQRetFol

/-!
# (Q-RET): the invariant of the scan's state, and one `skaPokeB` keeps it (track FIN, run fifteen)

The end of the port of the old tree's `lemmas/Ska/AnnotS*.lean` (`FinQRet.lean` .. `FinQRetBake.lean`).  The old
file stated its result as `InvBSR` over `Glue.InlPill` (`lemmas/Glue/InlineAnnot.lean`, which does not build on this
head); here it is stated on the scan's state `LongB M` alone, so that the pokes of the totality track's model can
read it (`FinQRetTab.lean`).

THIS IS A THEOREM ABOUT THE FIXED `+safe-fol-fol` (the Hoon round of 2026-12-22: `[%0 @]  !=(0 p.nomm)`; the model
line `safeFolFol (Nomm.n0 a) = (a != 0)`).  On the Hoon before that round `CodeOKS` is FALSE at a reached state:
`fol = [2 [[1 1] [0 3]] [1 g]]`, `g = [2 [0 1] 6 [0 2] [1 0 3] 0 0]`, on the subjects `[[0 0] 7]` and `[5 7]`:
`+mink` crashes, the compiled code returns 7 (the report's section 72.4).  What the fix restores in the proof: a
crash `[%0 0]` counts as "keeps a call" (`KC`, `FinQRetDet.lean`), `+know` hands it back unchanged (`kc_go`), and
the fixed test fails it (`KC.not_safe`), so a formula part that the bake folds into a crash is never dropped.

* `folTopK`: the hypothesis `FolTopK` of the memo and poke strands (`FinQRetMemo.lean`) is `folTopR_annotK`.
* `InvK lib L`: `InvB` (the scan's invariant, `lemmas/Ska/PokeBake.lean`), a ghost `PokeInvK` of the memo (the
  analysis's nomms satisfy `AnnotK`: `Annot` with `DetK` of the formula part at a direct call), and `CodeOKS` of
  the real table.
* `invK_empty`, **`invK_skaPokeB`**: it holds of the empty state and one `skaPokeB` on a root sock that is well
  formed, normal, tidy and not `%void` keeps it, with any parameters and any fuels.
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Ana Bake

/-- The hypothesis of the memo and poke strands holds. -/
theorem folTopK (lib : Lib) : FolTopK lib :=
  fun _ _ hT _ _ _ _ _ hwf h => folTopR_annotK hT hwf h

section State

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The invariant of the scan's state with (Q-RET).** -/
def InvK (lib : Lib) (L : LongB M) : Prop :=
  InvB lib L ∧ (∃ code, PokeInvK lib L.memo code) ∧ RunSpec.Drv.CodeOKS lib (realOf L.code)

theorem InvK.invB {lib : Lib} {L : LongB M} (h : InvK lib L) : InvB lib L := h.1

theorem InvK.codeOKS {lib : Lib} {L : LongB M} (h : InvK lib L) : RunSpec.Drv.CodeOKS lib (realOf L.code) :=
  h.2.2

/-- `InvK` holds of the empty state. -/
theorem invK_empty (lib : Lib) : InvK lib (⟨Treap.empty, Treap.empty, Treap.empty⟩ : LongB M) :=
  ⟨InvB.init lib, ⟨_, PokeInvK.init lib⟩, fun bl nb hb => by simp [realOf, Treap.get_empty] at hb⟩

/-- **One `skaPokeB` keeps `InvK`** (`+ska-poke` up to the code table: the analysis, `+bake-graph`, `new-code`), on
a root sock that is well formed, normal, tidy and not `%void`, with any parameters.  A theorem about the FIXED
`+safe-fol-fol`; false on the Hoon before the round of 2026-12-22 (the file's header has the witness). -/
theorem invK_skaPokeB {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hK : InvK lib L) (hw : WellFormed root.1) (hnr : NormSock root.1) (hnv : root.1 ≠ Sock.void)
    (htd : Tidy root.1) (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    InvK lib L' := by
  obtain ⟨hB, hpk, hS⟩ := hK
  obtain ⟨h1, h2, h3, -⟩ := skaPokeB_soundK (folTopK lib) env hB hpk hS hw hnr hnv htd h
  exact ⟨h1, h2, h3⟩

end State

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.folTopK
#print axioms Formalization.SkaModel.QRet.invK_empty
#print axioms Formalization.SkaModel.QRet.invK_skaPokeB
