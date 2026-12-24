import lemmas.Link.Mold.TrimLink
import lemmas.Link.State.Inj

/-!
# Facts for the links of four bells of `+trim-trace-hints` (track OPB, for track TRM)

Track TRM owns the arm (`lemmas/Link/ModelEq/TrimT.lean`: the twin `trimGuardT`; `tools/linkgen/spec-trm.txt`).
Track OPB links four of its bells (`tools/linkgen/spec-opb.txt`): the gate of the `+rep:by` of `opened` (`^2`,
`openedBlkT`), the gate of the `+run:by` of the result (`^5`, `trimBlobT`), the trap over the jumps (`^4/^1`,
`jumpsK`) and the trap of `nested` (`^4`, `nestedK`).  Here is what their entries name.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana

/-- `openedBlkT` as the fold that the link of `+roll` reads: the gate's model at each op, total. -/
theorem openedBlk_roll (body : List Pole) (acc : KSet) :
    body.foldlM (fun s p => (fun (op : Pole) (a : KSet) => some (openedOpT op a)) p s) acc
      = some (body.foldl (fun acc op => openedOpT op acc) acc) := by
  induction body generalizing acc with
  | nil => rfl
  | cons op body ih => exact ih (openedOpT op acc)

/-- The frames of two ways into a block are compared as nouns: the encoding of a list of frames is injective. -/
theorem stkEnd_inj : ∀ (a b : List (Option Opt.TKey)),
    listNoun (unitNoun tkeyNoun) a = listNoun (unitNoun tkeyNoun) b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listNoun] at h
  | _ :: _, [], h => by simp [listNoun] at h
  | x :: a, y :: b, h => by
    simp only [listNoun, Noun.cell.injEq] at h
    rw [State.unitNoun_inj_of tkeyNoun_inj h.1, stkEnd_inj a b h.2]

theorem stkEnd_inj_iff (a b : List (Option Opt.TKey)) :
    listNoun (unitNoun tkeyNoun) a = listNoun (unitNoun tkeyNoun) b ↔ a = b :=
  ⟨stkEnd_inj a b, fun h => h ▸ rfl⟩

end Link
end Formalization

#print axioms Formalization.Link.openedBlk_roll
#print axioms Formalization.Link.stkEnd_inj_iff
