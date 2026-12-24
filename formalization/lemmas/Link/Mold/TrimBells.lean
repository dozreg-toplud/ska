import lemmas.Link.Mold.TrimLink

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

end Link
end Formalization

#print axioms Formalization.Link.openedBlk_roll
