import lemmas.Link.L2Base
import lemmas.Run.Model.Ska.CompTop

/-!
# Encoders of molds that the model has no encoder for (track PIL)

A function of the mold, written here by hand until `l2gen.py` writes them: one equation per case of the mold.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `+$  lay  $@(?(%w %p %x) [h=lay t=lay])` (Hoon line 7807). -/
def layNoun : Lay → Noun
  | Lay.w => A 119
  | Lay.p => A 112
  | Lay.x => A 120
  | Lay.cell h t => C (layNoun h) (layNoun t)

end Link
end Formalization
