import lemmas.Link.GrowForm
import lemmas.Link.SfForm

/-!
# The growing form on `GenSf`: the composition of a branch (track PIL, run eleven)

The trap of `+run` at `mono` `|` threads `GenSf` (the model `runLCS2` in `CMS`).  Its branches are composed by
`l2_grow` (lemmas/Link/GrowForm.lean) along the binds of the model's text; on `GenSf` two things are new:

* a front part `liftS m` (an arm of `+comp` on `gen` alone): the loop has opened the model's hypothesis down to
  `m g = some (x, g1)`, and the piece asks for `liftS m ⟨g, soft, sofp⟩ = some (x, ⟨g1, soft, sofp⟩)`
  (`liftS_some`);
* the product of the branch may still be a variable `rs` with an equation `(x, s) = rs` among the hypotheses (the
  loop keeps it where the model ends in `pure`): `subst_vars` first;
* a test of the model that the branch has settled by a hypothesis (`if ax = 1 then .. else ..`, a `match` on a
  computed value): the text of the model in the goal still holds it; `l2_growS` splits it and closes the branch
  that the hypotheses refute.

`l2_growS` is `l2_grow` with these two; nothing of `GrowForm.lean` is changed (the committed tables import it).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp
open Formalization.SkaModel.Total (SLe)

variable {Map : Type → Type}

/-- A model of `CM` under `liftS`, where it returns. -/
theorem liftS_some {α : Type} {m : CM Map α} {g g1 : Gen Map} {so : Map SoftCall} {sp : Map SoftPart} {x : α}
    (h : m g = some (x, g1)) : liftS m (⟨g, so, sp⟩ : GenSf Map) = some (x, ⟨g1, so, sp⟩) := by
  simp only [liftS, h, Option.map_some]

/-- **The `ArmGrow` of a branch on `GenSf`** (`l2_grow` with `liftS` pieces and settled tests). -/
syntax "l2_growS " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| l2_growS ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           l2_growS ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | rfl | (exact liftS_some (by assumption))) (by assumption) ?_;
           l2_growS ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | rfl | (exact liftS_some (by assumption))) ?_)
        | (split <;> first | contradiction | (simp_all; done) | l2_growS ($L) ($mono))))

end Link
end Formalization

#print axioms Formalization.Link.liftS_some
