import proofs.Link.Support.SecondFactBase
import proofs.Link.Support.MoldsGen
import proofs.Model.Ska.ToStraight

/-!
# The form `RM`: the arms of the `|^` of `+to-straight`

The map path of `+to-straight` threads a state of its own, `gen=[re-gen=@uvre m=(map @uvre
@uvre)]` (the `=|` of 7148, the last push before the `|^`).  The model's monad for it is `RM Map := StateT (Nat ×
Map Nat) Option` (`proofs/Model/Ska/ToStraight.lean`).  The core of the `|^` is `[bat [gen rest]]`: the state is
at axis 6 of the core, exactly where the door has its `gen`.  So an arm of the `|^` is stated in THE DOOR FORM with
the state type and the state noun replaced (`rmy` of `proofs/generated/tools/linkgen/secondfact.py`): the subject is
`[fol [sample [bat [(rmNoun g) pay]]]]`, the product `[x (rmNoun g')]`, and there is no mode (`drop`).

`pay` is `[start ren run n-in r0 ins proxies unproxy blocks gate-core]` (the pushes of 7210 to 7238 read
backwards): `start` at 2, `ren` at 6, `run` at 14, `n-in` at 30, `r0` at 62, `ins` at 126, `proxies` at 254,
`unproxy` at 510, `blocks` at 1022.  The parameters of the model (`cond proxies run ren`, `bs`) are tied to it by
hypotheses of the ENTRIES; the gates `ren` and `unproxy` are gate values with one link hypothesis each (`hren`,
`hunp`: context hypotheses, owed by the gate of `+to-straight`, which pays them from the links of its bells `^2`
and `^0`).  Both gates are total on atoms.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- The state of the map path of `+to-straight`: `[re-gen m]`. -/
def rmNoun (s : Nat × TreapMap Hoon.mugF Nat) : Noun := C (A s.1) (HoonMap.toNoun A s.2)

/-- **The fold**: the state that an arm built from its parts, as the encoder.  It is in the simp set of every
generated script of the form (in the place of `genNoun_fold`): THE STATE NOUN STAYS FOLDED in the goal, because the
theorem of a callee is stated at `rmNoun g` and its rewrite finds the call only at that text. -/
theorem rmNoun_fold (n : Nat) (m : TreapMap Hoon.mugF Nat) : C (A n) (HoonMap.toNoun A m) = rmNoun (n, m) := rfl

/-- **The first state**, as the gate of `+to-straight` pushes it (`=|  gen=[re-gen=@uvre m=(map @uvre @uvre)]`):
for the caller outside the form, whose run stands at `[0 0]` where the theorem of `+rewrite-input` has
`rmNoun g` (rewrite the noun at that place with this equation, right to left; it is no simp lemma). -/
theorem rmNoun_init : rmNoun ((0 : Nat), (HoonMap.empty : TreapMap Hoon.mugF Nat)) = C (A 0) (A 0) := by
  show C (A 0) (HoonMap.toNoun A (HoonMap.empty : TreapMap Hoon.mugF Nat)) = C (A 0) (A 0)
  rw [HoonMap.toNoun_empty]

end Link
end Formalization
