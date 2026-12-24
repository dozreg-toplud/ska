import lemmas.Link.RmForm
import lemmas.Link.Lib.Higher
import lemmas.Run.Model.Ska.ToStraight

/-!
# The gates of `+spin` in the `|^` of `+to-straight` (track PG, run five, 2026-12-24)

`+rewrite-par`, `+rewrite-body` and `+rewrite-args` (Hoon 7268 to 7479) each hand a gate to `+spin`.  The model
writes the three as `List.mapM` in `RM`; `spin_l2` asks for `spinT` (`spinT_mapM`).  The gates of the first two are
arms of the `|^` at another state (`rer(gen gen)`, `rewrite-op(gen gen)`); the gate of `+rewrite-args` (Hoon 7472)
is a `match` of the model with no name: `rewriteArg` names it, and `rewriteArgs_eq` reads the model at that name.
Nothing of the model changes.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- The gate of the `+spin` of `+rewrite-args` (Hoon 7472): `?~  a  [~ gen]`, else the new name of the register. -/
def rewriteArg (rr : Nat → RM (TreapMap Hoon.mugF) Nat) (a : Option Nat) : RM (TreapMap Hoon.mugF) (Option Nat) :=
  match a with
  | Option.none => pure Option.none
  | some r => do let r1 ← rr r; pure (some r1)

/-- `+rewrite-args` of the model, with its gate by name. -/
theorem rewriteArgs_eq (rr : Nat → RM (TreapMap Hoon.mugF) Nat) (j : Jmp) :
    rewriteArgs rr j = (if j.args = [] then pure j else
      (j.args.mapM (rewriteArg rr)) >>= fun args1 => pure ⟨args1, j.there⟩) := rfl

end Link
end Formalization

#print axioms Formalization.Link.rewriteArgs_eq
