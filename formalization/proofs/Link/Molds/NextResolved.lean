import proofs.Link.Support.SecondFactBase
import proofs.Link.Support.MoldsGen
import proofs.Link.Support.SecondFactFold
import proofs.Link.Molds.Lazy
import proofs.Model.Ska.CoerceSoftArm
import proofs.Link.Hoon.TreapMap

/-!
# The mold `next-resolved`, and the last trap of `+coerce-soft`

`+$  next-resolved  [%next [[ned=need ~] ~] [~ then=@uwoo]]` (Hoon line 3245 of `desk/lib/nock-compilation.hoon`).
The models `coerceSoftM` and `toStraightF` take it unpacked, as `ned` and `o`: the entry of
`proofs/generated/tools/linkgen/molds.txt` is the pair `Need × Nat` with the constant parts written out (no encoder of its own).

`coerceTry` is the trap of `+coerce-soft` that calls `+mono-try-call` once per request
(`|-  ?~  req  [nxt gen]  =^  n  gen  (mono-try-call ned.i.req nxt [r.i.req fail])  $(req t.req, nxt n)`), as a
function of its own: the model `coerceSoftM` writes it as `List.foldlM` (`coerceTry_eq`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- The trap of `+coerce-soft` over the requests, from the block `nxt` (at the pill's treap: a generic `Map` is not
found by `fun_induction` in the generated script). -/
def coerceTry (fail : Nat) : List (Nat × Need) → Nat → CM (TreapMap Hoon.mugF) Nat
  | [], nxt => pure nxt
  | (r, n) :: t, nxt => do
    let k ← monoTryCall n nxt r fail
    coerceTry fail t k

/-- The model's fold is the trap. -/
theorem coerceTry_eq (fail : Nat) (req : List (Nat × Need)) (nxt : Nat) :
    (req.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) nxt : CM (TreapMap Hoon.mugF) Nat) =
      coerceTry fail req nxt := by
  induction req generalizing nxt with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨r, n⟩ := p
    simp only [List.foldlM_cons, coerceTry]
    congr 1
    funext k
    exact ih k

/- `crashM` keeps the mode: the instance `keepsDrop_crashM` of `proofs/Link/Support/SecondFactFold.lean` (any `Map`). -/

/-- `keeps_drop` with two induction hypotheses `∀ ned req kon, KeepsDrop ..` used by `exact` (local, for the walk). -/
syntax "k8_keeps" ident ident : tactic
macro_rules
  | `(tactic| k8_keeps $a $b) => `(tactic| first
      | infer_instance
      | (exact $a _ _ _)
      | (exact $b _ _ _)
      | assumption
      | (intro _; k8_keeps $a $b)
      | (apply keepsDrop_bind' <;> k8_keeps $a $b)
      | (split <;> k8_keeps $a $b)
      | (refine ⟨fun _ _ h => ?_⟩; simp at h; done))

/-- `+whole-need` keeps the mode of `gen`. -/
instance keepsDrop_wholeNeed (n : Need) : KeepsDrop (wholeNeed n : CM (TreapMap Hoon.mugF) _) := by
  induction n with
  | none => simp only [wholeNeed]; keeps_drop
  | lax => simp only [wholeNeed]; keeps_drop
  | this => simp only [wholeNeed]; keeps_drop
  | both => simp only [wholeNeed]; keeps_drop
  | pair p q ihp ihq => simp only [wholeNeed]; k8_keeps ihp ihq

/-- **The walk of `+coerce-soft` keeps the mode of `gen`** (the generated `keeps_drop` does not see through the
local `go` of the model's two cell branches: here `simp only` substitutes it). -/
instance keepsDrop_coerceSoftW (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (kon : List Pole) :
    KeepsDrop (coerceSoftW np ned req kon : CM (TreapMap Hoon.mugF) _) := by
  induction np generalizing ned req kon with
  | none => simp only [coerceSoftW]; keeps_drop
  | lax _ _ => simp only [coerceSoftW]; keeps_drop
  | this => simp only [coerceSoftW]; keeps_drop
  | pair p q ihp ihq => cases ned <;> simp only [coerceSoftW] <;> k8_keeps ihp ihq
  | both p q ihp ihq => cases ned <;> simp only [coerceSoftW] <;> k8_keeps ihp ihq

end Link
end Formalization
