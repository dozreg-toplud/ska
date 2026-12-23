import lemmas.Link.L2Base
import lemmas.Link.MoldsGen
import lemmas.Link.Mold.Lazy
import lemmas.Run.Model.Ska.CoerceSoftArm
import lemmas.Compiler.TreapMap

/-!
# The mold `next-resolved` (helper k8), and the last trap of `+coerce-soft`

`+$  next-resolved  [%next [[ned=need ~] ~] [~ then=@uwoo]]` (Hoon line 2951 of `desk/lib/nock-compilation.hoon`).
The models `coerceSoftM` and `toStraightF` take it unpacked, as `ned` and `o`: the entry of
`tools/linkgen/molds-k8.txt` is the pair `Need × Nat` with the constant parts written out (no encoder of its own).

`coerceTry` is the trap of `+coerce-soft` that calls `+mono-try-call` once per request (Hoon 6845 to 6851,
`|-  ?~  req  [nxt gen]  =^  n  gen  (mono-try-call ned.i.req nxt [r.i.req fail])  $(req t.req, nxt n)`), as a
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

/-- `crashM` returns nothing: it keeps the mode vacuously. -/
instance keepsDrop_crashM {α : Type} : KeepsDrop (crashM : CM (TreapMap Hoon.mugF) α) :=
  ⟨fun _ _ h => by simp [crashM] at h⟩

/-- `keeps_drop` with two induction hypotheses `∀ ned req, KeepsDrop ..` used by `exact` (local, for the walk). -/
syntax "k8_keeps" ident ident : tactic
macro_rules
  | `(tactic| k8_keeps $a $b) => `(tactic| first
      | infer_instance
      | (exact $a _ _)
      | (exact $b _ _)
      | assumption
      | (intro _; k8_keeps $a $b)
      | (apply keepsDrop_bind' <;> k8_keeps $a $b)
      | (split <;> k8_keeps $a $b)
      | (refine ⟨fun _ _ h => ?_⟩; simp at h; done))

/-- **The walk of `+coerce-soft` keeps the mode of `gen`** (the generated `keeps_drop` does not see through the
local `go` of the model's two cell branches: here `simp only` substitutes it). -/
instance keepsDrop_coerceSoftW (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) :
    KeepsDrop (coerceSoftW np ned req : CM (TreapMap Hoon.mugF) _) := by
  induction np generalizing ned req with
  | none => simp only [coerceSoftW]; keeps_drop
  | lax _ _ => simp only [coerceSoftW]; keeps_drop
  | this => simp only [coerceSoftW]; keeps_drop
  | pair p q ihp ihq => cases ned <;> simp only [coerceSoftW] <;> k8_keeps ihp ihq
  | both p q ihp ihq => cases ned <;> simp only [coerceSoftW] <;> k8_keeps ihp ihq

end Link
end Formalization

#print axioms Formalization.Link.coerceTry_eq
#print axioms Formalization.Link.keepsDrop_coerceSoftW
