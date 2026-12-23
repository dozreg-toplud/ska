import lemmas.Link.L2Base
import lemmas.Link.MoldsGen
import lemmas.Link.Mold.Lazy
import lemmas.Run.Model.Ska.CoerceSoftArm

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

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-- The trap of `+coerce-soft` over the requests, from the block `nxt`. -/
def coerceTry (fail : Nat) : List (Nat × Need) → Nat → CM Map Nat
  | [], nxt => pure nxt
  | (r, n) :: t, nxt => do
    let k ← monoTryCall n nxt r fail
    coerceTry fail t k

/-- The model's fold is the trap. -/
theorem coerceTry_eq (fail : Nat) (req : List (Nat × Need)) (nxt : Nat) :
    (req.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) nxt : CM Map Nat) =
      coerceTry fail req nxt := by
  induction req generalizing nxt with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨r, n⟩ := p
    simp only [List.foldlM_cons, coerceTry]
    congr 1
    funext k
    exact ih k

end Link
end Formalization

#print axioms Formalization.Link.coerceTry_eq
