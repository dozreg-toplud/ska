import lemmas.Link.Mold.Soft

/-!
# The mold `soft-call` (helper k8): the sample `s` of `+soft-emit`

`+$  soft-call` (Hoon line 3010 of `desk/lib/nock-compilation.hoon`); the model's type is the structure `SoftCall`
(`lemmas/Run/Model/Ska/CollapseSpecSoft.lean`) and its encoder `softCallNoun` is helper k3's
(`lemmas/Link/Mold/Soft.lean`).  The encoder is not recursive: the entry of `tools/linkgen/molds-k8.txt` names the
equation by constructor below, not the definition (MOLD-KIT.md, (a)).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The encoder at the constructor. -/
theorem softCallNoun_mk (k : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    (p h l pro out : Nat) (aux : Option (Nat × Noun)) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softCallNoun ⟨k, b, rin, ned, sur, p, h, l, pro, out, aux, key, req⟩ =
      C (kinNoun k) (C b.toNoun (C (unitNoun id rin) (C (needNoun ned) (C sur.toNoun
        (C (A p) (C (A h) (C (A l) (C (A pro) (C (A out)
          (C (auxNoun aux) (C (unitNoun id key) (listNoun reqNoun req)))))))))))) := rfl

/-- The encoders of the parts by constructor. -/
theorem auxNoun_none : auxNoun Option.none = A 0 := rfl
theorem auxNoun_some (e : Nat) (b : Noun) : auxNoun (some (e, b)) = C (A e) b := rfl
theorem reqNoun_mk (s : Nat) (n : Need) (a p : Nat) : reqNoun (s, n, a, p) = C (A s) (C (needNoun n) (C (A a) (A p))) := rfl

/-- Every soft call is a cell. -/
theorem softCallNoun_wut (c : SoftCall) : wut (softCallNoun c) = A 0 := rfl

theorem softCallNoun_ne_atom (c : SoftCall) (k : Nat) : softCallNoun c ≠ A k := by
  simp [softCallNoun, A, C]

end Link
end Formalization

#print axioms Formalization.Link.softCallNoun_mk
#print axioms Formalization.Link.softCallNoun_ne_atom
