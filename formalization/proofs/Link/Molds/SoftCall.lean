import proofs.Link.Molds.Soft

/-!
# The mold `soft-call`: the sample `s` of `+soft-emit`

`+$ soft-call` (Hoon line 3307 of `desk/lib/nock-compilation.hoon`); the model's type is the structure `SoftCall`
(`proofs/Model/Ska/CollapseSpecSoft.lean`) and its encoder `softCallNoun` is (`proofs/Link/Molds/Soft.lean`).  The
encoder is not recursive: the entry of `proofs/generated/tools/linkgen/molds.txt` names the equation by constructor
below, not the definition.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The encoder at the constructor. -/
theorem softCallNoun_mk (k : Nat) (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd)
    (p h l : Nat) (pros : List Nat) (ret : Rets) (out : Nat) (aux : Option Noun) (key : Option Noun)
    (req : List (Nat × Need × Nat × Nat)) :
    softCallNoun ⟨k, b, rin, ned, sur, p, h, l, pros, ret, out, aux, key, req⟩ =
      C (kinNoun k) (C b.toNoun (C (unitNoun Ring.toNoun rin) (C (needNoun ned) (C sur.toNoun
        (C (A p) (C (A h) (C (A l) (C (listNoun A pros) (C ret.toNoun (C (A out)
          (C (unitNoun id aux) (C (unitNoun id key) (listNoun reqNoun req))))))))))))) := rfl

/-- The encoders of the parts by constructor. -/
theorem auxNoun_none : auxNoun Option.none = A 0 := rfl
theorem auxNoun_some (b : Noun) : auxNoun (some b) = C (A 0) b := rfl
theorem reqNoun_mk (s : Nat) (n : Need) (a p : Nat) : reqNoun (s, n, a, p) = C (A s) (C (needNoun n) (C (A a) (A p))) := rfl

/-- Every soft call is a cell. -/
theorem softCallNoun_wut (c : SoftCall) : wut (softCallNoun c) = A 0 := rfl

theorem softCallNoun_ne_atom (c : SoftCall) (k : Nat) : softCallNoun c ≠ A k := by
  simp [softCallNoun, A, C]

end Link
end Formalization
