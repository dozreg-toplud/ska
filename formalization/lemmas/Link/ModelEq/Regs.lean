import lemmas.Run.Model.Ska.Opt
import lemmas.Ska.Types

/-!
# `+get-regs`: one arm, two model functions (track L2M)

```hoon
++  get-regs
  |=  op=$%(pole termin)
  ^-  (list @uvre)
  ?-  -.op
    %imm  ~[d]:op
    ..
```

The sample is an op or a terminator.  The model (`lemmas/Run/Model/Ska/Opt.lean`) has one function for each half:
`poleRegs` and `finRegs`.  `getRegs` is the arm, on the sum, with the encoder `opNoun` of its sample.  The model is
not changed.

`finRegs` also answers on `Termin.lti`, which the mold `termin` of the sample does not have (`%lti` is of
`termin-out`): a link of the arm on `Sum.inr t` needs `∀ n s z o, t ≠ Termin.lti n s z o`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Opt

/-- **`+get-regs`** (Hoon line 3133). -/
def getRegs : Pole ⊕ Termin → List Nat
  | Sum.inl p => poleRegs p
  | Sum.inr t => finRegs t

/-- The sample of `+get-regs`: `$%(pole termin)`. -/
def opNoun : Pole ⊕ Termin → Noun
  | Sum.inl p => p.toNoun
  | Sum.inr t => t.toNoun

@[simp] theorem getRegs_pole (p : Pole) : getRegs (Sum.inl p) = poleRegs p := rfl
@[simp] theorem getRegs_fin (t : Termin) : getRegs (Sum.inr t) = finRegs t := rfl
@[simp] theorem opNoun_pole (p : Pole) : opNoun (Sum.inl p) = p.toNoun := rfl
@[simp] theorem opNoun_fin (t : Termin) : opNoun (Sum.inr t) = t.toNoun := rfl

end Link
end Formalization

#print axioms Formalization.Link.getRegs_pole
#print axioms Formalization.Link.getRegs_fin
