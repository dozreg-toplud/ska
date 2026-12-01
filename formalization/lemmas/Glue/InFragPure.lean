import lemmas.Glue.Assemble15

/-!
# The whole-subject class leaf, asked only outside C's class

README Gaps 12.39, item 12 (s).  `Frag0B` (`GlueConsFragC.lean`) is since
C14 a property of the nomm alone: hint-free and call-free (`pure`) and of
the shape `Comp.shapeOK`.  So the whole-subject half of the class leaf
`InFragOnH` at `FM15` needs to be asked only of the nomms that are NOT in
it: a nomm with a hint or a call, and (the one clause of `shapeOK` left
since C15, phase F) a nomm that contains a `[7 p q]` whose `q` holds a `%6`
and whose `p` holds a `%3`, `%4`, `%5`, `%6` or `%10`
(**`inFragOnH_of_rest`**), at any needs `N` (the record takes the needs as a
parameter since the soft reference).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

variable {S : Type} [Comp.HoonSet S]

/-- **`InFragOnH` at `FM15` from its instances outside `Frag0B`**: a nomm
that is `pure` and `shapeOK` is in `FM15` by `Frag0B`. -/
theorem inFragOnH_of_rest {Ar : ArmsP} {lib : Lib} {D : CompData FinMap (TreapMap mugF) Noun Noun}
    {sn : LongB FinMap → SndT} {HC : (Nomm → NeedOrd → Bool) → Lib → MonoClass} {FN : NaryClass}
    {Tr : LongB FinMap → Noun → Noun → Prop} {N : LongB FinMap → Noun → Noun → Needs}
    (hM : ∀ long jets hot b nm, InvB lib long → Tr long jets hot → realOf long.code b = some nm →
      (refDH S D sn long jets hot b true).isSome → ¬ (nm.pure = true ∧ Comp.shapeOK nm = true) →
      FM15 S lib HC (sn long) (D.env long jets hot b true) (N long jets hot) b nm)
    (hN : ∀ long jets hot b nm cape data, InvB lib long → Tr long jets hot → D.inl long jets hot b = some nm →
      b.less = Sock.mk cape data → (refDH S D sn long jets hot b false).isSome →
      FN (D.env long jets hot b false) (N long jets hot) b cape (D.bake long jets hot b) nm) :
    InFragOnH S Ar lib D sn N (FM15 S lib HC) FN Tr where
  inFragM := fun long jets hot b nm hI hT hr hs => by
    by_cases h : nm.pure = true ∧ Comp.shapeOK nm = true
    · exact Or.inr (Or.inl h)
    · exact hM long jets hot b nm hI hT hr hs h
  inFragN := hN

end Glue
end SkaModel
end Formalization
