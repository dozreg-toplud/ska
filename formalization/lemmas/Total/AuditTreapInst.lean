import lemmas.Total.PokeFuelX
import lemmas.Compiler.TreapKey

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit (track TOT, run seventeen, task 4): the theorems of the instance at the ONE instance of `Treap` with
proved laws that builds on this head, `Compiler.FinMap` (`lemmas/Compiler/TreapKey.lean`): a lookup with a finite
support, whose `tap`, `rap`, `toNoun`, `setNoun` are read off the treap that `+put:by` builds on the encoded keys
(`putF mugF`: the orders `+gor` and `+mor` of the Hoon), and whose laws are proved, `Treap.ext` included.  It is
noncomputable (the keys of the noun are decoded by choice), so no row runs on it. -/

open Formalization Formalization.SkaModel Formalization.SkaModel.Total Formalization.Compiler

#check (inferInstance : SkaModel.Ana.Treap FinMap)
#check @fullAnswersX FinMap _
#check @fullKeepsX FinMap _
#check @fullPoke_fuelX FinMap _
#print axioms Formalization.Compiler.instTreapFinMap
