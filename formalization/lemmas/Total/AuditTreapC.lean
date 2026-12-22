import lemmas.Total.TreapC

/-! Audit of `TreapC.lean` (track TOT, run nineteen): the computable lawful instance of `Treap`, its laws, axioms. -/

open Formalization.SkaModel.Total

#check @treapCMap
#check @CMap.get_put
#check @CMap.get_del
#check @CMap.mem_tap
#check @CMap.mem_rap
#check @CMap.ext
#check @canon_same
#print axioms treapCMap
#print axioms CMap.ext
#print axioms canon_same

/-- The instance computes. -/
def auditMap : CMap Formalization.Nock.Noun Nat :=
  Formalization.SkaModel.Ana.Treap.put (Formalization.SkaModel.Ana.Treap.put (Formalization.SkaModel.Ana.Treap.put
    Formalization.SkaModel.Ana.Treap.empty (Formalization.Nock.Noun.atom 5) 50) (Formalization.Nock.Noun.atom 3) 30)
    (Formalization.Nock.Noun.atom 5) 51
#guard Formalization.SkaModel.Ana.Treap.get auditMap (Formalization.Nock.Noun.atom 5) == some 51
#guard (Formalization.SkaModel.Ana.Treap.tap auditMap).length == 2
#guard (Formalization.SkaModel.Ana.Treap.rap (Formalization.SkaModel.Ana.Treap.del auditMap (Formalization.Nock.Noun.atom 3))).length == 1
