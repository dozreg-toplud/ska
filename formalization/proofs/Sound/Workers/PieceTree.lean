import proofs.Sound.Run.RunLook

namespace Formalization.SkaModel.Worker
open Comp Formalization.Compiler

/-- Exactly the constructors accepted by the trap in cut-input. -/
inductive Tree : NeedOrd → Prop where
  | empty : Tree .none
  | leaf : Tree .this
  | pair {a b} : Tree a → Tree b → Tree (.pair a b)

theorem Tree.cons {a b} (ha : Tree a) (hb : Tree b) : Tree (consOrd a b) := by
  unfold consOrd
  split
  · exact .empty
  · exact .pair ha hb


end Formalization.SkaModel.Worker

namespace Formalization.SkaModel.RunSpec
open Nock Comp Raw.RawStGenCheck Worker

/-- A soft piece contains a tree of registers, or just a set of looks. -/
def SoftTree (sur : Sure LS) : Prop :=
  Tree (needToOrd sur.ned) ∧ (sur.ned = .none ∨ HoonSet.toList sur.lok = [])

structure PartTr (N : Nat) (p : SoftPart) (u : Sure LS) (p' : SoftPart) (u' : Sure LS) : Prop where
  ent : EntTr N p u.ned p' u'.ned
  tree : SoftTree u → SoftTree u'

theorem PartTr.mono {N M} {p q : SoftPart} {u v : Sure LS} (h : PartTr M p u q v) (he : N ≤ M) :
    PartTr N p u q v := ⟨h.ent.mono he,h.tree⟩

theorem SoftTree.empty (n : Need) (h : Tree (needToOrd n)) :
    SoftTree ⟨n,HoonSet.empty⟩ :=
  ⟨h,.inr (List.eq_nil_iff_forall_not_mem.mpr fun x => HoonSet.mem_empty x)⟩

theorem tree_fromPath (n : Need) (ht : Tree (needToOrd n)) (a : Nat) :
    Tree (needToOrd (fromPath n a)) := by
  rw [fromPath.eq_def]
  split
  · exact ht
  · have h := tree_fromPath n ht (mas a)
    split
    · exact .pair h .empty
    · exact .pair .empty h
termination_by a
decreasing_by exact mas_lt a (by omega)

theorem SoftTree.from {a : Nat} {u v : Sure LS} (he : fromSure a u = some v) (h : SoftTree u) :
    SoftTree v := by
  unfold fromSure at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · split at he
    · cases he
    · cases he; exact ⟨.empty,.inl rfl⟩
  · rename_i ne
    cases he
    simp only [setRun,h.2.resolve_left ne,List.foldr_nil]
    exact .empty _ (tree_fromPath _ h.1 a)

end Formalization.SkaModel.RunSpec
