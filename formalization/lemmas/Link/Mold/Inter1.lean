import lemmas.Link.Mold.Lazy
import lemmas.Run.Model.Ska.ShapeCollapse

/-!
# The mold `need-inter1` (helper k2)

    +$  need-inter1  $;  |-  $:  sure=sure-ordered  fork=(list [y=$ n=$])  ==

The model's type is `I1 S` (`ned`, `lok`, `fork`).  Recursive through the list of forks: the encoder is mutual, its
equations open at a constructor only.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S]

mutual
/-- The noun of a `need-inter1`. -/
def inter1Noun : I1 S → Noun
  | I1.mk ned lok fork => C (C ned.toNoun (HoonSet.toNoun lok)) (inter1Forks fork)
/-- The noun of its forks. -/
def inter1Forks : List (I1 S × I1 S) → Noun
  | [] => A 0
  | (y, n) :: r => C (C (inter1Noun y) (inter1Noun n)) (inter1Forks r)
end

/-- The forks as a list of pairs, for the library arms on lists. -/
theorem inter1Forks_list : ∀ l : List (I1 S × I1 S),
    inter1Forks l = listNoun (fun p => C (inter1Noun p.1) (inter1Noun p.2)) l
  | [] => by simp [inter1Forks, listNoun]
  | (y, n) :: r => by simp [inter1Forks, listNoun, inter1Forks_list r]

end Link
end Formalization

#print axioms Formalization.Link.inter1Forks_list
