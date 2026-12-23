import lemmas.Link.L2Base
import lemmas.Run.Model.Ska.RunShape

/-!
# The trap of `+laze-may` and the gate of its `+roll` (helper k12)

    =/  intr=need-inter2  (inter1-to-inter2 (laze-to-inter1 laz) less)
    %+  lax-out
      |-  ^-  need-ordered
      %+  roll  fork.intr
      |=  [[y=need-inter2 n=need-inter2] acc=_sure.intr]
      (uni-need-ord (uni-need-ord acc ^$(intr y)) ^$(intr n))
    &

(Hoon line 8255 of `desk/lib/nock-compilation.hoon`.)  The model is the mutual pair `mayGo` / `mayF`
(`lemmas/Run/Model/Ska/RunShape.lean` 540).  The trap calls itself through the gate of its `+roll`: the trap's link
is proved by an induction over the forks (`k12_I2_ind`), the gate's link takes the trap's link at its two items as
premises, and the trap pays them from the induction hypotheses.  Here: the gate's model `mayStep`, the trap's model
as the fold `+roll` computes (`k12_mayGo_mk`), and the encoder of `need-inter2` at its constructor with the forks as a
list (`k12_I2_toNoun_mk`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The gate of the `+roll` of `+laze-may` (Hoon 8263): the item `[y n]`, the accumulator `acc`. -/
def mayStep (y n : I2) (acc : NeedOrd) : NeedOrd := uniOrd (uniOrd acc (mayGo y)) (mayGo n)

/-- The trap's model under a name of its own: the script opens this name and finds `mayGo` as it stands, for the
induction over the forks that follows. -/
def k12_mayGoT (i : I2) : NeedOrd := mayGo i

/-- `mayF` is the fold of `mayStep`. -/
theorem k12_mayF_foldl : ∀ (f : List (I2 × I2)) (s : NeedOrd),
    mayF f s = f.foldl (fun s p => mayStep p.1 p.2 s) s
  | [], s => by simp [mayF]
  | (y, n) :: r, s => by simp [mayF, mayStep, k12_mayF_foldl r]

/-- **The trap's model as the `+roll` computes it.** -/
theorem k12_mayGo_mk (s : NeedOrd) (f : List (I2 × I2)) :
    mayGo (I2.mk s f) = f.foldl (fun s p => mayStep p.1 p.2 s) s := by
  simp [mayGo, k12_mayF_foldl]

/-- The forks of a `need-inter2` encoded as a list. -/
theorem k12_forksNoun_list : ∀ l : List (I2 × I2),
    I2.forksNoun l = listNoun (fun p => C p.1.toNoun p.2.toNoun) l
  | [] => by simp [I2.forksNoun, listNoun]
  | (y, n) :: r => by simp [I2.forksNoun, listNoun, k12_forksNoun_list r]

/-- The encoder of `need-inter2` at its constructor, the forks as a list. -/
theorem k12_I2_toNoun_mk (s : NeedOrd) (f : List (I2 × I2)) :
    (I2.mk s f).toNoun = C s.toNoun (listNoun (fun p => C p.1.toNoun p.2.toNoun) f) := by
  simp [I2.toNoun, k12_forksNoun_list]

/-- **Induction over a `need-inter2`** with the hypothesis at both sides of every fork. -/
theorem k12_I2_ind {P : I2 → Prop} (h : ∀ s f, (∀ p ∈ f, P p.1 ∧ P p.2) → P (I2.mk s f)) : ∀ i, P i
  | I2.mk s f => h s f (fun p hp => by
      have hs := List.sizeOf_lt_of_mem hp
      obtain ⟨y, n⟩ := p
      exact ⟨k12_I2_ind h y, k12_I2_ind h n⟩)
termination_by i => sizeOf i
decreasing_by all_goals (simp_wf; simp only [Prod.mk.sizeOf_spec] at hs; omega)

end Link
end Formalization

#print axioms Formalization.Link.k12_mayGo_mk
#print axioms Formalization.Link.k12_I2_toNoun_mk
#print axioms Formalization.Link.k12_I2_ind
