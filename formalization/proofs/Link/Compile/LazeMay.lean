import proofs.Link.Support.SecondFactBase
import proofs.Model.Ska.RunShape

/-!
# The trap of `+laze-may` and the gate of its `+roll`

    =/  intr=need-inter2  (inter1-to-inter2 (laze-to-inter1 laz) less)
    %+  lax-out
      |-  ^-  need-ordered
      %+  roll  fork.intr
      |=  [[y=need-inter2 n=need-inter2] acc=_sure.intr]
      (uni-need-ord (uni-need-ord acc ^$(intr y)) ^$(intr n))
    &

The model is the mutual pair `mayGo` / `mayF`
(`proofs/Model/Ska/RunShape.lean`).  The trap calls itself through the gate of its `+roll`: the trap's link
is proved by an induction over the forks (`I2_ind`), the gate's link takes the trap's link at its two items as
premises, and the trap gives them from the induction hypotheses.  Here: the gate's model `mayStep`, the trap's model
as the fold `+roll` computes (`mayGo_mk`), and the encoder of `need-inter2` at its constructor with the forks as a
list (`I2_toNoun_mk`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The gate of the `+roll` of `+laze-may`: the item `[y n]`, the accumulator `acc`. -/
def mayStep (y n : I2) (acc : NeedOrd) : NeedOrd := uniOrd (uniOrd acc (mayGo y)) (mayGo n)

/-- The trap's model under a name of its own: the script opens this name and finds `mayGo` as it stands, for the
induction over the forks that follows. -/
def mayGoT (i : I2) : NeedOrd := mayGo i

/-- `mayF` is the fold of `mayStep`. -/
theorem mayF_foldl : ∀ (f : List (I2 × I2)) (s : NeedOrd),
    mayF f s = f.foldl (fun s p => mayStep p.1 p.2 s) s
  | [], s => by simp [mayF]
  | (y, n) :: r, s => by simp [mayF, mayStep, mayF_foldl r]

/-- **The trap's model as the `+roll` computes it.** -/
theorem mayGo_mk (s : NeedOrd) (f : List (I2 × I2)) :
    mayGo (I2.mk s f) = f.foldl (fun s p => mayStep p.1 p.2 s) s := by
  simp [mayGo, mayF_foldl]

/-- The forks of a `need-inter2` encoded as a list. -/
theorem forksNoun_list : ∀ l : List (I2 × I2),
    I2.forksNoun l = listNoun (fun p => C p.1.toNoun p.2.toNoun) l
  | [] => by simp [I2.forksNoun, listNoun]
  | (y, n) :: r => by simp [I2.forksNoun, listNoun, forksNoun_list r]

/-- The encoder of `need-inter2` at its constructor, the forks as a list. -/
theorem I2_toNoun_mk (s : NeedOrd) (f : List (I2 × I2)) :
    (I2.mk s f).toNoun = C s.toNoun (listNoun (fun p => C p.1.toNoun p.2.toNoun) f) := by
  simp [I2.toNoun, forksNoun_list]

/-- **Induction over a `need-inter2`** with the hypothesis at both sides of every fork. -/
theorem I2_ind {P : I2 → Prop} (h : ∀ s f, (∀ p ∈ f, P p.1 ∧ P p.2) → P (I2.mk s f)) : ∀ i, P i
  | I2.mk s f => h s f (fun p hp => by
      have hs := List.sizeOf_lt_of_mem hp
      obtain ⟨y, n⟩ := p
      exact ⟨I2_ind h y, I2_ind h n⟩)
termination_by i => sizeOf i
decreasing_by all_goals (simp_wf; simp only [Prod.mk.sizeOf_spec] at hs; omega)

end Link
end Formalization
