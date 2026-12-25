import proofs.Sound.Run.RunFamLeaf
import proofs.Sound.Run.RunMeetLax

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The pass of (HOME): a step at a block that is at home of no call

The leaf that `RunFamLeaf.lean` left open: the cut of `+meet-lax`, which moves the code of a block to a new
one.  `FamHome.frame` asks of every block that it names what the SAME block named before, which the cut breaks.
(USES) of a step at one block (`UseG`, `RunUse.lean`) says what the block and the new blocks name, and the law of
`+meet` carries it since this run (`MeetLaw`, the cut included: `cut_use`).

* `Own.noHome`: a label that is no `last`, `plain` or epilogue of an open call and no block of a bond is a home
  block of no call.
* `FamHome.use`: (FAM-HOME) and the frame of the families across a `Step` at a block `o` that is a home block of
  no open call, with (USES) of registers that are in no family.  The registers that `o` named before are in no
  family, because `o` is a home block of none: so the block that the cut moves the code to may name them.
* `FamHome.meet`: the same of `+meet` at such a block, from needs whose registers are in no family.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(FAM-HOME) across a step at a block that is a home block of no open call**, when the registers of the
(USES) of the step are in no family. -/
theorem FamHome.use {s : GenSf TM} {g' : Gen TM} {o : Nat} {P : Nat → Prop} {Tg : List Nat → Prop}
    (h : FamHome s) (hok : StOK s) (st : StepU s.g g' (· = o) Tg) (hu : UseG s.g g' o P)
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c o) (hP : ∀ x, P x → NoFam s x) :
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ := by
  have hbond : ∀ o' c, HoonMap.get s.soft o' = some c →
      HoonMap.get (unpM g') o' = HoonMap.get (unpM s.g) o' :=
    fun o' c hc => st.frameU hok.gok o' (hok.key_lt hc) (fun (e : o' = o) => ho o' c hc (Or.inl e.symm))
  refine ⟨fun o' c hc x hf => ?_, FamFr.same rfl hbond⟩
  have hc' : HoonMap.get s.soft o' = some c := hc
  have hf0 : Fam s o' c x := by
    unfold Fam at hf ⊢
    have e : HoonMap.get (unpM (⟨g', s.soft, s.sofp⟩ : GenSf TM).g) o' = HoonMap.get (unpM s.g) o' :=
      hbond o' c hc'
    rw [e] at hf
    exact hf
  have H := h o' c hc' x hf0
  have hxlt : x < s.g.re := Fam.lt hok hc' hf0
  have nf : ¬ NoFam s x := fun n => n o' c hc' hf0
  have key : ∀ y b', (y = o ∨ s.g.bo ≤ y) → HoonMap.get (unpM g') y = some b' → x ∉ bregs b' := by
    intro y b' hy hb' hx
    rcases hu.new y b' hy hb' x hx with h1 | h1 | ⟨b, hb, hxb⟩
    · omega
    · exact nf (hP x h1)
    · exact H.blk o b hb (ho o' c hc') hxb
  refine ⟨fun y b' hb' hhome hx => ?_, fun ep body b' hk ha hb' hx => ?_, fun y e' he' q hq => ?_,
    fun y e' he' hne => H.ned y e' he' hne, fun y e' he' hk => H.pro y e' he' hk, ?_, fun k e hk => ?_,
    fun y e' he' hne => H.oth y e' he' hne, fun y b' hb' hx => ?_⟩
  rotate_right
  · have hb'' : HoonMap.get (unpM g') y = some b' := hb'
    by_cases hy : y = o ∨ s.g.bo ≤ y
    · rcases hu.par y b' hy hb'' x hx with h1 | h1 | ⟨b, hb, hxb⟩
      · omega
      · exact nf (hP x h1)
      · exact H.par o b hb hxb
    · have hy' := not_or.1 hy
      rw [st.frameU hok.gok y (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact H.par y b' hb'' hx
  · have hb'' : HoonMap.get (unpM g') y = some b' := hb'
    by_cases hy : y = o ∨ s.g.bo ≤ y
    · exact key y b' hy hb'' hx
    · have hy' := not_or.1 hy
      rw [st.frameU hok.gok y (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact H.blk y b' hb'' hhome hx
  · have hb'' : HoonMap.get (unpM g') ep = some b' := hb'
    by_cases hy : ep = o ∨ s.g.bo ≤ ep
    · refine key ep b' hy hb'' ?_
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩)
      · exact List.mem_append_right _ hx
    · have hy' := not_or.1 hy
      rw [st.frameU hok.gok ep (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact H.epi ep body b' hk ha hb'' hx
  · have he'' : HoonMap.get s.soft y = some e' := he'
    have hq1 := (hok.soft.req y e' he'' q hq).1
    show unproxy g'.cond q.1 ≠ x
    rw [unproxy_congr (st.cond_old q.1 hq1)]
    exact H.src y e' he'' q hq
  · show HoonMap.get g'.cond x = none
    rw [st.cond_old x hxlt]; exact H.nprox
  · have hk' : HoonMap.get g'.cond k = some e := hk
    rcases hu.cond k e hk' with h1 | ⟨_, h2 | h2⟩
    · exact H.ndef k e h1
    · exact fun e' => by omega
    · exact fun e' => nf (e' ▸ hP _ h2)

/-- A step at a block that is a home block of no open call makes no family grow. -/
theorem FamKeep.use {s : GenSf TM} {g' : Gen TM} {o : Nat} {Tg : List Nat → Prop} (hok : StOK s)
    (st : StepU s.g g' (· = o) Tg) (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c o) :
    FamKeep s ⟨g', s.soft, s.sofp⟩ :=
  FamKeep.same rfl (fun o' c hc =>
    st.frameU hok.gok o' (hok.key_lt hc) (fun (e : o' = o) => ho o' c hc (Or.inl e.symm)))

end Formalization.SkaModel.RunSpec
