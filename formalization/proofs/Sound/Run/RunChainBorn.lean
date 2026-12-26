import proofs.Sound.Run.RunChain
import proofs.Sound.Run.RunEpiBorn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (CHAIN) behind the birth of a call

`Chain.born`: (CHAIN) of the whole state behind `bornS`.
`ChainN.born`: the clause of the posts (`ChainN`, `RunChain.lean`) behind it: the call just born has its `plain`
at the old `bo-gen`, and its `last` and `plain` have one way in. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## (CHAIN) behind a birth -/

section
variable (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat)

/-- (CHAIN) of the call just born: the targets of its block and where it goes on are old labels. -/
theorem chainAt_born (hok : StOK s1) (hok' : StOK (bornS s1 B c region))
    (hB : ∀ t ∈ finTargets B.fin, t < s1.g.bo) (hout : c.kin ≠ 1 → c.out < s1.g.bo) {c' : SoftCall}
    (hc' : HoonMap.get (bornS s1 B c region).soft (s1.g.bo + 2) = some c') :
    c'.plain = s1.g.bo ∧ ChainAt (bornS s1 B c region) (s1.g.bo + 2) c' := by
  have S' := hok'.dom.shape _ c' hc'
  have el : c'.last = s1.g.bo + 1 := by have := S'.pos; omega
  have ep : c'.plain = s1.g.bo := by have := S'.pos; omega
  have hsrc : ∀ u t, Edge (bornS s1 B c region) u t → s1.g.bo ≤ t → s1.g.bo ≤ u := by
    intro u t he ht
    rcases Nat.lt_or_ge u s1.g.bo with hu | hu
    · exfalso
      have e1 : HoonMap.get (unpM (bornS s1 B c region).g) u = HoonMap.get (unpM s1.g) u := by
        rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have e2 : HoonMap.get (bornS s1 B c region).soft u = HoonMap.get s1.soft u := by
        rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]
      have he0 : Edge s1 u t := by
        unfold Edge at he ⊢
        rw [e1, e2] at he
        exact he
      have := (Edge.lt hok he0).2
      omega
    · exact hu
  have hul : ∀ u t, Edge (bornS s1 B c region) u t → u < s1.g.bo + 5 := fun u t he =>
    (Edge.lt hok' he).1
  refine ⟨ep, ?_⟩
  constructor
  · intro u he
    rw [el] at he
    have h1 := hsrc u _ he (by omega)
    have h5 := hul u _ he
    by_cases u3 : u = s1.g.bo + 3
    · subst u3
      have := edge_born_head s1 B c region hok he
      omega
    by_cases u1 : u = s1.g.bo + 1
    · subst u1
      have := edge_born_last s1 B c region hok he
      omega
    by_cases u0 : u = s1.g.bo
    · subst u0
      have := hB _ (edge_born_plain s1 B c region he)
      omega
    by_cases u4 : u = s1.g.bo + 4
    · exfalso
      subst u4
      rcases he.targ with ⟨b, hb, _⟩ | ⟨c2, hc2, _, _⟩
      · rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb
        rw [get_unpM] at hb
        cases hg : HoonMap.get s1.g.blocks (s1.g.bo + 4) with
        | none => rw [hg] at hb; cases hb
        | some b0 =>
          have := (hok.lab _ b0 hg).1
          omega
      · rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega), hok.soft_none (by omega)] at hc2
        cases hc2
    omega
  · intro u he
    rw [ep] at he
    rw [el]
    have h1 := hsrc u _ he (Nat.le_refl _)
    have h5 := hul u _ he
    by_cases u3 : u = s1.g.bo + 3
    · subst u3
      have := edge_born_head s1 B c region hok he
      omega
    by_cases u2 : u = s1.g.bo + 2
    · subst u2
      rcases edge_born_bond s1 B c region he with e | ⟨hk, e⟩
      · omega
      · have := hout hk
        omega
    by_cases u0 : u = s1.g.bo
    · subst u0
      have := hB _ (edge_born_plain s1 B c region he)
      omega
    by_cases u4 : u = s1.g.bo + 4
    · exfalso
      subst u4
      rcases he.targ with ⟨b, hb, _⟩ | ⟨c2, hc2, _, _⟩
      · rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb
        rw [get_unpM] at hb
        cases hg : HoonMap.get s1.g.blocks (s1.g.bo + 4) with
        | none => rw [hg] at hb; cases hb
        | some b0 =>
          have := (hok.lab _ b0 hg).1
          omega
      · rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega), hok.soft_none (by omega)] at hc2
        cases hc2
    omega

/-- **The clause of the posts behind the birth of a call.** -/
theorem ChainN.born (hok : StOK s1) (hok' : StOK (bornS s1 B c region))
    (hB : ∀ t ∈ finTargets B.fin, t < s1.g.bo) (hout : c.kin ≠ 1 → c.out < s1.g.bo) :
    ChainN s1.g.bo (bornS s1 B c region) := by
  intro o c' hc' hn
  by_cases h2 : o = s1.g.bo + 2
  · subst h2
    obtain ⟨e, h⟩ := chainAt_born s1 B c region hok hok' hB hout hc'
    exact ⟨by omega, h⟩
  · exfalso
    have h := hc'
    rw [bornS_soft, ite_eq_right h2] at h
    by_cases h0 : o = s1.g.bo
    · rw [ite_eq_left h0] at h; cases h
    · rw [ite_eq_right h0] at h
      have := hok.key_lt h
      omega

end

end Formalization.SkaModel.RunSpec
