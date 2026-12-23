import lemmas.RunS.RunChain
import lemmas.RunS.RunEpiBorn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (CHAIN) behind the birth of a call

(Track RN1, fortieth run, Fable 5.2, 2026-12-22.)  `Chain.born`: (CHAIN) of the whole state behind `bornS`.
`ChainN.born`: the clause of the posts (`ChainN`, `RunChain.lean`) behind it: the call just born has its `plain`
at the old `bo-gen`, and its `last` and `plain` have one way in. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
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
        rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have e2 : HoonMap.get (bornS s1 B c region).soft u = HoonMap.get s1.soft u := by
        rw [bornS_soft, if_neg (by omega), if_neg (by omega)]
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
      · rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb
        rw [get_unpM] at hb
        cases hg : HoonMap.get s1.g.blocks (s1.g.bo + 4) with
        | none => rw [hg] at hb; cases hb
        | some b0 =>
          have := (hok.lab _ b0 hg).1
          omega
      · rw [bornS_soft, if_neg (by omega), if_neg (by omega), hok.soft_none (by omega)] at hc2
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
      · rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb
        rw [get_unpM] at hb
        cases hg : HoonMap.get s1.g.blocks (s1.g.bo + 4) with
        | none => rw [hg] at hb; cases hb
        | some b0 =>
          have := (hok.lab _ b0 hg).1
          omega
      · rw [bornS_soft, if_neg (by omega), if_neg (by omega), hok.soft_none (by omega)] at hc2
        cases hc2
    omega

/-- **(CHAIN) behind the birth of a call**: the targets of the block of the call and where the call goes on are
old labels that are `last` and `plain` of no open call. -/
theorem Chain.born (hok : StOK s1) (hok' : StOK (bornS s1 B c region)) (hC : Chain s1)
    (hB : ∀ t ∈ finTargets B.fin, t < s1.g.bo ∧ OwnLP s1 t)
    (hout : c.kin ≠ 1 → c.out < s1.g.bo ∧ OwnLP s1 c.out) : Chain (bornS s1 B c region) := by
  have hE : EJ s1.g.bo s1 (bornS s1 B c region) (fun t => t ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ t = c.out)) :=
    EJ.born s1 B c region hok (fun t ht => Or.inr (Or.inl ht)) (fun hk => Or.inr (Or.inr ⟨hk, rfl⟩))
  have hT : ∀ t, (t ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ t = c.out)) → t < s1.g.bo → OwnLP s1 t := by
    intro t ht _
    rcases ht with ht | ⟨hk, rfl⟩
    · exact (hB t ht).2
    · exact (hout hk).2
  intro o c' hc'
  have hlt : o < s1.g.bo + 5 := hok'.key_lt hc'
  by_cases h2 : o = s1.g.bo + 2
  · -- the call just born
    subst h2
    exact (chainAt_born s1 B c region hok hok' (fun t ht => (hB t ht).1) (fun hk => (hout hk).1) hc').2
  · -- an old call
    have hc0 : HoonMap.get s1.soft o = some c' := by
      have h := hc'
      rw [bornS_soft, if_neg h2] at h
      by_cases h0 : o = s1.g.bo
      · rw [if_pos h0] at h; cases h
      · rw [if_neg h0] at h; exact h
    exact hC.step hE hok hok' hT hc0 hc' (fun hk => hok.soft.out o c' hc0 hk)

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
    rw [bornS_soft, if_neg h2] at h
    by_cases h0 : o = s1.g.bo
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      have := hok.key_lt h
      omega

end

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms Chain.born
open Formalization.SkaModel.RunSpec in
#print axioms ChainN.born
