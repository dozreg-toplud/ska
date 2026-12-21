import lemmas.RunS.RunBondPos

/-!
# (BOND-POS) at a walk that records and at the birth of a call (track RN1, Fable 5.2, thirty-third run, 2026-12-21)

The gates that RECORD a request of an entry at a soft label (`kern_gate_soft`, `collapse_gate_soft`: `WkS` of
`RunSoftWalk.lean`) put no op in front of the block of a bond: their ops go in front of the blocks of the
requests (`WkS.nil`), and the block of a request is no block of a bond (`hnb`).  **`WkS.bondPos`**: such a walk
keeps (BOND-POS), every record being at or under the node of a label of the walk of its call (the field `rsb`
of `WkS`; `WkM` of `+mede` has the same field, but its walk also puts the `imm` ops of the known leaves in front
of the bond, which are not treated here).  Used by no law yet.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem WkS.bondPos {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (W : WkS N P Q s s' L K R) (hB : BondPos s)
    (hnb : ∀ q ∈ L, HoonMap.get s.soft q.o = none) : BondPos s' := by
  have hsub : ∀ o, ∀ x ∈ R o, ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ Sub p.node x.2.2.1 := by
    intro o x hx
    obtain ⟨q, hq, p, hp, ho, hs⟩ := W.rsb o x hx
    refine ⟨q, hq, p, hp, ho, ?_⟩
    rcases hs with e | e | h'
    · exact Or.inl e
    · rw [e]; exact Sub.refl _
    · exact Or.inr h'
  have old : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c' = { c with req := R o ++ c.req } := by
    intro o c' hc'
    rw [W.soft o] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c => rw [hc] at hc'; cases hc'; exact ⟨c, rfl, rfl⟩
  refine hB.step ?_ ?_ ?_
  · intro o c' hc'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    refine ⟨c, hc, rfl, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, _, p, hp, hpo, hs⟩ := hsub o q hq
      exact Or.inr ⟨q0.o, p, hp, hpo, hs⟩
    · exact Or.inl hq
  · intro l' p' hl'
    rw [W.sofp l'] at hl'
    by_cases hm : l' ∈ L.map (·.o)
    · rw [if_pos hm] at hl'; cases hl'
    · rw [if_neg hm] at hl'; exact ⟨l', p', hl', rfl, Sub.refl _⟩
  · intro o c' hc' b' hb'
    obtain ⟨c, hc, _⟩ := old o c' hc'
    have hK : K o = [] := W.nil o (List.filter_eq_nil_iff.2 fun q hq hqo => by
      have e : q.o = o := by simpa using hqo
      have := hnb q hq
      rw [e, hc] at this; cases this)
    have hb'' : HoonMap.get s'.g.blocks o = (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ :=
      W.prep.blocks o
    rw [hb'', hK] at hb'
    cases hb0 : HoonMap.get s.g.blocks o with
    | none => rw [hb0] at hb'; cases hb'
    | some b =>
      rw [hb0] at hb'
      cases hb'
      exact ⟨b, [], rfl, rfl, fun op hop => by cases hop⟩

/-- **(BOND-POS) across the birth of a call** (`bornS` of `RunBorn.lean`): the block of the new bond is a hop
with no op, and the blocks of the bonds of the calls that were open, their records and their labels are the
same (the new label names the new call). -/
theorem bornS_bondPos {s1 : GenSf TM} (B : Blob) (c : SoftCall) (region : List Nat) (hok : StOK s1)
    (hB : BondPos s1) : BondPos (bornS s1 B c region) := by
  intro o c' hc' b' hb' op hop y hy
  rw [bornS_soft] at hc'
  by_cases h2 : o = s1.g.bo + 2
  · rw [bornS_blocks, if_neg (by omega), if_pos h2] at hb'
    cases hb'
    cases hop
  · rw [if_neg h2] at hc'
    by_cases h0 : o = s1.g.bo
    · rw [if_pos h0] at hc'; cases hc'
    · rw [if_neg h0] at hc'
      have hlt : o < s1.g.bo := by
        have hk := hok.soft.key o c' hc'
        cases hb0 : HoonMap.get s1.g.blocks o with
        | none => rw [hb0] at hk; cases hk
        | some b0 => exact (hok.lab o b0 hb0).1
      rw [bornS_blocks, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb'
      obtain ⟨hr, hl⟩ := hB o c' hc' b' hb' op hop y hy
      refine ⟨hr, fun l p hp hpo => ?_⟩
      rw [bornS_sofp] at hp
      by_cases h4 : l = s1.g.bo + 4
      · rw [if_pos h4] at hp; cases hp
        have : s1.g.bo + 2 = o := hpo
        omega
      · rw [if_neg h4] at hp; exact hl l p hp hpo

end Formalization.SkaModel.RunSpec
