import lemmas.Fin.FinLeavesT
import lemmas.Fin.FinStraight
import lemmas.RunS.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The blocks behind the loads of the baked registers (track FIN, run three, 2026-12-17)

`+coerce-soft` is handed the blocks `g4`: the blocks behind `+soft-done` with the loads `[%imm v r]` of the baked
registers in front of the body of the block of `then.nex`.  What the leaves (`DoneLeaves`, D1 to D6) give of them:

* `bakeGo_regs`: every load of `+bake-need` names a register of the need (a static fact; `bake_fill` has it under a
  subject only);
* `MemberSteps.ok4`: D6 across the loads, `StOK (GenSf.ofGen g4)` (`StOK_prep` of the soft-call track);
* `MemberSteps.at4`: the other facts at `g4`, in the form (SOFT) reads them. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The loads of `bakeAll` name registers of the need. -/
theorem bakeAll_regs : ∀ (ned : Need) (j : Sock) (imm i : List (Nat × Noun)), bakeAll ned j imm = some i →
    ∀ x ∈ i, x ∈ imm ∨ x.1 ∈ flattenNeed ned
  | Need.lax _ _ _ _, _, _, _, h, _, _ => by cases h
  | Need.none, _, imm, i, h, x, hx => by
    have e : some imm = some i := h
    cases e; exact Or.inl hx
  | Need.this r, j, imm, i, h, x, hx => by
    simp only [bakeAll] at h
    cases hd : knownData j with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 hx with e | e
      · exact Or.inr (by rw [e]; simp [flattenNeed])
      · exact Or.inl e
  | Need.pair p q, j, imm, i, h, x, hx => by
    simp only [bakeAll] at h
    cases hp : bakeAll p (So.hed j) imm with
    | none => rw [hp] at h; cases h
    | some i1 =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      rcases bakeAll_regs q _ _ _ h x hx with e | e
      · rcases bakeAll_regs p _ _ _ hp x e with e' | e'
        · exact Or.inl e'
        · exact Or.inr (by simp [flattenNeed, e'])
      · exact Or.inr (by simp [flattenNeed, e])
  | Need.both r hh t, j, imm, i, h, x, hx => by
    simp only [bakeAll] at h
    cases hd : knownData j with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hp : bakeAll hh (So.hed j) ((r, d) :: imm) with
      | none => rw [hp] at h; cases h
      | some i1 =>
        rw [hp] at h
        simp only [Option.bind_some] at h
        rcases bakeAll_regs t _ _ _ h x hx with e | e
        · rcases bakeAll_regs hh _ _ _ hp x e with e' | e'
          · rcases List.mem_cons.1 e' with e'' | e''
            · exact Or.inr (by rw [e'']; simp [flattenNeed])
            · exact Or.inl e''
          · exact Or.inr (by simp [flattenNeed, e'])
        · exact Or.inr (by simp [flattenNeed, e])

/-- **Every load of `+bake-need` names a register of the need.** -/
theorem bakeGo_regs : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (res : Need × List (Nat × Noun)),
    bakeGo ned k imm = some res → ∀ x ∈ res.2, x ∈ imm ∨ x.1 ∈ flattenNeed ned
  | Need.none, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bakeAll_regs _ _ _ _ ha x hx
    · cases hr; exact Or.inl hx
  | Need.this r, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bakeAll_regs _ _ _ _ ha x hx
    · cases hr; exact Or.inl hx
  | Need.lax _ _ _ _, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bakeAll_regs _ _ _ _ ha x hx
    · exact hr.elim
  | Need.pair p q, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, ha, rfl⟩ | ⟨_, l, rr, h1, h2, rfl⟩
    · exact bakeAll_regs _ _ _ _ ha x hx
    · rcases bakeGo_regs q _ _ _ h2 x hx with e | e
      · rcases bakeGo_regs p _ _ _ h1 x e with e' | e'
        · exact Or.inl e'
        · exact Or.inr (by simp [flattenNeed, e'])
      · exact Or.inr (by simp [flattenNeed, e])
  | Need.both r hh t, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, ha, rfl⟩ | ⟨_, l, rr, h1, h2, rfl⟩
    · exact bakeAll_regs _ _ _ _ ha x hx
    · rcases bakeGo_regs t _ _ _ h2 x hx with e | e
      · rcases bakeGo_regs hh _ _ _ h1 x e with e' | e'
        · exact Or.inl e'
        · exact Or.inr (by simp [flattenNeed, e'])
      · exact Or.inr (by simp [flattenNeed, e])

/-- **D6 across the loads of the baked registers**: the blocks handed to `+to-straight` and to `+coerce-soft`,
as a state with no soft call open, keep the invariant of the states, and `re-gen` is where it was. -/
theorem MemberSteps.ok4 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) (D : S.doneLeaves) :
    StOK (GenSf.ofGen S.g4) ∧ S.g4.re = S.g3.re := by
  have hp := prep_addOps S.g3 S.g4 S.nex.th.there _ D.drop S.imm
  have hre : S.g4.re = S.g3.re := addOps_re S.imm
  refine ⟨StOK_prep D.ok hp (fun o p hp' x hx => ?_) ⟨fun o c hc => (by
    rw [show HoonMap.get (GenSf.ofGen S.g3).soft o = none from HoonMap.get_empty o] at hc; cases hc),
    fun o c hc _ _ => (by
    rw [show HoonMap.get (GenSf.ofGen S.g3).soft o = none from HoonMap.get_empty o] at hc; cases hc)⟩, hre⟩
  by_cases e : o = S.nex.th.there
  · rw [if_pos e] at hp'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp'
    have hx' : x = y.1 := by simpa [Opt.poleRegs] using hx
    have hb : bakeGo S.nedF b.less [] = some S.bak := S.bake
    rcases bakeGo_regs _ _ _ _ hb y hy with e' | e'
    · cases e'
    · rw [hre, hx']
      exact (S.re_chain.2 _ e').2
  · rw [if_neg e] at hp'
    cases hp'

/-- **The blocks behind the loads, as (SOFT) and the four facts of `straight_law_of` read them**: the block of
`then.nex` is there with no parameter, no block is at the label 0, no terminator names the label 0 or the block
of `then.nex`, the registers of `ned.bak` are distinct, below `re-gen` and no proxies, and the flag `drop` is off. -/
theorem MemberSteps.at4 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) (D : S.doneLeaves) :
    S.g4.drop = false ∧ (∃ b4, HoonMap.get S.g4.blocks S.nex.th.there = some b4 ∧ b4.par = []) ∧
    HoonMap.get S.g4.blocks 0 = none ∧
    (∀ k b', HoonMap.get S.g4.blocks k = some b' → 0 ∉ finTargets b'.fin) ∧
    (∀ k b', HoonMap.get S.g4.blocks k = some b' → S.nex.th.there ∉ finTargets b'.fin) ∧
    (flattenNeed S.bak.1).Nodup ∧ (∀ r ∈ flattenNeed S.bak.1, r < S.g4.re) ∧
    (∀ r ∈ flattenNeed S.bak.1, HoonMap.get S.g4.cond r = none) := by
  have hp := prep_addOps S.g3 S.g4 S.nex.th.there _ D.drop S.imm
  obtain ⟨hok, hre⟩ := S.ok4 D
  obtain ⟨hcond, hblk⟩ := addOps_shape D.drop S.imm
  obtain ⟨_, _, hnd, _, _⟩ := S.alloc
  have hsub : (flattenNeed S.bak.1).Sublist (flattenNeed S.nedF) := bake_sublist _ _ _ _ S.bake
  refine ⟨hok.nodrop, ?_, ?_, fun k b' hb' => ?_, fun k b' hb' => ?_, List.Nodup.sublist hsub hnd,
    fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨b3, hb3, hpar⟩ := D.par
    exact ⟨⟨b3.par, _ ++ b3.body, b3.fin⟩, by rw [hp.blocks, hb3]; rfl, hpar⟩
  · rw [hp.blocks, D.zero]; rfl
  · obtain ⟨b3, hb3, e⟩ := hblk k b' hb'
    rw [e]; exact D.tgt0 k b3 hb3
  · obtain ⟨b3, hb3, e⟩ := hblk k b' hb'
    rw [e]; exact D.noBack k b3 hb3
  · rw [hre]; exact (S.re_chain.2 r (hsub.subset hr)).2
  · rw [hcond]; exact D.noProxy r (hsub.subset hr)

end Formalization.SkaModel.RunSpec
