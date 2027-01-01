import proofs.Total.RetInto
import proofs.Total.RetHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The case `%10` of the induction at mono `|`

`+run` at `[%10 [a v] q]` (Hoon `+run`, the case `%10`; model `runLCS2`, `SccLoopSoft2.lean`): `+simple-next` of
the goal, `+into` at the axis `a` (the need of the new part and the need of the noun that is edited), `+past`,
`v` toward the need of the new part, `+past`, `q` toward the need of the edited noun, `+copy`.  After `+into` it
is the common part of the case `[p q]` (`cons_core`) with the two needs in the places of the tail's and the
head's.  The axis is not 0: (N10-AXIS), the static hypothesis `Axis10`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {mine : Rets} {lay : Nomm → Lay → Option Lay}

/-- **The case `%10` toward a need**: `+into` at the axis, then what the case `[p q]` does, with the need of the
edited noun in the place of the head's and the need of the new part in the place of the tail's. -/
theorem ten_next {env : CallEnv} {R : RunFn} {a : Nat} {v q : Nomm} (ha : a ≠ 0)
    (hv : RunKeepsR env mine R v) (hq : RunKeepsR env mine R q) (hhv : Hinted env.cod v) (hhq : Hinted env.cod q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {s : GenSf TM}
    (hf : Fresh s) (hg : GoalOK s laz) (ht : ThOK s th) :
    Ret (do
        let (don, rec, o) ← intoLS ⟨laz, th⟩ a
        let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
        let nexDon ← R v (CGoalL.next don nexR.th) region
        let nexDon ← liftS (pastL env.cod nexDon q region)
        let nexRec ← R q (CGoalL.next nexR.laz nexDon.th) region
        copyLS nexRec nexDon.laz : CMS TM (NextL LS)) s
      (fun r s' => RunPost s (CGoalL.next laz th) r s' ∧ EntN s r s') := by
  refine Ret.bind (intoLS_keeps ha (nex := ⟨laz, th⟩) hf hg ht) fun x s1 P1 => ?_
  obtain ⟨tel, hed, o⟩ := x
  obtain ⟨k1, hf1, hgT, hgH, hs1, hret1, horT, horH, ho, hblk, ha1, hoWT, hoWH, hregs1, hpl, hlt⟩ := P1
  have ho' : o = s.g.bo := ho
  subst ho'
  have hto : ThOK s1 (jmp0 s.g.bo) := ⟨rfl, hblk, hpl, hlt⟩
  have hgH' : GoalOK s1 hed := hgH
  have hgT' : GoalOK s1 tel := hgT
  have hs1' : SoftApart s1 hed.ents tel.ents := SoftApart.symm hs1
  have ha1' : ApartT hed tel := ApartT.symm ha1
  have hret1' : Retire s s1 laz.ents := hret1
  have horH' : Origin s s1 laz.ents hed.ents := horH
  have horT' : Origin s s1 laz.ents tel.ents := horT
  have hoWH' : OriginW s.g.bo laz.ents hed.ents := hoWH
  have hoWT' : OriginW s.g.bo laz.ents tel.ents := hoWT
  have hregs1' : ∀ x ∈ lazRegs hed ++ lazRegs tel, (s.g.re ≤ x ∧ x < s1.g.re) ∨ x ∈ lazRegs laz :=
    fun x hx => hregs1 x ((List.mem_append.1 hx).elim (List.mem_append_right _) (List.mem_append_left _))
  clear hgH hgT hs1 ha1 hret1 horH horT hoWH hoWT hregs1
  dsimp only
  refine Ret.bind (pastL_keeps (nex := ⟨hed, jmp0 s.g.bo⟩) (Hinted.some hhv) region hf1 hgH' hto)
    fun nexh s2 P2 => ?_
  obtain ⟨k2, hgh, hpast⟩ := P2
  have hpo : PastOf s1.g.bo ⟨hed, jmp0 s.g.bo⟩ nexh := hpast.imp id And.left
  have hth : ThOK s2 nexh.th := past_th (nex := ⟨hed, jmp0 s.g.bo⟩) hf1 hto k2 hgh hpast
  have hT2 : GoalOK s2 tel := hgT'.keepL k2
  have hs2 : SoftApart s2 nexh.laz.ents tel.ents := (past_softApart hpo hf1 hs1').keepL k2
  have ha2 : ApartT nexh.laz tel := past_apart hpo hgT'.old ha1'
  refine (cons_core hq hv hhq hhv region nexh.th (hf1.keepM k2.keepsM) hgh hT2 hth hs2 ha2).mono
    fun r s5 C => ?_
  have kF : KeepsF s s5 := k1.trans (k2.keepsM.keepsF.trans C.keeps)
  have e21 : s2.sofp = s1.sofp := k2.sofp
  have b01 : s.g.bo ≤ s1.g.bo := k1.g.keep.bo
  have b12 : s1.g.bo ≤ s2.g.bo := k2.g.keep.bo
  have r01 : s.g.re ≤ s1.g.re := k1.g.re
  have r12 : s1.g.re ≤ s2.g.re := k2.g.re
  have entW : ∀ e ∈ nexh.laz.ents ++ tel.ents,
      s.g.bo ≤ e.o ∨ ∃ e0 ∈ laz.ents, e0.o = e.o ∧ e0.way = e.way := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · rcases past_ents hpo e he with eb | he2
      · exact Or.inl (by omega)
      · exact hoWH' e he2
    · exact hoWT' e he
  have entS : ∀ e ∈ nexh.laz.ents ++ tel.ents, (∃ p', HoonMap.get s1.sofp e.o = some p') →
      s.g.bo ≤ e.o ∨ ∃ e0 ∈ laz.ents, e0.o = e.o := by
    intro e he hsome
    rcases List.mem_append.1 he with he | he
    · rcases past_ents hpo e he with eb | he2
      · exact Or.inl (by omega)
      · exact horH' e he2 hsome
    · exact horT' e he hsome
  have entOld : ∀ e ∈ nexh.laz.ents ++ tel.ents, e.o < s2.g.bo := fun e he =>
    (List.mem_append.1 he).elim (hgh.old e) (hT2.old e)
  refine ⟨⟨kF, C.fresh, C.need, ?ret, ?org, ?orgW, ?regs, C.th⟩, C.ent.mono (by omega)⟩
  case ret =>
    intro l p' hl
    have hlt : l < s.g.bo := Nat.lt_of_not_le fun hle => by rw [(hf l hle).1] at hl; cases hl
    rcases hret1' l p' hl with h1 | hx
    · rcases C.retire l p' (by rw [e21]; exact h1) with h5 | ⟨e, he, eo⟩
      · exact Or.inl h5
      · rcases entS e he ⟨p', by rw [eo]; exact h1⟩ with lo | ⟨e0, he0, eo0⟩
        · exfalso; omega
        · exact Or.inr ⟨e0, he0, eo0.trans eo⟩
    · exact Or.inr hx
  case org =>
    intro e' he' hsome
    obtain ⟨p', hp'⟩ := hsome
    rcases C.origin e' he' ⟨p', hp'⟩ with lo | ⟨e, he, eo⟩
    · exact Or.inl (by omega)
    · have hp2 : HoonMap.get s2.sofp e.o = some p' :=
        C.keeps.sofp e.o (entOld e he) p' (by rw [eo]; exact hp')
      rcases entS e he ⟨p', by rw [← e21]; exact hp2⟩ with lo | ⟨e0, he0, eo0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, he0, eo0.trans eo⟩
  case orgW =>
    intro e' he'
    rcases C.originW e' he' with lo | ⟨e, he, eo, ew⟩
    · exact Or.inl (by omega)
    · rcases entW e he with lo | ⟨e0, he0, eo0, ew0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, he0, eo0.trans eo, ew0.trans ew⟩
  case regs =>
    intro x hx
    rcases C.regOrigin x hx with lo | h | h
    · exact Or.inl (by omega)
    · rw [past_regs hpo] at h
      rcases hregs1' x (List.mem_append_left _ h) with ⟨lo, _⟩ | h'
      · exact Or.inl lo
      · exact Or.inr h'
    · rcases hregs1' x (List.mem_append_right _ h) with ⟨lo, _⟩ | h'
      · exact Or.inl lo
      · exact Or.inr h'

/-- **`%10`**: the case returns and keeps the clauses at an axis that is not 0, from the statement at `v` and at
`q`. -/
theorem runKeepsE_n10 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {a : Nat} {v q : Nomm} (ha : a ≠ 0)
    (hv : RunKeepsR env mine R v) (hq : RunKeepsR env mine R q) : StepKeepsE env snd mine lay R (Nomm.n10 a v q) := by
  intro hh goal region s hf h0 _
  obtain ⟨-, hhv, hhq⟩ := hh
  simp only [stepS]
  refine Ret.bind (simpleNextMS_keeps mine hf h0) fun nex s1 h1 => ?_
  obtain ⟨kl, hg1, ht1, hents, hregs⟩ := h1
  exact (ten_next ha hv hq hhv hhq region (laz := nex.laz) (th := nex.th) (hf.keepM kl.keepsM) hg1 ht1).mono
    fun x s' P => ⟨P.1.of_keepL kl hents hregs, (P.2.mono kl.g.keep.bo).ent⟩

theorem runKeeps_n10 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {a : Nat} {v q : Nomm} (ha : a ≠ 0)
    (hv : RunKeepsR env mine R v) (hq : RunKeepsR env mine R q) : StepKeeps env snd mine lay R (Nomm.n10 a v q) :=
  (runKeepsE_n10 (snd := snd) ha hv hq).toR

end Formalization.SkaModel.Total
