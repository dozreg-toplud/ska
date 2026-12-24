import lemmas.Total.EntCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The case `[p q]` of the induction at mono `|` (track TOT, run four, 2026-12-17)

`+run` at a cons formula toward a need: `+split` the need in a head and a tail, `+past` the head, compile `q`
toward the tail, `+past` the need it hands back, compile `p` toward the head, `+copy` the two needs.  While one
formula is compiled the need of the other WAITS.  The clauses of a need that waits are carried by `GoalOK.across`
(with (RETIRE)), `SoftApart.post` (with (ORIGIN)) and `ApartT.post` (with `originW` and `regOrigin`); `+past`
adds one entry at the new block, which is no soft label and no label of the other need (`past_softApart`,
`past_apart`).

* `cons_core`: the common part of the two branches of the goal (a need, or a pick): from two needs with `GoalOK`
  that are apart, the two sub-runs, `+past` between them and `+copy` return and keep the clauses.
* `cons_next`: toward a need, with `+split` and the first `+past`.
* `runKeeps_cons`: the case, from the statement of the induction at `p` and at `q`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

theorem SoftApart.symm {s : GenSf TM} {es gs : List (LazyEnt LS)} (h : SoftApart s es gs) : SoftApart s gs es :=
  fun g hg e he eq => by rw [eq]; exact h e he g hg eq.symm

theorem SoftApart.keepL {s s' : GenSf TM} {es gs : List (LazyEnt LS)} (h : SoftApart s es gs) (k : KeepsL s s') :
    SoftApart s' es gs := fun e he g hg eq => by rw [k.sofp]; exact h e he g hg eq

/-! ## What `+past` hands back -/

/-- The need that `+past` hands back: the need it was given, or one entry more at the block `b`. -/
def PastOf (b : Nat) (nex r : NextL LS) : Prop :=
  r = nex ∨ r = ⟨⟨Sure.bunt, ⟨b, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 b⟩

theorem past_ents {b : Nat} {nex r : NextL LS} (h : PastOf b nex r) :
    ∀ e ∈ r.laz.ents, e.o = b ∨ e ∈ nex.laz.ents := by
  intro e he
  rcases h with rfl | rfl
  · exact Or.inr he
  · rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr he

theorem past_regs {b : Nat} {nex r : NextL LS} (h : PastOf b nex r) : lazRegs r.laz = lazRegs nex.laz := by
  rcases h with rfl | rfl
  · rfl
  · exact lazRegs_past _ _

/-- The entry that `+past` adds is at no soft label. -/
theorem past_softApart {s : GenSf TM} {nex r : NextL LS} {w : List (LazyEnt LS)} (h : PastOf s.g.bo nex r)
    (hf : Fresh s) (ha : SoftApart s nex.laz.ents w) : SoftApart s r.laz.ents w := by
  intro e he g hg eq
  rcases past_ents h e he with eb | he
  · rw [eb]; exact (hf _ (Nat.le_refl _)).1
  · exact ha e he g hg eq

/-- The entry that `+past` adds is at no label of a need that is older, and names no register. -/
theorem past_apart {b : Nat} {nex r : NextL LS} {w : Lazy LS} (h : PastOf b nex r)
    (hold : ∀ e ∈ w.ents, e.o < b) (ha : ApartT nex.laz w) : ApartT r.laz w := by
  refine ⟨fun e he x hx eq => ?_, fun x hx => ?_⟩
  · rcases past_ents h e he with eb | he
    · have := hold x hx; omega
    · exact ha.way e he x hx eq
  · rw [past_regs h] at hx
    exact ha.regs x hx

/-! ## The two sub-runs and `+copy` -/

/-- What the common part of the case leaves, said of the two needs `H` (of the head) and `tel` (of the tail). -/
structure ConsPost (s : GenSf TM) (H tel : Lazy LS) (r : NextL LS) (s' : GenSf TM) : Prop where
  keeps : KeepsF s s'
  fresh : Fresh s'
  need : GoalOK s' r.laz
  retire : Retire s s' (H.ents ++ tel.ents)
  origin : Origin s s' (H.ents ++ tel.ents) r.laz.ents
  originW : OriginW s.g.bo (H.ents ++ tel.ents) r.laz.ents
  regOrigin : ∀ x ∈ lazRegs r.laz, s.g.re ≤ x ∨ x ∈ lazRegs H ∨ x ∈ lazRegs tel
  th : ThOK s' r.th
  /-- Run thirteen, (ENT): the block handed back is the one `+copy` has made; it is new and no target. -/
  ent : EntN s r s'

/-- (TH) of the jump that `+past` hands back: the old one, or to the block it made. -/
theorem past_th {s s' : GenSf TM} {nex r : NextL LS} (hf : Fresh s) (ht : ThOK s nex.th) (k : KeepsL s s')
    (hg : GoalOK s' r.laz) (hp : r = nex ∨
      (r = ⟨⟨Sure.bunt, ⟨s.g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 s.g.bo⟩ ∧ s'.g.bo = s.g.bo + 1)) :
    ThOK s' r.th := by
  rcases hp with e | ⟨e, hbo⟩
  · rw [e]; exact ht.keepF k.keepsM.keepsF
  · rw [e] at hg ⊢
    refine ThOK.fresh hf k ?_ (by omega)
    have hn : HoonMap.get s'.sofp s.g.bo = none := by rw [k.sofp]; exact (hf _ (Nat.le_refl _)).1
    exact (hg.ents.1 ⟨s.g.bo, [], nex.laz.sure⟩ List.mem_cons_self).loop.plain hn

/-- **The common part of the case `[p q]`**: `q` toward the need of the tail while the need of the head waits,
`+past`, `p` toward the need of the head while the need that `q` handed back waits, `+copy`. -/
theorem cons_core {env : CallEnv} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q)
    (sup : Option Nomm) (region : List Nat) {H tel : Lazy LS} (thq : Jmp) {s : GenSf TM}
    (hf : Fresh s) (hH : GoalOK s H) (hT : GoalOK s tel) (htq : ThOK s thq)
    (hs : SoftApart s H.ents tel.ents) (ha : ApartT H tel) :
    Ret (do
        let nex2 ← R sup q (CGoalL.next tel thq) region
        let nex2 ← liftS (pastL env.cod nex2 p region)
        let nex1 ← R sup p (CGoalL.next H nex2.th) region
        copyLS nex1 nex2.laz : CMS TM (NextL LS)) s (ConsPost s H tel) := by
  refine Ret.bind (hq hhq sup (CGoalL.next tel thq) region s hf (GoalPre.next hT htq)) fun nex2 s2 P2 => ?_
  have hH2 : GoalOK s2 H := hH.across P2.keeps P2.retire hs
  have hs2 : SoftApart s2 H.ents nex2.laz.ents := hs.post hH.old P2.keeps P2.origin
  have ha2 : ApartT H nex2.laz := ha.post hH P2.originW (fun x hx => P2.regOrigin x hx)
  refine Ret.bind (pastL_keeps (Hinted.some hhp) region P2.fresh P2.need P2.th) fun nex2' s3 P3 => ?_
  obtain ⟨k3, hg3, hpast⟩ := P3
  have hpo : PastOf s2.g.bo nex2 nex2' := hpast.imp id And.left
  have hH3 : GoalOK s3 H := hH2.keepL k3
  have hf3 : Fresh s3 := P2.fresh.keepM k3.keepsM
  have hs3 : SoftApart s3 nex2'.laz.ents H.ents := (past_softApart hpo P2.fresh hs2.symm).keepL k3
  have ha3 : ApartT nex2'.laz H := past_apart hpo hH2.old ha2.symm
  have ht3 : ThOK s3 nex2'.th := past_th P2.fresh P2.th k3 hg3 hpast
  refine Ret.bind (hp hhp sup (CGoalL.next H nex2'.th) region s3 hf3 (GoalPre.next hH3 ht3))
    fun nex1 s4 P4 => ?_
  have hN4 : GoalOK s4 nex2'.laz := hg3.across P4.keeps P4.retire hs3
  have hs4 : SoftApart s4 nex2'.laz.ents nex1.laz.ents := hs3.post hg3.old P4.keeps P4.origin
  have ha4 : ApartT nex2'.laz nex1.laz := ha3.post hg3 P4.originW (fun x hx => P4.regOrigin x hx)
  refine (copyLS_keepsH P4.fresh P4.need hN4 hs4.symm ha4.symm P4.th).mono fun r s5 P5 => ?_
  obtain ⟨⟨k5, hg5, horg5, hreg5, ht5⟩, hd5⟩ := P5
  have kF : KeepsF s s5 := P2.keeps.trans (k3.keepsM.keepsF.trans (P4.keeps.trans k5.keepsM.keepsF))
  have e53 : s5.sofp = s4.sofp := k5.sofp
  have e32 : s3.sofp = s2.sofp := k3.sofp
  have b12 : s.g.bo ≤ s2.g.bo := P2.keeps.g.keep.bo
  have b23 : s2.g.bo ≤ s3.g.bo := k3.g.keep.bo
  have b34 : s3.g.bo ≤ s4.g.bo := P4.keeps.g.keep.bo
  have r12 : s.g.re ≤ s2.g.re := P2.keeps.g.re
  have r23 : s2.g.re ≤ s3.g.re := k3.g.re
  have r34 : s3.g.re ≤ s4.g.re := P4.keeps.g.re
  refine ⟨kF, P4.fresh.keepM k5.keepsM, hg5, ?ret, ?org, ?orgW, ?regs, ht5,
    ⟨by have := hd5.1; omega, hd5.2⟩⟩
  case ret =>
    intro l p' hl
    rcases P2.retire l p' hl with h2 | ⟨e, he, eo⟩
    · have h3 : HoonMap.get s3.sofp l = some p' := by rw [e32]; exact h2
      rcases P4.retire l p' h3 with h4 | ⟨e, he, eo⟩
      · exact Or.inl (by rw [e53]; exact h4)
      · exact Or.inr ⟨e, List.mem_append_left _ he, eo⟩
    · exact Or.inr ⟨e, List.mem_append_right _ he, eo⟩
  case org =>
    intro e' he' hsome
    obtain ⟨p', hp'⟩ := hsome
    obtain ⟨e, he, eo, _⟩ := horg5 e' he'
    have hp4 : HoonMap.get s4.sofp e.o = some p' := by rw [← e53, eo]; exact hp'
    rw [← eo]
    rcases he with he | he
    · rcases P4.origin e he ⟨p', hp4⟩ with lo | ⟨e0, he0, eo0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, List.mem_append_left _ he0, eo0⟩
    · rcases past_ents hpo e he with eb | he2
      · exact Or.inl (by omega)
      · have lt2 : e.o < s2.g.bo := P2.need.old e he2
        have hp3 : HoonMap.get s3.sofp e.o = some p' := P4.keeps.sofp e.o (by omega) p' hp4
        rcases P2.origin e he2 ⟨p', by rw [← e32]; exact hp3⟩ with lo | ⟨e0, he0, eo0⟩
        · exact Or.inl lo
        · exact Or.inr ⟨e0, List.mem_append_right _ he0, eo0⟩
  case orgW =>
    intro e' he'
    obtain ⟨e, he, eo, ew⟩ := horg5 e' he'
    rw [← eo, ← ew]
    rcases he with he | he
    · rcases P4.originW e he with lo | ⟨e0, he0, h0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, List.mem_append_left _ he0, h0⟩
    · rcases past_ents hpo e he with eb | he2
      · exact Or.inl (by omega)
      · rcases P2.originW e he2 with lo | ⟨e0, he0, h0⟩
        · exact Or.inl lo
        · exact Or.inr ⟨e0, List.mem_append_right _ he0, h0⟩
  case regs =>
    intro x hx
    rcases hreg5 x hx with lo | h1 | h2
    · exact Or.inl (by omega)
    · rcases P4.regOrigin x h1 with lo | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
    · rw [past_regs hpo] at h2
      rcases P2.regOrigin x h2 with lo | h
      · exact Or.inl lo
      · exact Or.inr (Or.inr h)

/-- **The case `[p q]` toward a need.** -/
theorem cons_next {env : CallEnv} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q)
    (sup : Option Nomm) (region : List Nat) {laz : Lazy LS} {th : Jmp} {s : GenSf TM}
    (hf : Fresh s) (hg : GoalOK s laz) (ht : ThOK s th) :
    Ret (do
        let (hed, tel, o) ← splitLS ⟨laz, th⟩
        let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
        let nex2 ← R sup q (CGoalL.next tel nexh.th) region
        let nex2 ← liftS (pastL env.cod nex2 p region)
        let nex1 ← R sup p (CGoalL.next nexh.laz nex2.th) region
        copyLS nex1 nex2.laz : CMS TM (NextL LS)) s
      (fun r s' => RunPost s (CGoalL.next laz th) r s' ∧ EntN s r s') := by
  refine Ret.bind (splitLS_keeps (nex := ⟨laz, th⟩) hf hg ht) fun x s1 P1 => ?_
  obtain ⟨hed, tel, o⟩ := x
  obtain ⟨k1, hf1, hgH, hgT, hs1, hret1, horH, horT, ho, hblk, ha1, hoWH, hoWT, hregs1, hpl, hlt⟩ := P1
  have ho' : o = s.g.bo := ho
  subst ho'
  have hto : ThOK s1 (jmp0 s.g.bo) := ⟨rfl, hblk, hpl, hlt⟩
  have hgH' : GoalOK s1 hed := hgH
  have hgT' : GoalOK s1 tel := hgT
  have hs1' : SoftApart s1 hed.ents tel.ents := hs1
  have ha1' : ApartT hed tel := ha1
  have hret1' : Retire s s1 laz.ents := hret1
  have horH' : Origin s s1 laz.ents hed.ents := horH
  have horT' : Origin s s1 laz.ents tel.ents := horT
  have hoWH' : OriginW s.g.bo laz.ents hed.ents := hoWH
  have hoWT' : OriginW s.g.bo laz.ents tel.ents := hoWT
  have hregs1' : ∀ x ∈ lazRegs hed ++ lazRegs tel, (s.g.re ≤ x ∧ x < s1.g.re) ∨ x ∈ lazRegs laz := hregs1
  clear hgH hgT hs1 ha1 hret1 horH horT hoWH hoWT hregs1
  dsimp only
  refine Ret.bind (pastL_keeps (nex := ⟨hed, jmp0 s.g.bo⟩) (Hinted.some hhq) region hf1 hgH' hto)
    fun nexh s2 P2 => ?_
  obtain ⟨k2, hgh, hpast⟩ := P2
  have hpo : PastOf s1.g.bo ⟨hed, jmp0 s.g.bo⟩ nexh := hpast.imp id And.left
  have hth : ThOK s2 nexh.th := past_th (nex := ⟨hed, jmp0 s.g.bo⟩) hf1 hto k2 hgh hpast
  have hT2 : GoalOK s2 tel := hgT'.keepL k2
  have hs2 : SoftApart s2 nexh.laz.ents tel.ents := (past_softApart hpo hf1 hs1').keepL k2
  have ha2 : ApartT nexh.laz tel := past_apart hpo hgT'.old ha1'
  refine (cons_core hp hq hhp hhq sup region nexh.th (hf1.keepM k2.keepsM) hgh hT2 hth hs2 ha2).mono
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

/-- What a case leaves, seen from a state before a step that leaves `sofp.gen` as it is. -/
theorem RunPost.of_keepL {s s1 s' : GenSf TM} {goal goal' : CGoalL LS} {r : NextL LS} (P : RunPost s1 goal' r s')
    (k : KeepsL s s1) (he : ∀ e ∈ goalEnts goal', e ∈ goalEnts goal)
    (hr : ∀ x ∈ goalRegs goal', s.g.re ≤ x ∨ x ∈ goalRegs goal) : RunPost s goal r s' :=
  ⟨k.keepsM.keepsF.trans P.keeps, P.fresh, P.need,
    fun l p hp => (P.retire l p (by rw [k.sofp]; exact hp)).imp id fun ⟨e, he', eo⟩ => ⟨e, he e he', eo⟩,
    fun e' he' hs => (P.origin e' he' hs).imp (fun lo => Nat.le_trans k.g.keep.bo lo)
      fun ⟨e, he'', eo⟩ => ⟨e, he e he'', eo⟩,
    fun e' he' => (P.originW e' he').imp (fun lo => Nat.le_trans k.g.keep.bo lo)
      fun ⟨e, he'', eo⟩ => ⟨e, he e he'', eo⟩,
    fun x hx => (P.regOrigin x hx).elim (fun lo => Or.inl (Nat.le_trans k.g.re lo)) (hr x), P.th⟩

/-- **`[p q]`**: the case returns and keeps the clauses, from the statement at `p` and at `q`; with (ENT) (run
thirteen): the block handed back is the one the last `+copy` has made. -/
theorem runKeepsE_cons {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeepsE env snd R (Nomm.cons p q) := by
  intro hh sup goal region s hf h0
  obtain ⟨-, hhp, hhq⟩ := hh
  simp only [stepS]
  cases goal with
  | next laz th =>
    refine Ret.bind (P := fun goal' s1 => goal' = CGoalL.next laz th ∧ s = s1) (Ret.pure ⟨rfl, rfl⟩)
      fun goal' s1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    exact (cons_next hp hq hhp hhq sup region hf h0.1 h0.2).mono fun _ _ P => ⟨P.1, P.2.ent⟩
  | done =>
    refine Ret.bind (P := fun goal' s1 => ∃ r o, goal' = CGoalL.next (ofSure (lazyReg r)) (jmp0 o) ∧
      KeepsL s s1 ∧ s.g.re ≤ r ∧ r < s1.g.re ∧ ThOK s1 (jmp0 o)) ?_ fun goal' s1 h1 => ?_
    · refine Ret.bind (Ret.liftS (re_retR s.g)) fun r s0 h => ?_
      obtain ⟨⟨rfl, hg0⟩, hsoft0, hsofp0⟩ := h
      refine Ret.bind (Ret.liftS (emit_retT _ s0.g (FinB.leaf rfl rfl))) fun o s1 h1 => ?_
      obtain ⟨⟨k1, rfl, hbo, hre, hbo1⟩, hsoft1, hsofp1⟩ := h1
      have kr0 : KeepsR s.g s0.g := by rw [hg0]; exact (OnlyRe.step s.g).keepsR
      have hre0 : s0.g.re = s.g.re + 1 := by rw [hg0]
      have hb0 : s0.g.bo = s.g.bo := by rw [hg0]
      have hre1 : s1.g.re = s0.g.re := hre
      have hbo1' : s1.g.bo = s0.g.bo + 1 := hbo1
      have kl : KeepsL s s1 := ⟨kr0.trans k1, hsofp1.trans hsofp0,
        SoftHeads.of_eq (by rw [hsoft1, hsoft0])⟩
      refine Ret.pure ⟨_, _, rfl, kl, Nat.le_refl _, by omega, ?_⟩
      rw [hb0] at hbo ⊢
      exact ThOK.fresh hf kl hbo (by omega)
    · obtain ⟨r, o, rfl, kl, hge, hlt, hto⟩ := h1
      refine (cons_next hp hq hhp hhq sup region (hf.keepM kl.keepsM) (GoalOK.reg hlt) hto).mono
        fun x s' P => ⟨P.1.of_keepL kl (fun e he => by cases he) fun y hy => ?_, (P.2.mono kl.g.keep.bo).ent⟩
      have hy' : y ∈ lazRegs (ofSure (lazyReg r) : Lazy LS) := hy
      rw [lazRegs_reg] at hy'
      have : y = r := by simpa using hy'
      exact Or.inl (by omega)
  | pick z o =>
    refine Ret.bind (P := fun goal' s1 => goal' = CGoalL.pick z o ∧ s = s1) (Ret.pure ⟨rfl, rfl⟩)
      fun goal' s1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (Ret.liftS (emit_retT _ s.g (FinB.leaf rfl rfl))) fun o1 s1 h1 => ?_
    obtain ⟨⟨k1, rfl, hbo, hre, hbo1⟩, hsoft, hsofp⟩ := h1
    have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    have hre' : s1.g.re = s.g.re := hre
    have hbo1' : s1.g.bo = s.g.bo + 1 := hbo1
    have hnil : ∀ e, e ∈ (ofSure Sure.bunt : Lazy LS).ents ++ (ofSure Sure.bunt : Lazy LS).ents → False :=
      fun e he => by simp [ofSure] at he
    have hsa : SoftApart s1 (ofSure Sure.bunt : Lazy LS).ents (ofSure Sure.bunt : Lazy LS).ents :=
      fun e he => by cases he
    have hap : ApartT (ofSure Sure.bunt : Lazy LS) (ofSure Sure.bunt) :=
      ⟨fun e he => (by cases he), fun x hx => (by rw [lazRegs_bunt] at hx; cases hx)⟩
    refine (cons_core hp hq hhp hhq sup region (jmp0 s.g.bo) (hf.keepM kl.keepsM) (GoalOK.bunt s1)
      (GoalOK.bunt s1) (ThOK.fresh hf kl hbo (by omega)) hsa hap).mono fun r s5 C => ?_
    refine ⟨⟨kl.keepsM.keepsF.trans C.keeps, C.fresh, C.need, fun l p' hp' => ?_, fun e' he' hs => ?_,
      fun e' he' => ?_, fun x hx => ?_, C.th⟩, (C.ent.mono kl.g.keep.bo).ent⟩
    · exact (C.retire l p' (by rw [hsofp]; exact hp')).imp id fun ⟨e, he, _⟩ => (hnil e he).elim
    · exact (C.origin e' he' hs).elim (fun lo => Or.inl (Nat.le_trans k1.keep.bo lo))
        fun ⟨e, he, _⟩ => (hnil e he).elim
    · exact (C.originW e' he').elim (fun lo => Or.inl (Nat.le_trans k1.keep.bo lo))
        fun ⟨e, he, _⟩ => (hnil e he).elim
    · rcases C.regOrigin x hx with lo | h | h
      · exact Or.inl (by omega)
      · rw [lazRegs_bunt] at h; cases h
      · rw [lazRegs_bunt] at h; cases h

/-- **`[p q]`**: the case returns and keeps the clauses. -/
theorem runKeeps_cons {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeeps env snd R (Nomm.cons p q) :=
  (runKeepsE_cons (snd := snd) hp hq).toR

end Formalization.SkaModel.Total
