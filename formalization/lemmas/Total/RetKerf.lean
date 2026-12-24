import lemmas.Total.RetCollapse

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+kerf` reading `sofp.gen`, and the case `%12` at mono `|` (track TOT, run four, 2026-12-17)

`+kern` meets a need from one new register.  Its gate is the gate of `+collapse-lazy-atom` at a soft entry
(`+soft-look`, `?>  ?=(~ lop)`, `+proxy` at the block of the part, `+soft-ask`, the label retired), and
`+kern-need` at any other (`kernTail_ret`, the second half of `kernGate_ret` of `RetKern.lean`): the source
register is below `re-gen` and is no register of the need, because it is newer than the need.

`kerfS_keeps`: from a state with `Fresh`, at a need with `GoalOK`, `+kerf` returns and only the labels of the
entries of the need stop naming a part.  `runKeeps_n12`: the case `%12` (`+simple-next`, `+kerf`, two registers,
the `%spy` block, then the two sub-runs as in the case `[p q]`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- `+sure-require-look` lifted, with both laws: no op for a need with no `%lax`, and a register of the need it
hands back is a register of the old need or a new one. -/
theorem sureRequireLook_retX {s : GenSf TM} {sur : Sure LS} (h0 : Look0 sur) (hok : NeedOK s.g.re sur.ned) :
    Ret (Comp.liftS (sureRequireLook sur) : CMS TM (Need × List Pole)) s
      (fun nl s' => KeepsL s s' ∧ (noLax sur.ned = true → nl.2 = []) ∧
        ∀ x ∈ flattenNeed nl.1, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) := by
  refine (Ret.liftS ((sureRequireLook_retR h0 hok).of_law (Q := fun nl _ => noLax sur.ned = true → nl.2 = [])
    fun nl g' e hn => sureRequireLook_lop_noLax hn e)).mono fun nl s' h => ?_
  obtain ⟨⟨⟨ho, -, hreg⟩, hl⟩, hsoft, hsofp⟩ := h
  exact ⟨⟨ho.keepsR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, hl, hreg⟩

/-- The second half of the gate of `+kern` at a block that is no soft label. -/
theorem kernTail_ret {ned : Need} {lop : List Pole} {g : Gen TM} {r o oLaz : Nat} (hr : r < g.re)
    (hrn : r ∉ flattenNeed ned) (hlt : ∀ x ∈ flattenNeed ned, x < g.re) (hb : Blk g oLaz)
    (ht : oLaz ≠ o → Tag g oLaz) :
    RetR (do
      addOps oLaz lop
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM TM Nat)
      let ops ← kernNeed src ned
      addOps oLaz ops : CM TM Unit) g := by
  refine Ret.bind (addOps_retR hb lop) fun _ g2 ⟨k2, e2⟩ => ?_
  have hb2 : Blk g2 oLaz := hb.keep k2.keep
  have hlt2 : ∀ x ∈ flattenNeed ned, x < g2.re := fun x hx => by have := hlt x hx; omega
  have hr2 : r < g2.re := by omega
  by_cases ho : oLaz = o
  · rw [if_pos ho]
    refine Ret.bind (P := fun src g' => src = r ∧ g' = g2) ⟨r, g2, rfl, rfl, rfl⟩ fun src g3 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (kernNeed_ret hr2 hrn hlt2) fun ops g4 h4 => ?_
    have k4 := h4.keepsR
    exact (addOps_retR (hb2.keep k4.keep) ops).mono fun _ g5 h5 => (k2.trans k4).trans h5.1
  · rw [if_neg ho]
    have ht2 : Tag g2 oLaz := (ht ho).keep k2.keep
    refine Ret.bind (proxy_retR ht2 r) fun src g3 ⟨k3, es, e3⟩ => ?_
    subst es
    refine Ret.bind (kernNeed_ret (r := g2.re) (by omega)
      (fun hx => by have := hlt2 _ hx; omega) (fun x hx => by have := hlt2 x hx; omega)) fun ops g4 h4 => ?_
    have k4 := h4.keepsR
    exact (addOps_retR ((hb2.keep k3.keep).keep k4.keep) ops).mono
      fun _ g5 h5 => ((k2.trans k3).trans k4).trans h5.1

/-- **The gate of `+kern` returns** at a label with `GateOK` that has a tag where the gate reads the register by
proxy, for a source register below `re-gen` that is no register of the need.  Only the label `oLaz` can stop
naming a part. -/
theorem kernGateS_ret {s : GenSf TM} {r o oLaz : Nat} {sur : Sure LS} (h : GateOK s oLaz sur)
    (hr : r < s.g.re) (hrn : r ∉ flattenNeed sur.ned)
    (htP : HoonMap.get s.sofp oLaz = none → oLaz ≠ o → Tag s.g oLaz)
    (htS : ∀ sp, HoonMap.get s.sofp oLaz = some sp → Tag s.g sp.o) :
    Ret (kernGateS r o oLaz sur : CMS TM Unit) s
      (fun _ s' => KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  unfold kernGateS
  refine Ret.bind (sofpGet_ret oLaz s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  have finL : ∀ s', KeepsL s s' → KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l :=
    fun s' k => ⟨k.keepsM, fun l _ => by rw [k.sofp]⟩
  cases hs : HoonMap.get s.sofp oLaz with
  | none =>
    refine Ret.bind (P := fun _ s' => s = s') ⟨(), s, rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retX h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨ned, lop⟩ := nl
    obtain ⟨k1, -, hreg⟩ := h1
    have hreg' : ∀ x ∈ flattenNeed ned, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < s1.g.re) := hreg
    dsimp only
    by_cases hn : ned = Need.none
    · rw [if_pos hn]; exact Ret.pure (finL s1 k1)
    · rw [if_neg hn]
      have hre1 : s.g.re ≤ s1.g.re := k1.g.re
      have hrn1 : r ∉ flattenNeed ned := fun hx => by
        rcases hreg' r hx with h' | h'
        · exact hrn h'
        · omega
      have hlt1 : ∀ x ∈ flattenNeed ned, x < s1.g.re := fun x hx => by
        rcases hreg' x hx with h' | h'
        · have := h.regs.2 x h'; omega
        · omega
      exact (Ret.liftL (kernTail_ret (lop := lop) (o := o) (Nat.lt_of_lt_of_le hr hre1) hrn1 hlt1
        ((h.loop.plain hs).keep k1.g.keep) (fun ho => (htP hs ho).keep k1.g.keep))).mono
        fun _ s2 k2 => finL s2 (k1.trans k2)
  | some sp =>
    obtain ⟨hlook, hnl, hbsp⟩ := h.soft sp hs
    refine Ret.bind (P := fun _ s' => s = s')
      ⟨(), s, by unfold softLookA; simp only [hlook]; first | done | rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retL h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨ned, lop⟩ := nl
    obtain ⟨k1, hlop⟩ := h1
    have hlop' : lop = [] := hlop hnl
    subst hlop'
    dsimp only
    have fin : ∀ s3, KeepsL s s3 → Ret (softEnd oLaz : CMS TM Unit) s3
        (fun _ s' => KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
      intro s3 k
      refine ⟨(), { s3 with sofp := HoonMap.del s3.sofp oLaz }, rfl, ⟨k.g, fun l p hp => ?_, k.soft⟩,
        fun l hl => ?_⟩
      · have hp' : HoonMap.get (HoonMap.del s3.sofp oLaz) l = some p := hp
        rw [HoonMap.get_del] at hp'
        split at hp'
        · cases hp'
        · rw [k.sofp] at hp'; exact hp'
      · show HoonMap.get (HoonMap.del s3.sofp oLaz) l = _
        rw [HoonMap.get_del, if_neg hl, k.sofp]
    by_cases hn : ned = Need.none
    · rw [if_pos hn]; exact fin s1 k1
    · rw [if_neg hn]
      show Ret (ite _ crashS _) s1 _
      rw [if_neg (by simp)]
      have ht1 : Tag s1.g sp.o := (htS sp hs).keep k1.g.keep
      refine Ret.bind (Ret.liftL ((proxy_retR ht1 r).mono fun _ _ hh => hh.1)) fun src s2 k2 => ?_
      have hs2 : HoonMap.get s2.sofp oLaz = some sp := by rw [k2.sofp, k1.sofp]; exact hs
      obtain ⟨c, hc, hb, hp⟩ := ((h.loop.keep k1).keep k2).soft sp hs2
      refine Ret.bind (softAsk_ret hs2 hc Nat.one_ne_zero hp) fun _ s3 k3 => ?_
      exact fin s3 ((k1.trans k2).trans k3)

/-- The walk of `+kern` over the entries: only the labels of the entries change in `sofp.gen`. -/
theorem walkEntsKern_sharp (r o : Nat) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), EntsOK s es →
    (∀ e ∈ es, EntTag s e) → r < s.g.re → (∀ e ∈ es, r ∉ flattenNeed e.sure.ned) →
    Ret (walkEntsS (kernGateS r o) es : CMS TM Unit) s (fun _ s' => KeepsM s s' ∧
      ∀ l, (∀ e ∈ es, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  intro es
  induction es with
  | nil => intro s _ _ _ _; exact Ret.pure ⟨KeepsM.refl s, fun _ _ => rfl⟩
  | cons e rest ih =>
    intro s h htag hr hrn
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 h.2
    have te := htag e List.mem_cons_self
    refine Ret.bind (kernGateS_ret (h.1 e List.mem_cons_self) hr (hrn e List.mem_cons_self)
      (fun hn _ => (te.1 hn).1) te.2) fun _ s1 h1 => ?_
    obtain ⟨k1, hsame⟩ := h1
    have hrest : EntsOK s rest := ⟨fun e2 he2 => h.1 e2 (List.mem_cons_of_mem _ he2), hp2⟩
    have hdel : ∀ e2 ∈ rest, HoonMap.get s1.sofp e2.o = none → HoonMap.get s.sofp e2.o = none :=
      fun e2 he2 hn => by
        by_cases heq : e2.o = e.o
        · rw [heq]; exact hp1 e2 he2 heq.symm
        · rw [hsame _ heq] at hn; exact hn
    have hrest1 : EntsOK s1 rest := hrest.keep k1 hdel
    have htag1 : ∀ e2 ∈ rest, EntTag s1 e2 := fun e2 he2 =>
      (htag e2 (List.mem_cons_of_mem _ he2)).keepM k1 (hdel e2 he2)
    exact (ih s1 hrest1 htag1 (Nat.lt_of_lt_of_le hr k1.g.re)
      (fun e2 he2 => hrn e2 (List.mem_cons_of_mem _ he2))).mono fun _ s2 ⟨k2, h2⟩ => ⟨k1.trans k2, fun l hl => by
        rw [h2 l (fun e2 he2 => hl e2 (List.mem_cons_of_mem _ he2)),
          hsame l (fun eq => hl e List.mem_cons_self eq.symm)]⟩

/-- **`+kern` keeps the clauses** (mono `|`), at a block `o` that is no soft label. -/
theorem kernS_keeps {o : Nat} {laz : Lazy LS} {s : GenSf TM} (hg : GoalOK s laz) (hb : Blk s.g o)
    (hpl : HoonMap.get s.sofp o = none) :
    Ret (kernS o laz : CMS TM Nat) s (fun _ s' => KeepsM s s' ∧
      ∀ l, (∀ e ∈ laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  unfold kernS
  refine Ret.bind (reS_ret s) fun r s1 h => ?_
  obtain ⟨rfl, k1, hre1, hbo1⟩ := h
  refine Ret.bind (P := fun ss s' => s1 = ss ∧ s1 = s') ⟨s1, s1, rfl, rfl, rfl⟩ fun ss s2 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  split
  · exact Ret.pure ⟨k1.keepsM, fun l _ => by rw [k1.sofp]⟩
  · have hpl1 : HoonMap.get s1.sofp o = none := by rw [k1.sofp]; exact hpl
    have hg1 : GoalOK s1 laz := hg.keepL k1
    have hr1 : s.g.re < s1.g.re := by omega
    have hgate : GateOK s1 o laz.sure :=
      ⟨hg1.look, hg1.regs, ⟨fun _ => hb.keep k1.g.keep, fun sp hs => (by rw [hpl1] at hs; cases hs)⟩,
        fun sp hs => (by rw [hpl1] at hs; cases hs)⟩
    refine Ret.bind (P := fun _ s5 => KeepsM s1 s5 ∧ ∀ l, (∀ e ∈ laz.ents, e.o ≠ l) →
      HoonMap.get s5.sofp l = HoonMap.get s1.sofp l) ?_ fun _ s5 h5 =>
        Ret.pure ⟨k1.keepsM.trans h5.1, fun l hl => by rw [h5.2 l hl, k1.sofp]⟩
    unfold walkLazyS
    refine Ret.bind (kernGateS_ret hgate hr1 (fun hx => by have := hg.regs.2 _ hx; omega)
      (fun _ ho => absurd rfl ho) (fun sp hs => by rw [hpl1] at hs; cases hs)) fun _ s4 h4 => ?_
    obtain ⟨k4, hsame4⟩ := h4
    have hsofp4 : ∀ l, HoonMap.get s4.sofp l = HoonMap.get s1.sofp l := fun l => by
      by_cases hl : l = o
      · rw [hl, k4.none hpl1, hpl1]
      · exact hsame4 l hl
    have hdel : ∀ e ∈ laz.ents, HoonMap.get s4.sofp e.o = none → HoonMap.get s1.sofp e.o = none :=
      fun e _ hn => by rw [hsofp4] at hn; exact hn
    have he4 : EntsOK s4 laz.ents := hg1.ents.keep k4 hdel
    have ht4 : ∀ e ∈ laz.ents, EntTag s4 e := fun e he => (hg1.tag e he).keepM k4 (hdel e he)
    exact (walkEntsKern_sharp s.g.re o laz.ents s4 he4 ht4 (Nat.lt_of_lt_of_le hr1 k4.g.re)
      (fun e he hx => by have := (hg.ents.1 e he).regs.2 _ hx; omega)).mono fun _ s5 ⟨k5, h5⟩ =>
        ⟨k4.trans k5, fun l hl => by rw [h5 l hl, hsofp4]⟩

/-- **`+kerf` keeps the clauses** (mono `|`): from a state with `Fresh`, at a need with `GoalOK`, it returns,
and only the labels of the entries of the need stop naming a part. -/
theorem kerfS_keeps {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz)
    (hth : ThOK s nex.th) :
    Ret (kerfS nex : CMS TM (Nat × Nat)) s (fun x s' => KeepsM s s' ∧
      (∀ l, (∀ e ∈ nex.laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      Blk s'.g x.1) := by
  unfold kerfS
  refine Ret.bind (emitS_ret _ s hth.hop) fun o s1 h => ?_
  obtain ⟨rfl, k1, hb1, hre1, hbo1⟩ := h
  refine Ret.bind (kernS_keeps (hg.keepL k1) hb1 (by rw [k1.sofp]; exact (hf _ (Nat.le_refl _)).1))
    fun r s2 h2 => ?_
  exact Ret.pure ⟨k1.keepsM.trans h2.1, fun l hl => (by rw [h2.2 l hl, k1.sofp]), hb1.keep h2.1.g.keep⟩

/-- **`[%12 p q]`**. -/
theorem runKeepsE_n12 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeepsE env snd R (Nomm.n12 p q) := by
  intro hh sup goal region s hf h0
  obtain ⟨hhp, hhq⟩ := hh
  simp only [stepS]
  refine Ret.bind (Ret.liftS (simpleNextL_retT goal s.g h0.goalB)) fun nex s1 h => ?_
  obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
  have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
  have hf1 : Fresh s1 := hf.keepM kl.keepsM
  have facts : (∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) ∧ GoalOK s1 nex.laz ∧ ThOK s1 nex.th := by
    rcases hc with ⟨laz, th, rfl, rfl, eg⟩ | ⟨r, rfl, hr, hge, hb, hbo⟩
    · have es : s1 = s := by
        cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
      rw [es]; exact ⟨fun e he => he, h0.1, h0.2⟩
    · exact ⟨fun e he => (by cases he), GoalOK.reg hr, ThOK.fresh hf kl hb (by omega)⟩
  obtain ⟨hsub, hg1, ht1⟩ := facts
  refine Ret.bind (kerfS_keeps hf1 hg1 ht1) fun x s2 h2 => ?_
  obtain ⟨out, pro⟩ := x
  obtain ⟨km, hsame, hbo⟩ := h2
  dsimp only at hbo ⊢
  have hf2 : Fresh s2 := hf1.keepM km
  refine Ret.bind (reS_ret s2) fun rPath s3 h => ?_
  obtain ⟨rfl, k3, hre3, hbo3⟩ := h
  refine Ret.bind (reS_ret s3) fun rRef s4 h => ?_
  obtain ⟨rfl, k4, hre4, hbo4⟩ := h
  refine Ret.bind (emitS_ret _ s4 (FinB.hop0 (hbo.keep (k3.trans k4).g.keep))) fun oSpy s5 h => ?_
  obtain ⟨rfl, k5, hb5, hre5, hbo5⟩ := h
  have k35 : KeepsL s2 s5 := (k3.trans k4).trans k5
  have hf5 : Fresh s5 := hf2.keepM k35.keepsM
  have hH : GoalOK s5 (ofSure (lazyReg s3.g.re)) := GoalOK.reg (by omega)
  have hT : GoalOK s5 (ofSure (lazyReg s2.g.re)) := GoalOK.reg (by omega)
  have hsa : SoftApart s5 (ofSure (lazyReg s3.g.re) : Lazy LS).ents (ofSure (lazyReg s2.g.re) : Lazy LS).ents :=
    fun e he => by cases he
  have hap : ApartT (ofSure (lazyReg s3.g.re) : Lazy LS) (ofSure (lazyReg s2.g.re)) :=
    ⟨fun e he => (by cases he), fun x hx hx' => (by
      rw [lazRegs_reg] at hx hx'
      have a : x = s3.g.re := by simpa using hx
      have b : x = s2.g.re := by simpa using hx'
      omega)⟩
  refine (cons_core hp hq hhp hhq sup region (jmp0 s4.g.bo) hf5 hH hT
    (ThOK.fresh (hf2.keepM (k3.trans k4).keepsM) k5 hb5 (by omega)) hsa hap).mono fun r s6 C => ?_
  have hre01 : s.g.re ≤ s1.g.re := k1.re
  have hre12 : s1.g.re ≤ s2.g.re := km.g.re
  refine ⟨C.toRun (kl.keepsM.keepsF.trans (km.keepsF.trans k35.keepsM.keepsF)) (fun l p' hp' => ?_) rfl rfl
    fun x hx => ?_, (C.ent.mono (kl.keepsM.keepsF.trans (km.keepsF.trans k35.keepsM.keepsF)).g.keep.bo).ent⟩
  · rcases (Retire.of_same hsame) l p' (by rw [hsofp]; exact hp') with h | ⟨e, he, eo⟩
    · exact Or.inl (by rw [k35.sofp]; exact h)
    · exact Or.inr ⟨e, hsub e he, eo⟩
  · rcases hx with hx | hx
    · rw [lazRegs_reg] at hx
      have a : x = s3.g.re := by simpa using hx
      omega
    · rw [lazRegs_reg] at hx
      have a : x = s2.g.re := by simpa using hx
      omega

/-- **`[%12 p q]`**. -/
theorem runKeeps_n12 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeeps env snd R (Nomm.n12 p q) :=
  (runKeepsE_n12 (snd := snd) hp hq).toR

end Formalization.SkaModel.Total
