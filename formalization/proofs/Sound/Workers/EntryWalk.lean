import proofs.Sound.Workers.TreeLook

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

def TreeAt (m : TM SoftPart) (o : Nat) (u : Sure LS) : Prop :=
  ∀ p, HoonMap.get m o = some p → SoftTree u

def TreeEnts (m : TM SoftPart) (es : List (LazyEnt LS)) : Prop :=
  ∀ e ∈ es, TreeAt m e.o e.sure

theorem workerSureS_parts {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    (h : workerSureS ned o sur less s = some ((), s')) :
    ∃ (lok : LS) (opn : Need) (pre : List Pole) (tgt : Need) (lop : List Pole) (g1 : Comp.Gen TM) (s2 : GenSf TM),
      (∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s)) ∧
      coerceLok sur.lok less ned = some lok ∧
      laxOpen ned sur.ned (looks lok) = (opn, pre) ∧
      sureRequireLook ⟨opn, lok⟩ s.g = some ((tgt, lop), g1) ∧
      ((HoonMap.get s.sofp o).isSome = true → pre ++ lop = []) ∧
      liftS (addOps (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (pre ++ lop))
        ⟨g1, s.soft, s.sofp⟩ = some ((), s2) ∧
      workerLoopS o (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (HoonMap.get s.sofp o)
        1 ned tgt s2 = some ((), s') := by
  unfold workerSureS at h
  obtain ⟨sof, s0, h0, h⟩ := bindS_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := h0
  cases h0'
  obtain ⟨sane, s0, h0, h⟩ := bindS_some h
  cases sane with
  | false => rw [ite_eq_left (by rfl)] at h; exact (crashS_ne h).elim
  | true =>
    have hs0 : s0 = s ∧ ∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s) := by
      cases hp : HoonMap.get s.sofp o with
      | none => rw [hp] at h0; exact ⟨(pureS_some h0).2, fun p hp' => nomatch hp'⟩
      | some p =>
        rw [hp] at h0
        have h0' : softSane o sur s = some (true, s0) := h0
        have : s0 = s := by
          unfold softSane at h0'
          rw [hp] at h0'
          simp only [Option.bind_some] at h0'
          cases hl : softLook p sur.lok with
          | none => rw [hl] at h0'; cases h0'
          | some b => rw [hl] at h0'; cases h0'; rfl
        subst this
        exact ⟨rfl, fun _ _ => h0'⟩
    obtain ⟨rfl, hsane⟩ := hs0
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨lok, s1, h1, h⟩ := bindS_some h
    obtain ⟨g1, h1', rfl⟩ := liftS_some h1
    cases hl : coerceLok sur.lok less ned with
    | none => rw [hl] at h1'; cases h1'
    | some lok0 =>
      rw [hl] at h1'
      cases h1'
      cases hop : laxOpen ned sur.ned (looks lok) with
      | mk opn pre =>
      try dsimp only at h
      rw [hop] at h
      dsimp only at h
      obtain ⟨tl, s2, h2, h⟩ := bindS_some h
      obtain ⟨tgt, lop⟩ := tl
      obtain ⟨g2, h2', rfl⟩ := liftS_some h2
      dsimp only at h
      by_cases hc1 : ((HoonMap.get s0.sofp o).isSome && !(pre ++ lop).isEmpty) = true
      · rw [ite_eq_left hc1] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hc1] at h
        obtain ⟨u3, s3, h3, h⟩ := bindS_some h
        refine ⟨lok, opn, pre, tgt, lop, g2, s3, hsane, rfl, hop, h2', fun hsome => ?_, h3, h⟩
        rw [hsome] at hc1
        simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hc1
        exact List.isEmpty_iff.1 hc1
theorem worker_entry {nedIn : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    (hcpl : Complete (needToOrd nedIn)) (htree : TreeAt s.sofp o sur)
    {P : Nat → Nat → Prop} (h : workerSureS nedIn o sur less s = some ((), s')) (hW : WI need s P) (hR : RI s P)
    (hsrc : ∀ r ∈ flattenNeed nedIn, FreeAll s P r) (hE : EntOK s P o sur) (hS : EntS s o sur) :
    ∃ P', WI need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧
      (∀ o' r, P o' r → P' o' r ∨ ∃ p, HoonMap.get s.sofp o = some p ∧ o' = p.o ∧ r ∈ flattenNeed sur.ned) ∧
      CExt s s' (EntN s o) := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, hsane, hlok, hop, hsrl, hsoftc, hadd, hloop⟩ := workerSureS_parts h
  have hsb : (flattenNeed opn).Sublist (flattenNeed sur.ned) := by
    have := laxOpen_sub nedIn sur.ned (looks lok)
    rw [hop] at this; exact this
  have hpreR : ∀ q ∈ pre, ∀ x ∈ Opt.poleRegs q, x ∈ flattenNeed sur.ned := by
    have := laxOpen_regs nedIn sur.ned (looks lok)
    rw [hop] at this; exact this
  have hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re := fun x hx => by
    cases hp : HoonMap.get s.sofp o with
    | none => exact ((hE.free hp).2 x hx).1
    | some p => exact hW.plt _ _ (hE.soft p hp x hx)
  obtain ⟨hg, hre, hndT, hregT, hregL, _, _⟩ :=
    sureRequireLook_sem ⟨opn, lok⟩ s.g g1 tgt lop hsrl (hE.nodup.sublist hsb) (fun x hx => hlt x (hsb.subset hx))
  have hregT' : ∀ x ∈ flattenNeed tgt, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g1.re) :=
    fun x hx => (hregT x hx).imp (fun h => hsb.subset h) id
  have hregL' : ∀ q ∈ pre ++ lop, ∀ x ∈ Opt.poleRegs q,
      x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g1.re) := fun q hq x hx => by
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl (hpreR q hq x hx)
    · exact (hregL q hq x hx).imp (fun h => hsb.subset h) id
  have hd : s.g.drop = false := hW.pre.ok.nodrop
  have hd1 : g1.drop = false := by rw [hg]; exact hd
  cases hp : HoonMap.get s.sofp o with
  | some p =>
    simp only [hp] at hadd hloop
    have hl := hsoftc (by rw [hp]; rfl)
    obtain ⟨hpre0, hlop0⟩ := List.append_eq_nil_iff.1 hl
    subst hpre0
    subst hlop0
    rw [List.nil_append] at hadd
    have hnlo : noLax opn = true := by
      have := (laxOpen_noLax nedIn sur.ned (looks lok) (hE.nolax p hp)).1
      rw [hop] at this; exact this
    have hnl := (sureRequireLook_noLax hsrl hnlo).1
    have hNn : ∀ r ∈ (flattenNeed tgt).filter (fun r => decide (s.g.re ≤ r)), s.g.re ≤ r ∧ r < g1.re :=
      fun r hr => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
        have h2' : s.g.re ≤ r := of_decide_eq_true h2
        rcases hregT' r h1 with h3 | h3
        · have := hlt r h3; omega
        · exact h3
    have G := step_grow hW hg hre p.o ((flattenNeed tgt).filter fun r => decide (s.g.re ≤ r)) hNn
    have GR := grow_R hW.pre.ok hR hg p.o ((flattenNeed tgt).filter fun r => decide (s.g.re ≤ r))
      (fun r hr => (hNn r hr).1)
    have O := step_ops G.1 hadd (Or.inr rfl) (fun hh => (hh rfl).elim) (fun q hq => (nomatch hq))
    obtain ⟨bX, hbX, e2⟩ := addOps_fronted (s := ⟨g1, s.soft, s.sofp⟩) hd1 hadd
    have OR : RI s2 (fun o' r => P o' r ∨ (o' = p.o ∧ r ∈ (flattenNeed tgt).filter fun r => decide (s.g.re ≤ r))) := by
      rw [e2]
      exact front_gen GR hbX (fun _ _ hh => hh) (fun e he q hq => nomatch hq)
    have hsoft2 : s2.soft = s.soft := by rw [e2]; rfl
    have hp2 : HoonMap.get s2.sofp o = some p := by rw [O.2.sofp]; exact hp
    -- the shape of the target at the part of the label
    have hsome := hW.pre.ok.sofp o p hp
    cases hc : HoonMap.get s.soft p.o with
    | none => rw [hc] at hsome; cases hsome
    | some c =>
    have hlk := softSane_look hp (hsane p hp)
    have hkeep : ∀ a ∈ looks lok, LookOK p.node p.pre a := fun a ha => by
      have hm := (lokFold_mem less nedIn (looks sur.lok) HoonSet.empty lok
        (by rw [← coerceLok_eq]; exact hlok)).1 a ((mem_looks a lok).1 ha)
      rcases hm with hm | hm
      · rw [toList_empty] at hm; cases hm
      · exact softLook_ok hlk a ((mem_looks a sur.lok).1 hm)
    have hsh1 : ShapeE c.ned p.node opn p.pre := by
      have := laxOpen_shape c.ned p.node p.pre nedIn sur.ned (looks lok) (hE.nolax p hp) hkeep
        (hS.shape p hp c hc)
      rw [hop] at this; exact this
    have hshT : ShapeE c.ned p.node tgt p.pre := by
      have hsrl' := hsrl
      rw [sureRequireLook_eq] at hsrl'
      exact (lookFold_shape c.ned p.node p.pre _ _ _ s.g g1 tgt hsrl' hkeep hsh1).1
    have hfitT : ∀ axs, softAxes c.ned 1 [] = some axs → softFits axs p.node p.pre tgt 1 = some true := by
      intro axs hax
      have h0 := entR_softFits (hS.entR p hp c hc) (hE.nolax p hp) (softAxes_noLax _ _ _ _ hax)
        (hW.pre.ok.dom.shape p.o c hc).nodup hE.nodup hax
      have h1 := laxOpen_softFits axs p.node p.pre nedIn sur.ned (looks lok) 1 h0
      rw [hop] at h1
      exact sureRequireLook_softFits axs p.node p.pre ⟨opn, lok⟩ s.g g1 tgt _ hsrl (axs_new hW.pre.ok hc hax) h1
    have hcn2 : NedAt s2 p.o c.ned := fun c' hc' => by
      rw [hsoft2, hc] at hc'; cases hc'; rfl
    have hH2 : HN s2 p 1 := fun c' hc' q hq y n' p' _ hr => by
      rw [hsoft2] at hc'
      exact softRel_apart_of hr (hS.labreq p hp c' hc' q hq)
    obtain ⟨L, RL, XL⟩ := worker_bond nedIn 1 tgt s2 s' _ hcpl ((htree p hp).target hlok hop hsrl) hloop O.1 OR hp2
      (fun r hr => O.2.all r (G.2.all r (hsrc r hr)))
      (fun r hr => by
        rcases hregT' r hr with h3 | h3
        · exact Or.inl (hE.soft p hp r h3)
        · exact Or.inr ⟨rfl, List.mem_filter.2 ⟨hr, decide_eq_true h3.1⟩⟩) hndT hnl
      (Nat.le_refl 1) hcn2 (SubSh.one hshT hfitT) hH2
    refine ⟨_, L.1,
      (G.2.trans O.2).trans L.2, RL, fun o' r hr => ?_, ?_⟩
    · by_cases hcc : o' = p.o ∧ r ∈ flattenNeed tgt
      · refine Or.inr ⟨p, rfl, hcc.1, ?_⟩
        rcases hregT' r hcc.2 with h3 | h3
        · exact h3
        · have := hW.plt o' r hr; omega
      · exact Or.inl ⟨Or.inl hr, hcc⟩
    · have X0 : CExt s s2 (fun o2 n => o2 = p.o ∧ PlU p 1 n) := CExt.ofSoft _ hsoft2
      exact (X0.trans XL).mono (fun o2 n hn => ⟨p, hp, hn.1, hn.2⟩)
  | none =>
    simp only [hp] at hadd hloop
    obtain ⟨hB, hfree⟩ := hE.free hp
    have G := grow_free hW hg hre
    have hnew : ∀ y, (y ∈ flattenNeed sur.ned ∨ (s.g.re ≤ y ∧ y < g1.re)) → FreeAt ⟨g1, s.soft, s.sofp⟩ P o y :=
      fun y hy => hy.elim (fun h3 => G.2.loc o y (hfree y h3)) (fun h3 => (freeAll_new hW hg h3.1 h3.2).loc o)
    have O := ops_free hadd G.1 (hB.ext G.2) (fun q hq y hy => hnew y (hregL' q hq y hy))
    obtain ⟨L,F2⟩ := worker_free nedIn 1 tgt s2 s' hcpl hloop O.1 ((hB.ext G.2).ext O.2)
      (fun r hr => O.2.all r (G.2.all r (hsrc r hr)))
      (fun d hd => O.2.loc o d (hnew d (hregT' d hd)))
    have hb1 : g1.blocks = s.g.blocks := by rw [hg]
    have hdd : g1.drop = s.g.drop := by rw [hg]
    have F0 : Fr o s ⟨g1, s.soft, s.sofp⟩ :=
      ⟨rfl, rfl, hdd, fun z _ => by show HoonMap.get g1.blocks z = _; rw [hb1]⟩
    have F1 := fr_add (s := ⟨g1, s.soft, s.sofp⟩) hd1 hadd
    have FF := (F0.trans F1).trans F2
    exact ⟨P, L.1, (G.2.trans O.2).trans L.2, hR.frame FF hB.soft, fun o' r hr => Or.inl hr,
      CExt.ofSoft _ FF.soft⟩
theorem worker_ents {nedIn : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM)
    (P : Nat → Nat → Prop),
    walkEntsS (fun o su => workerSureS nedIn o su less) L s = some ((), s') → WI need s P → RI s P →
    (∀ r ∈ flattenNeed nedIn, FreeAll s P r) → (∀ e ∈ L, EntOK s P e.o e.sure) →
    (L.map fun e => (e.o, e.sure)).Pairwise (ApartE s.sofp) →
    NodesOK s.sofp → (L.map (·.o)).Nodup → (∀ e ∈ L, EntS s e.o e.sure) →
    Complete (needToOrd nedIn) → TreeEnts s.sofp L →
      ∃ P', WI need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧ CExt s s' (fun _ _ => True)
  | [], s, s', P, h, hW, hR, _, _, _, _, _, _, _, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨P, hW, WExt.refl _ P, hR, CExt.ofSoft _ rfl⟩
  | e :: rest, s, s', P, h, hW, hR, hsrc, hE, hA, hN, hK, hS, hcpl, ht => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    obtain ⟨P1, hW1, hX1, hR1, hfr, hC1⟩ :=
      worker_entry hcpl (ht e (List.mem_cons_self ..)) h1 hW hR hsrc (hE e (List.mem_cons_self ..)) (hS e (List.mem_cons_self ..))
    rw [List.map_cons, List.pairwise_cons] at hA
    rw [List.map_cons, List.nodup_cons] at hK
    obtain ⟨P2, hW2, hX2, hR2, hC2⟩ := worker_ents rest s1 s' P1 h2 hW1 hR1 (fun r hr => hX1.all r (hsrc r hr))
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).ext hX1 (fun p' hp' r hr => by
        rcases hfr p'.o r ((hE e' (List.mem_cons_of_mem _ he')).soft p' hp' r hr) with h3 | ⟨p, hpe, ho, hr'⟩
        · exact h3
        · exact (hA.1 (e'.o, e'.sure) (List.mem_map.2 ⟨e', he', rfl⟩) p p' hpe hp' ho.symm r hr' hr).elim))
      (by rw [hX1.sofp]; exact hA.2) (by rw [hX1.sofp]; exact hN) hK.2
      (fun e' he' => by
        have hS' := hS e' (List.mem_cons_of_mem _ he')
        refine ⟨fun p' hp' c' hc' => ?_, fun p' hp' c' hc' q hq => ?_, fun p' hp' c' hc' => ?_⟩
        · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
          obtain ⟨c, hc, en, _⟩ := hC1 p'.o c' hc'
          rw [en]; exact hS'.shape p' hp0 c hc
        · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
          obtain ⟨c, hc, en, hq'⟩ := hC1 p'.o c' hc'
          rcases hq' q hq with hold | ⟨p, hpe, ho, y, pp, _, hrel⟩
          · exact hS'.labreq p' hp0 c hc q hold
          · have hne : e.o ≠ e'.o := fun e0 => hK.1 (List.mem_map.2 ⟨e', he', e0.symm⟩)
            exact (softRel_apart_of hrel (hN e.o e'.o p p' hpe hp0 hne ho.symm)).symm
        · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
          obtain ⟨c, hc, en, _⟩ := hC1 p'.o c' hc'
          rw [en]; exact hS'.entR p' hp0 c hc)
      hcpl (by rw [hX1.sofp]; exact fun y hy => ht y (.tail _ hy))
    exact ⟨P2, hW2, hX1.trans hX2, hR2,
      (hC1.mono (fun _ _ _ => trivial)).trans hC2⟩

theorem worker_walk {nedIn : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (hcpl : Complete (needToOrd nedIn)) (ht : TreeEnts s.sofp laz.ents)
    {P : Nat → Nat → Prop} (h : workerLazyS nedIn less o laz s = some ((), s'))
    (hpre : WalkIn need s P nedIn o laz) (hR : RI s P) (hN : NodesOK s.sofp)
    (ho : HoonMap.get s.sofp o = none) (hK : (laz.ents.map (·.o)).Nodup)
    (hS : ∀ e ∈ laz.ents, EntS s e.o e.sure) :
      ∃ P', WI need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧ CExt s s' (fun _ _ => True) := by
  unfold workerLazyS at h
  obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
  obtain ⟨P1, hW1, hX1, hR1, hfr, hC1⟩ := worker_entry hcpl (fun p hp => by rw [ho] at hp; cases hp) h1 hpre.wi hR hpre.src hpre.head
    ⟨fun p hp => (by rw [ho] at hp; cases hp), fun p hp => (by rw [ho] at hp; cases hp),
      fun p hp => (by rw [ho] at hp; cases hp)⟩
  have hA := List.pairwise_cons.1 hpre.apart
  have hC1' : CExt s s1 (fun _ _ => False) := hC1.mono (fun o2 n hn => by
    obtain ⟨p, hp, _⟩ := hn
    rw [ho] at hp; cases hp)
  obtain ⟨P2, hW2, hX2, hR2, hC2⟩ := worker_ents laz.ents s1 s' P1 h2 hW1 hR1
    (fun r hr => hX1.all r (hpre.src r hr))
    (fun e' he' => (hpre.ents e' he').ext hX1 (fun p' hp' r hr => by
      rcases hfr p'.o r ((hpre.ents e' he').soft p' hp' r hr) with h3 | ⟨p, hpe, ho', hr'⟩
      · exact h3
      · exact (hA.1 (e'.o, e'.sure) (List.mem_map.2 ⟨e', he', rfl⟩) p p' hpe hp' ho'.symm r hr' hr).elim))
    (by rw [hX1.sofp]; exact hA.2) (by rw [hX1.sofp]; exact hN) hK
    (fun e' he' => by
      have hS' := hS e' he'
      refine ⟨fun p' hp' c' hc' => ?_, fun p' hp' c' hc' q hq => ?_, fun p' hp' c' hc' => ?_⟩
      · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
        obtain ⟨c, hc, en, _⟩ := hC1' p'.o c' hc'
        rw [en]; exact hS'.shape p' hp0 c hc
      · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
        obtain ⟨c, hc, en, hq'⟩ := hC1' p'.o c' hc'
        rcases hq' q hq with hold | hf
        · exact hS'.labreq p' hp0 c hc q hold
        · exact hf.elim
      · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
        obtain ⟨c, hc, en, _⟩ := hC1' p'.o c' hc'
        rw [en]; exact hS'.entR p' hp0 c hc)
    hcpl (by rw [hX1.sofp]; exact ht)
  exact ⟨P2, hW2, hX1.trans hX2, hR2, (hC1'.mono (fun _ _ hf => hf.elim)).trans hC2⟩

end Formalization.SkaModel.RunSpec
