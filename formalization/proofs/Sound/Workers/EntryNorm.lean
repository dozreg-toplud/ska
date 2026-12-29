import proofs.Sound.Workers.EntryWalk

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

theorem norm_at {o blk x : Nat} {sof : Option SoftPart} {s s' : GenSf TM} {n t : Need}
    (he : sof = none → blk = o) (h : sureLoopS o blk sof none x n t s = some ((),s'))
    (hn : ∀ p, sof = some p → NormT t) : NStp s s' := by
  cases sof with
  | none =>
    rw [he rfl,sureLoopS_block] at h
    exact nstp_lift h
  | some p => exact loop_norm _ _ _ _ _ _ _ _ _ h (hn p rfl)

theorem rebuild_norm {o blk x : Nat} {sof : Option SoftPart} {s s' : GenSf TM} {a b t : Need}
    (he : sof = none → blk = o) (h : rebuildS o blk sof x a b t s = some ((),s'))
    (hn : ∀ p, sof = some p → NormT t) : NStp s s' := by
  unfold rebuildS at h
  obtain ⟨⟨wal,ops,r⟩,v,hl,h⟩ := bindS_some h
  cases wal with
  | cons => cases h
  | nil =>
    obtain ⟨_,_,h₁,h₂⟩ := bindS_some (x := sureLoopS o blk sof none x (.both r a b) t)
      (f := fun _ => liftS (addOps blk ops)) (s := v) (r := ((),s')) h
    exact (nstp_lift hl).trans ((norm_at he h₁ hn).trans (nstp_lift h₂))

theorem worker_norm {o blk : Nat} {sof : Option SoftPart} (he : sof = none → blk = o) :
    ∀ (nd : Need) (x : Nat) (tgt : Need) (s s' : GenSf TM),
    workerLoopS o blk sof x nd tgt s = some ((),s') → (∀ p, sof = some p → NormT tgt) → NStp s s' := by
  intro nd
  induction nd with
  | none | both | lax | this =>
    intro x tgt s s' h hn
    simp only [workerLoopS] at h
    exact norm_at he h hn
  | pair a b ih jh =>
    intro x tgt s s' h hn
    cases tgt with
    | none =>
      simp only [workerLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact NStp.refl _
    | this | both =>
      simp only [workerLoopS] at h
      exact rebuild_norm he h hn
    | pair u v =>
      simp only [workerLoopS] at h
      obtain ⟨_,_,h1,h2⟩ := bindS_some h
      exact (ih _ u _ _ h1 (fun p hp => (hn p hp).2.1)).trans (jh _ v _ _ h2 (fun p hp => (hn p hp).2.2))
    | lax _ _ u v =>
      simp only [workerLoopS] at h
      obtain ⟨_,_,h0,h⟩ := bindS_some h
      obtain ⟨_,_,h1,h2⟩ := bindS_some h
      exact ((nstp_lift h0).trans (ih _ u _ _ h1 (fun p hp => (hn p hp).1))).trans
        (jh _ v _ _ h2 (fun p hp => (hn p hp).2))

theorem worker_entry_norm {nedIn : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    (h : workerSureS nedIn o sur less s = some ((), s'))
    (hE : ∀ p, HoonMap.get s.sofp o = some p → noLax sur.ned = true ∧ NormT sur.ned) : NStp s s' := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, hsane, hlok, hop, hsrl, hsoftc, hadd, hloop⟩ := workerSureS_parts h
  cases hp : HoonMap.get s.sofp o with
  | none =>
    simp only [hp] at hadd hloop
    have S0 : NStp s ⟨g1, s.soft, s.sofp⟩ := ⟨fun hR => hR, rfl⟩
    exact (S0.trans (nstp_lift hadd)).trans (worker_norm (fun _ => rfl) _ _ _ _ _ hloop (by simp))
  | some p =>
    simp only [hp] at hadd hloop
    obtain ⟨hnl, hnt⟩ := hE p hp
    have hnlo : noLax opn = true := by
      have := (laxOpen_noLax nedIn sur.ned (looks lok) hnl).1
      rw [hop] at this; exact this
    have hnto : NormT opn := by
      have := laxOpen_norm nedIn sur.ned (looks lok) hnt
      rw [hop] at this; exact this
    have hntT : NormT tgt := sureRequireLook_norm (sur := ⟨opn, lok⟩) hsrl hnlo hnto
    have S0 : NStp s ⟨g1, s.soft, s.sofp⟩ := ⟨fun hR => hR, rfl⟩
    exact (S0.trans (nstp_lift hadd)).trans (worker_norm (by simp) _ _ _ _ _ hloop (fun _ _ => hntT))

/-- The fold over the entries. -/
theorem worker_ents_norm {nedIn : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (fun o su => workerSureS nedIn o su less) L s = some ((), s') →
    (∀ e ∈ L, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true ∧ NormT e.sure.ned) → NStp s s'
  | [], s, s', h, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  | e :: rest, s, s', h, hE => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    have A := worker_entry_norm h1 (hE e (List.mem_cons_self ..))
    exact A.trans (worker_ents_norm rest s1 s' h2
      (fun e' he' p hp => hE e' (List.mem_cons_of_mem _ he') p (by rw [← A.2]; exact hp)))

theorem worker_walk_norm {nedIn : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (h : workerLazyS nedIn less o laz s = some ((), s'))
    (ho : ∀ p, HoonMap.get s.sofp o = some p → noLax laz.sure.ned = true ∧ NormT laz.sure.ned)
    (hE : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true ∧ NormT e.sure.ned)
    (hR : ReqNorm s) : ReqNorm s' := by
  unfold workerLazyS at h
  obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
  have A := worker_entry_norm h1 ho
  exact (A.trans (worker_ents_norm laz.ents s1 s' h2 (fun e he p hp => hE e he p (by rw [← A.2]; exact hp)))).1 hR


theorem WorkerWalk.splitReady {need : Bell → Option NeedOrd} {s1 : GenSf TM} {nex : NextL LS}
    (w : WorkerWalk need s1 nex) (ht : TreeEnts s1.sofp nex.laz.ents)
    (hn : ∀ b ned, need b = some ned → ordNoLax ned = true)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcpl : Complete (needToOrd nedF)) (ho : Total.OnlyRe s1.g g2)
    (hr : ∀ r ∈ flattenNeed nedF, s1.g.re ≤ r ∧ r < g2.re)
    (hco : workerLazyS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ReadySoft need s3 nex.th.there := by
  have A := w.soft
  have R := A.st
  have h1 := A.s1Pre
  have he : g2 = {s1.g with re := g2.re} := by obtain ⟨_,_,rfl⟩ := ho; rfl
  have le : s1.g.re ≤ g2.re := by obtain ⟨_,h,rfl⟩ := ho; exact h
  have hw := walkIn_of_s1 (nedF := nedF) h1 he le hr
  have hR1 : RI s1 (PendP s1 nex.laz) :=
    ⟨fun o e he => ReqsOK.mk (A.nod.1 o e he) (A.cov o e he) (A.rfree o e he), A.sh,
      fun o c hc' bO hbO op hop y hy => Or.inl ((BondPos.raw A.pos R.ok o c hc' bO hbO op hop y hy).2)⟩
  have hR2 : RI ⟨g2, s1.soft, s1.sofp⟩ (PendP s1 nex.laz) :=
    (grow_R R.ok hR1 he 0 [] (fun r hr => nomatch hr)).shrink (fun _ _ hh => Or.inl hh)
  have hK : (nex.laz.ents.map (·.o)).Nodup := by
    have := R.keys
    unfold KeysOK RunSpec.entries at this
    rw [List.map_map] at this
    exact this
  obtain ⟨P', hW, hX, hRI, -⟩ := worker_walk (s := {s1 with g := g2}) hcpl ht hco hw.1 hR2 R.ok.dom.nodes R.thNoLab hK
    (fun e he => ⟨fun p hp c hc' => (A.entR e he p hp c hc').shape,
      fun p hp c hc' q hq => A.nod.2 e.o p hp c hc' q hq, fun p hp c hc' => A.entR e he p hp c hc'⟩)
  have norm := worker_walk_norm hco (fun p hp => by have := A.st.thNoLab; rw [this] at hp; cases hp)
    (fun e he p hp => ⟨(A.s1Pre.ents e he).nolax p hp, A.enorm e he p hp⟩) A.rnorm
  exact ⟨(hW.pre.allOK hW.tries).noLab fun l => HoonMap.get_empty l,
    fun x _ he => hX.start HoonMap.empty he (hw.2.1 x),
    retPre_of_preR hW.pre hn hRI.sh (fun o e he => (hRI.reqs o e he).nodes) norm⟩

end Formalization.SkaModel.RunSpec
