import proofs.Total.ColCoerce
import proofs.Model.Ska.WorkerCoerce
import proofs.Sound.Workers.Rebuild

/-! A complete plan supplies both parts at a split. A whole demand there
allocates a new register, so the remainder uses the ordinary sure loop. -/
namespace Formalization.SkaModel.Total
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Worker

theorem rebuild_regs {nd : Need} (h : Complete (needToOrd nd)) (ax : Nat) (k : Sock) (g : Comp.Gen TM) :
    ∃ ops r g', softConsM [] nd ax k g = some (([],ops,r),g') ∧ OnlyRe g g' ∧
      ((∃ a b, nd = .pair a b) → g.re ≤ r ∧ r < g'.re) := by
  induction nd generalizing ax k g with
  | none | both | lax => cases h
  | this r => exact ⟨[],r,g,by simp [softConsM]; rfl,OnlyRe.refl _,by simp⟩
  | pair a b ih jh =>
    cases h with
    | pair ha hb =>
      obtain ⟨l,i,g₁,hl,h₁,-⟩ := ih ha (Hoon.pegF ax 2) (So.hed k) g
      obtain ⟨r,j,g₂,hr,h₂,-⟩ := jh hb (Hoon.pegF ax 3) (So.tel k) g₁
      refine ⟨l ++ r ++ [.con i j g₂.re],g₂.re,{g₂ with re := g₂.re+1},?_,
        (h₁.trans h₂).trans (.step _),fun _ => ⟨(h₁.trans h₂).le,Nat.lt_succ_self _⟩⟩
      rw [softConsM.eq_def]
      simp only [List.lookup_nil,bind,StateT.bind,hl,hr,Option.bind_some]
      rfl

structure WorkerPre (s : GenSf TM) (o blk : Nat) (sof : Option SoftPart) (x : Nat)
    (nd tgt : Need) : Prop where
  hsof : HoonMap.get s.sofp o = sof
  hblk : Blk s.g blk
  hloop : LoopOK s o
  hx : x ≠ 0
  hnolax : noLax nd = true
  complete : Complete (needToOrd nd)
  hnd : ∀ r ∈ flattenNeed nd, r < s.g.re ∧ r ∉ flattenNeed tgt
  htgt : ∀ r ∈ flattenNeed tgt, r < s.g.re

theorem WorkerPre.sub {s s' : GenSf TM} {o blk : Nat} {sof : Option SoftPart}
    {x x' : Nat} {nd tgt nd' tgt' : Need} (h : WorkerPre s o blk sof x nd tgt) (k : KeepsL s s') (hx : x' ≠ 0)
    (hnd : ∀ r ∈ flattenNeed nd', r ∈ flattenNeed nd) (htg : ∀ r ∈ flattenNeed tgt', r ∈ flattenNeed tgt)
    (hnl : noLax nd' = true) (hc : Complete (needToOrd nd')) :
    WorkerPre s' o blk sof x' nd' tgt' where
  hsof := by rw [k.sofp]; exact h.hsof
  hblk := h.hblk.keep k.g.keep
  hloop := h.hloop.keep k
  hx := hx
  hnolax := hnl
  complete := hc
  hnd := fun r hr => ⟨Nat.lt_of_lt_of_le (h.hnd _ (hnd r hr)).1 k.g.re, fun c => (h.hnd _ (hnd r hr)).2 (htg _ c)⟩
  htgt := fun r hr => Nat.lt_of_lt_of_le (h.htgt _ (htg r hr)) k.g.re

theorem rebuildS_ret {s : GenSf TM} {o blk x : Nat} {sof : Option SoftPart} {p q tgt : Need}
    (h : WorkerPre s o blk sof x (.pair p q) tgt) :
    Ret (rebuildS o blk sof x p q tgt : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  obtain ⟨ops,r,g',he,hr,hb⟩ := rebuild_regs h.complete 1 Sock.dunno s.g
  obtain ⟨lo,hi⟩ := hb (by simp)
  let s' := {s with g := g'}
  have k : KeepsL s s' := ⟨hr.keepsR,rfl,SoftHeads.of_eq rfl⟩
  have hp : LoopPre s' o blk sof none x (.both r p q) tgt := by
    refine ⟨h.hsof,h.hblk.keep k.g.keep,h.hloop.keep k,h.hx,by simp,
      by simpa [noLax] using h.hnolax,by simp [needToOrd],?_,
      fun i hi => Nat.lt_of_lt_of_le (h.htgt i hi) hr.le⟩
    intro i hi'
    have e : i = r ∨ i ∈ flattenNeed (.pair p q) := by simpa [flattenNeed] using hi'
    rcases e with rfl | hm
    · exact ⟨hi,fun c => Nat.not_lt_of_ge lo (h.htgt i c)⟩
    · exact ⟨Nat.lt_of_lt_of_le (h.hnd _ hm).1 hr.le,(h.hnd _ hm).2⟩
  unfold rebuildS
  refine Ret.bind (P := fun z t => z = ([],ops,r) ∧ t = s')
    ⟨_,_,by simp [Comp.liftS,he,s'],rfl,rfl⟩ fun z t ht => ?_
  obtain ⟨rfl,rfl⟩ := ht
  show Ret (ite _ crashS _) _ _
  rw [ite_eq_right (by simp)]
  refine Ret.bind (sureLoopS_ret _ _ _ _ _ hp) fun _ t' k' => ?_
  exact (Ret.liftL (addOps_retRR (hp.hblk.keep k'.g.keep) ops)).mono fun _ _ k'' => (k.trans k').trans k''

theorem workerLoopS_ret {o blk : Nat} {sof : Option SoftPart} : ∀ (nd : Need) (x : Nat)
    (tgt : Need) (s : GenSf TM), WorkerPre s o blk sof x nd tgt →
    Ret (workerLoopS o blk sof x nd tgt : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  intro nd
  induction nd with
  | none | both | lax => intro x tgt s h; cases h.complete
  | this r =>
    intro x tgt s h
    simp only [workerLoopS]
    exact sureLoopS_ret _ _ _ _ _ ⟨h.hsof,h.hblk,h.hloop,h.hx,by simp,h.hnolax,
      by simp [needToOrd],h.hnd,h.htgt⟩
  | pair p q ihp ihq =>
    intro x tgt s h
    have hnl : noLax p = true ∧ noLax q = true := by simpa [noLax] using h.hnolax
    cases h.complete with
    | pair hp hq =>
    cases tgt with
    | none => simp only [workerLoopS]; exact Ret.pure (KeepsL.refl s)
    | this | both => simp only [workerLoopS]; exact rebuildS_ret h
    | lax gg d th tt =>
      simp only [workerLoopS]
      refine Ret.bind (Ret.liftL (addOps_retRR h.hblk _)) fun _ s0 k0 => ?_
      refine Ret.bind (ihp _ th s0 (h.sub k0 (xDown_ne sof h.hx 2 (Or.inl rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.1 hp))
        fun _ s1 k1 => ?_
      exact (ihq _ tt s1 (h.sub (k0.trans k1) (xDown_ne sof h.hx 3 (Or.inr rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.2 hq)).mono
        fun _ _ k2 => (k0.trans k1).trans k2
    | pair tp tq =>
      simp only [workerLoopS]
      refine Ret.bind (ihp _ tp s (h.sub (KeepsL.refl s) (xDown_ne sof h.hx 2 (Or.inl rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.1 hp))
        fun _ s1 k1 => ?_
      exact (ihq _ tq s1 (h.sub k1 (xDown_ne sof h.hx 3 (Or.inr rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.2 hq)).mono
        fun _ _ k2 => k1.trans k2

structure WorkerShape (s : GenSf TM) (less : Cape) (ned : Need) (sur : Sure LS) : Prop where
  nolax : noLax ned = true
  regs : ∀ r ∈ flattenNeed ned, r < s.g.re ∧ r ∉ flattenNeed sur.ned
  complete : Complete (needToOrd ned)

theorem WorkerShape.keep {s s' : GenSf TM} {less : Cape} {ned : Need} {sur : Sure LS} (h : WorkerShape s less ned sur)
    (k : KeepsL s s') : WorkerShape s' less ned sur :=
  ⟨h.nolax, fun r hr => ⟨Nat.lt_of_lt_of_le (h.regs r hr).1 k.g.re, (h.regs r hr).2⟩, h.complete⟩

/-- **`+coerce-sure` returns** at a label with `GateOK`, for a shape with `WorkerShape`. -/
theorem workerSureS_ret {s : GenSf TM} {o : Nat} {sur : Sure LS} {less : Cape} {ned : Need}
    (hg : GateOK s o sur) (hs : WorkerShape s less ned sur) :
    Ret (workerSureS ned o sur less : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  obtain ⟨l, hl, hsub⟩ := coerceLok_some less hs.nolax hg.look
  have h0 : Look0 (⟨sur.ned, l⟩ : Sure LS) := fun c => hg.look (hsub 0 c)
  have hlokR : Ret (Comp.liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS) : CMS TM LS) s
      (fun l' s' => l' = l ∧ s' = s) := ⟨l, s, by simp [Comp.liftS, hl], rfl, rfl⟩
  unfold workerSureS
  refine Ret.bind (sofpGet_ret o s) fun sof s0 h0' => ?_
  obtain ⟨rfl, rfl⟩ := h0'
  cases hsf : HoonMap.get s.sofp o with
  | none =>
    refine Ret.bind (P := fun b s' => b = true ∧ s = s') ⟨true, s, rfl, rfl, rfl⟩ fun b s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    show Ret (ite _ crashS _) s _
    rw [ite_eq_right (by simp)]
    refine Ret.bind hlokR fun l' s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    have hsb := laxOpen_sub ned sur.ned (looks l')
    cases hop : laxOpen ned sur.ned (looks l') with
    | mk opn pre =>
    rw [hop] at hsb
    have hregs : NeedOK _ opn := ⟨hg.regs.1.sublist hsb, fun x hx => hg.regs.2 x (hsb.subset hx)⟩
    refine Ret.bind (sureRequireLook_retY (sur := ⟨opn, l'⟩) h0 hregs) fun nl s1 h1 => ?_
    obtain ⟨tgt, lop⟩ := nl
    obtain ⟨k1, -, hreg, -⟩ := h1
    show Ret (ite _ crashS _) s1 _
    rw [ite_eq_right (by simp)]
    have hb1 : Blk s1.g o := (hg.loop.plain hsf).keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hb1 _)) fun _ s2 k2 => ?_
    have k12 := k1.trans k2
    refine (workerLoopS_ret ned 1 tgt s2 ?_).mono fun _ _ k3 => k12.trans k3
    exact
      { hsof := by rw [k12.sofp]; exact hsf
        hblk := hb1.keep k2.g.keep
        hloop := hg.loop.keep k12
        hx := Nat.one_ne_zero
        hnolax := hs.nolax
        complete := hs.complete
        hnd := fun r hr => ⟨Nat.lt_of_lt_of_le (hs.regs r hr).1 k12.g.re, fun c => by
          rcases hreg r c with c1 | c1
          · exact (hs.regs r hr).2 (hsb.subset c1)
          · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs.regs r hr).1 c1.1)⟩
        htgt := fun r hr => by
          rcases hreg r hr with c1 | c1
          · exact Nat.lt_of_lt_of_le (hg.regs.2 r (hsb.subset c1)) k12.g.re
          · exact Nat.lt_of_lt_of_le c1.2 k2.g.re }
  | some sp =>
    obtain ⟨hlook, hnl, hbsp⟩ := hg.soft sp hsf
    refine Ret.bind (P := fun b s' => b = true ∧ s = s')
      ⟨true, s, by simp [softSane, hsf, hlook], rfl, rfl⟩ fun b s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    show Ret (ite _ crashS _) s _
    rw [ite_eq_right (by simp)]
    refine Ret.bind hlokR fun l' s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    have hsb := laxOpen_sub ned sur.ned (looks l')
    have hnx := laxOpen_noLax ned sur.ned (looks l') hnl
    cases hop : laxOpen ned sur.ned (looks l') with
    | mk opn pre =>
    rw [hop] at hsb hnx
    obtain ⟨hnlo, hpre⟩ := hnx
    have hpre' : pre = [] := hpre
    subst hpre'
    have hregs : NeedOK _ opn := ⟨hg.regs.1.sublist hsb, fun x hx => hg.regs.2 x (hsb.subset hx)⟩
    refine Ret.bind (sureRequireLook_retY (sur := ⟨opn, l'⟩) h0 hregs) fun nl s1 h1 => ?_
    obtain ⟨tgt, lop⟩ := nl
    obtain ⟨k1, hlop, hreg, -⟩ := h1
    have hlop' : lop = [] := hlop hnlo
    subst hlop'
    show Ret (ite _ crashS _) s1 _
    rw [ite_eq_right (by simp)]
    have hb1 : Blk s1.g sp.o := hbsp.keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hb1 _)) fun _ s2 k2 => ?_
    have k12 := k1.trans k2
    refine (workerLoopS_ret ned 1 tgt s2 ?_).mono fun _ _ k3 => k12.trans k3
    exact
      { hsof := by rw [k12.sofp]; exact hsf
        hblk := hb1.keep k2.g.keep
        hloop := hg.loop.keep k12
        hx := Nat.one_ne_zero
        hnolax := hs.nolax
        complete := hs.complete
        hnd := fun r hr => ⟨Nat.lt_of_lt_of_le (hs.regs r hr).1 k12.g.re, fun c => by
          rcases hreg r c with c1 | c1
          · exact (hs.regs r hr).2 (hsb.subset c1)
          · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs.regs r hr).1 c1.1)⟩
        htgt := fun r hr => by
          rcases hreg r hr with c1 | c1
          · exact Nat.lt_of_lt_of_le (hg.regs.2 r (hsb.subset c1)) k12.g.re
          · exact Nat.lt_of_lt_of_le c1.2 k2.g.re }

/-- The walk of `+coerce-lazy` over the entries returns. -/
theorem walkEntsWorker_ret {less : Cape} {ned : Need} : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, GateOK s e.o e.sure) → (∀ e ∈ es, WorkerShape s less ned e.sure) →
    Ret (walkEntsS (fun o su => workerSureS ned o su less) es : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  intro es
  induction es with
  | nil => intro s _ _; exact Ret.pure (KeepsL.refl s)
  | cons e r ih =>
    intro s hg hs
    simp only [walkEntsS]
    refine Ret.bind (workerSureS_ret (hg e List.mem_cons_self) (hs e List.mem_cons_self)) fun _ s1 k1 => ?_
    exact (ih s1 (fun e' he' => (hg e' (List.mem_cons_of_mem _ he')).keep k1.keepsM
        (fun hn => by rw [k1.sofp] at hn; exact hn))
      (fun e' he' => (hs e' (List.mem_cons_of_mem _ he')).keep k1)).mono fun _ _ k2 => k1.trans k2

/-- **`+coerce-lazy` returns**: `GateOK` and `WorkerShape` at the block of the `next` and at every entry. -/
theorem workerLazyS_ret {s : GenSf TM} {o : Nat} {laz : Lazy LS} {less : Cape} {ned : Need}
    (hg : GateOK s o laz.sure) (hs : WorkerShape s less ned laz.sure)
    (hge : ∀ e ∈ laz.ents, GateOK s e.o e.sure) (hse : ∀ e ∈ laz.ents, WorkerShape s less ned e.sure) :
    Ret (workerLazyS ned less o laz : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold workerLazyS
  refine Ret.bind (workerSureS_ret hg hs) fun _ s1 k1 => ?_
  exact (walkEntsWorker_ret laz.ents s1
    (fun e he => (hge e he).keep k1.keepsM (fun hn => by rw [k1.sofp] at hn; exact hn))
    (fun e he => (hse e he).keep k1)).mono fun _ _ k2 => k1.trans k2

end Formalization.SkaModel.Total
