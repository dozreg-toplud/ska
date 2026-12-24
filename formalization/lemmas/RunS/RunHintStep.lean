import lemmas.RunS.RunHintOp
import lemmas.RunS.RunVwComb
import lemmas.RunS.RunVwHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The steps of a hint that are no run of `$`, as what a call hands back

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES sections 6.4 to 6.6.  The forms of `[%11 p q]` that emit ops
(Hoon lines 4275 to 4302) are the run of the hinted formula between steps that only re-target the goal:
`+past-if` and the block `epil` before it, `+lazy-bound` and the block `prol` after it, and `+re` for the
register of a dynamic hint.  Each such step is stated here as a call that hands back a `next` (`PostN` from the
goal to the new `next`), so that the steps and the run compose by `PostN.then`:

* `PostN.same`: a step that changes no block (nothing, or a new register);
* `hop_post`: a step that emits one block that jumps to the goal's target, and hands back the goal's entries at
  that block (`emit_post`: the block of one op);
* `StOK_emitOp`: the state after a block of one op is well formed;
* `pastIfL_cases`, `lazyBound_cases`: the branches of `+past-if` and of `+lazy-bound`, in the terms of `+past`
  (`pastS`, `pastNex`); `pastL_emit`: the branch of `+past` that emits;
* `fillReq_empty`: a request whose sure need is empty does nothing.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Steps as calls -/

/-- **A step that changes no block hands the goal back.**  The blocks, the soft calls, the proxies and the tags
are the same; `re-gen` may have grown. -/
theorem PostN.same {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (region : List Nat)
    (ok' : StOK s') (hG : GoalN s laz th) (hst : StatPre s (CGoalL.next laz th) region)
    (hbo : s'.g.bo = s.g.bo) (hre : s.g.re ≤ s'.g.re)
    (hU : ∀ x, HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (hT : s'.g.tags = s.g.tags)
    (hSh : BlkShape s → BlkShape s' := by exact fun hS => hS.same rfl)
    (hB : s'.g.blocks = s.g.blocks := by rfl) : PostN s s' laz th region ⟨laz, th⟩ where
  shape := hSh
  celKeep := CelKeep.same hB
  parKeep := ParKeep.same hB
  entReg := EntReg.refl _ _
  celG := hG.cel.same hB
  defs := Defs.sameU hU hsoft
  once := fun x hx => (hG.once x hx).sameU hU hsoft
  ok := ok'
  bo_le := by rw [hbo]; exact Nat.le_refl _
  re_le := hre
  frame := fun o _ _ _ _ => hU o
  born := fun hs => BornP.same hs hsoft _
  chain := fun hs => ChainN.ofSame hs hsoft
  edges := fun hok => EJ.prepU hok _ hsoft (fun _ => [])
    (fun o => by rw [hU o]; cases HoonMap.get (unpM s.g) o <;> rfl)
  th_lax := fun _ h => h
  jumps := Jmps.ofKeep hsoft (fun o b' hb' => Or.inl ⟨o, b', by rw [← hU o]; exact hb', rfl⟩)
  own := ⟨Owns.sameF hsoft (BFr.of_all hU) hsofp, fun h => (by
    have h1 : s.g.bo ≤ th.there := h
    have h2 : th.there < s'.g.bo := unpM_lt ok' (by
      obtain ⟨b, hb, _⟩ := hG.th_blk
      rw [hU, hb]; rfl)
    rw [hbo] at h2; omega), hG.own.same hsoft⟩
  th_nojmp := fun h => h.monoU (fun o b' hb' => Or.inl ⟨o, b', by rw [← hU o]; exact hb', rfl⟩)
    (fun o c' hc' hk => NoJmp.soft_eq hsoft o c' hc' hk _)
  soft_keys := fun o _ h => by rw [hsoft]; exact h
  soft_old := fun o _ _ => by rw [hsoft]
  req_old := ReqOld.of_eq (fun o _ => by rw [hsoft])
  sofp_old := fun l _ _ => by rw [hsofp]
  cond_old := fun k _ => by rw [hcond]
  keep := fun o b hb => ⟨b, by rw [hU o]; exact hb, rfl⟩
  vw := fun _ _ _ _ => Total.VwN.same hB hcond hsoft hsofp
  front := fun o b _ hb _ => front_of_eq (hU o) hb
  th_args := hG.th_args
  th_new := Or.inr rfl
  th_blk := by obtain ⟨b, hb, hp⟩ := hG.th_blk; exact ⟨b, by rw [hU]; exact hb, hp⟩
  ent := fun q hq => ⟨Or.inr ⟨q, hq, rfl⟩, by
    rcases hG.ent q hq with ⟨b1, b2⟩ | b
    · exact Or.inl ⟨by rw [hU]; exact b1, by rw [hsoft]; exact b2⟩
    · exact Or.inr (by rw [hsofp]; exact b)⟩
  th_soft := by rw [hsoft]; exact hG.th_soft
  regs := fun r hr => ⟨Or.inr hr, Nat.lt_of_lt_of_le (hG.regs r hr) hre⟩
  nodup := hG.nodup
  ncond := fun r hr => by rw [hcond]; exact hG.ncond r hr
  cond := fun k e h => Or.inl (by rw [← hcond]; exact h)
  tags := fun o _ => by rw [hT]
  ent_tag := fun q hq t ht' => Or.inr ⟨q, hq, by
    rcases ht' with ht' | ⟨p, hp, ht'⟩
    · exact Or.inl (by rw [← hT]; exact ht')
    · exact Or.inr ⟨p, by rw [← hsofp]; exact hp, by rw [← hT]; exact ht'⟩⟩
  blk := fun x _ hb => by
    obtain ⟨q, hq, p, hp, hb⟩ := hb
    refine ⟨q, hq, p, by rw [← hsofp]; exact hp, ?_⟩
    rw [hsoft] at hb; exact hb
  lax := hst.lax laz (List.mem_singleton.2 rfl)
  norm := hst.norm laz (List.mem_singleton.2 rfl)
  normB := hst.normB laz (List.mem_singleton.2 rfl)
  keys := hst.keys laz (List.mem_singleton.2 rfl)
  lab_new := fun q hq p hp => Or.inr ⟨q, hq, p, by rw [← hsofp]; exact hp, rfl⟩
  names := Names.sameU hsoft hU hcond _ _
  fam := fun hF => FamG.sameS hsoft hsofp hU hcond hF

/-- **A step that emits one block that jumps to the goal's target hands back the goal's entries at the new
block**, with a need `laz'` that has the entries of the goal's need and no register but the goal's. -/
theorem hop_post {s s' : GenSf TM} {laz laz' : Lazy LS} {th : Jmp} {W : Prop} (region : List Nat)
    (hok : StOK s) (ok' : StOK s') (hG : GoalN s laz th)
    (hbo : s'.g.bo = s.g.bo + 1) (hre : s'.g.re = s.g.re)
    (hU : ∀ x, x < s.g.bo → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x)
    (hnew : ∃ b, HoonMap.get (unpM s'.g) s.g.bo = some b ∧ b.par = [])
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (hT : ∀ x, x < s.g.bo → HoonMap.get s'.g.tags x = HoonMap.get s.g.tags x)
    (hents : laz'.ents = laz.ents) (hregs : ∀ r ∈ lazyRegs laz', r ∈ lazyRegs laz)
    (hnd : (lazyRegs laz').Nodup) (hlax : laxOK laz' = true) (hnorm : NormA laz') (hnormB : NormB laz')
    (hkeys : KeysOK laz')
    (hJ : Jmps s s' (fun t => t = th.there)) (hN : ∀ x, NoDef s x → NoDef s' x)
    (hNJ : NoJmp s' s.g.bo) (hEJ : EJ s.g.bo s s' (fun t => t = th.there))
    (hSh : BlkShape s → BlkShape s') (hK : CelKeep s s') (hPK : ParKeep s s') (hCG : CelG s' laz' (jmp0 s.g.bo))
    (hV : W → Total.VwTodo → Total.VwN s s' laz th ⟨laz', jmp0 s.g.bo⟩) :
    PostN1 s s' laz th region ⟨laz', jmp0 s.g.bo⟩ W := by
  have hE : entries (A 0) laz' whole = entries (A 0) laz whole := by simp only [entries, hents]
  have hlt : ∀ q ∈ entries (A 0) laz whole, q.o < s.g.bo := fun q hq => (hG.ent q hq).lt hok
  exact
    { ok := ok'
      shape := hSh
      celKeep := hK
      parKeep := hPK
      entReg := EntReg.sub _ (fun q hq => by rw [hents] at hq; exact hq)
      celG := hCG
      defs := fun x _ _ h => hN x h
      once := fun x hx => hN x (hG.once x (hregs x hx))
      bo_le := by rw [hbo]; exact Nat.le_succ _
      re_le := by rw [hre]; exact Nat.le_refl _
      frame := fun o ho _ _ _ => hU o ho
      th_lax := fun h _ => absurd (show s.g.bo < s.g.bo from h) (Nat.lt_irrefl _)
      jumps := hJ
      th_nojmp := fun _ => hNJ
      edges := fun _ => hEJ
      born := fun hs => BornP.same hs hsoft _
      chain := fun hs => ChainN.ofSame hs hsoft
      own := hG.ownP hok (OwnAll.sameF hsoft (BFr.of_lt hok hU) hsofp) (Or.inl (Nat.le_refl _))
        (fun h => absurd (show s.g.bo < s.g.bo from h) (Nat.lt_irrefl _))
        (fun q hq => Or.inr ⟨q, (by rw [← hE]; exact hq), rfl⟩)
      soft_keys := fun o _ h => by rw [hsoft]; exact h
      soft_old := fun o _ _ => by rw [hsoft]
      req_old := ReqOld.of_eq (fun o _ => by rw [hsoft])
      sofp_old := fun l _ _ => by rw [hsofp]
      cond_old := fun k _ => by rw [hcond]
      keep := fun o b hb => ⟨b, by rw [hU o (unpM_lt hok (by rw [hb]; rfl))]; exact hb, rfl⟩
      vw := fun w hT _ _ => hV w hT
      front := fun o b _ hb _ => front_of_eq (hU o (unpM_lt hok (by rw [hb]; rfl))) hb
      th_args := rfl
      th_new := Or.inl (Nat.le_refl _)
      th_blk := hnew
      ent := fun q hq => by
        rw [hE] at hq
        refine ⟨Or.inr ⟨q, hq, rfl⟩, ?_⟩
        rcases hG.ent q hq with ⟨b1, b2⟩ | b
        · exact Or.inl ⟨by rw [hU q.o (unpM_lt hok b1)]; exact b1, by rw [hsoft]; exact b2⟩
        · exact Or.inr (by rw [hsofp]; exact b)
      th_soft := by rw [hsoft]; exact hok.soft_none (Nat.le_refl _)
      regs := fun r hr => ⟨Or.inr (hregs r hr), by rw [hre]; exact hG.regs r (hregs r hr)⟩
      nodup := hnd
      ncond := fun r hr => by rw [hcond]; exact hG.ncond r (hregs r hr)
      cond := fun k e h => Or.inl (by rw [← hcond]; exact h)
      tags := hT
      ent_tag := fun q hq t ht' => by
        rw [hE] at hq
        refine Or.inr ⟨q, hq, ?_⟩
        rcases ht' with ht' | ⟨p, hp, ht'⟩
        · exact Or.inl (by rw [← hT q.o (hlt q hq)]; exact ht')
        · rw [hsofp] at hp
          exact Or.inr ⟨p, hp, by rw [← hT p.o (hok.lab_lt hp)]; exact ht'⟩
      blk := fun x _ hb => by
        obtain ⟨q, hq, p, hp, hb⟩ := hb
        rw [hE] at hq
        refine ⟨q, hq, p, by rw [← hsofp]; exact hp, ?_⟩
        rw [hsoft] at hb; exact hb
      lax := hlax
      norm := hnorm
      normB := hnormB
      keys := hkeys
      lab_new := fun q hq p hp => by
        rw [hE] at hq
        exact Or.inr ⟨q, hq, p, by rw [← hsofp]; exact hp, rfl⟩ }

/-- A register that is no proxy is read as itself. -/
theorem unproxy_noProxy {c : TM (Nat × List Nat)} {x : Nat} (h : HoonMap.get c x = none) : unproxy c x = x := by
  unfold unproxy; rw [h]

/-- **The block of one op as a step of the families**, when the registers of the op, as the open code reads
them, are in no family. -/
theorem emit_fam {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (op : Pole) (hok : StOK s) (hG : GoalN s laz th)
    (hop : ∀ x ∈ Opt.poleRegs op, NoFam s (unproxy s.g.cond x)) (hF : FamG s laz) :
    FamG (emitS s ⟨[], [op], Termin.hop th⟩) laz ∧ FamFr s (emitS s ⟨[], [op], Termin.hop th⟩) := by
  obtain ⟨h1, f1, _⟩ := hF.1.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [op], Termin.hop th⟩ (fun x hx => Or.inr (hop x (by
      simp [Opt.finRegs, Opt.jmpRegs, hG.th_args] at hx; exact hx)))
  exact ⟨FamG.fly f1 h1 hF.2 hG.regs (fun _ _ => rfl), f1⟩

/-- The state after a block of one op that jumps to an old block, without arguments, is well formed, when the op
defines no register and reads registers of the state only. -/
theorem StOK_emitOp {s : GenSf TM} (hok : StOK s) {th : Jmp} (ha : th.args = []) (ht : th.there < s.g.bo)
    (hts : HoonMap.get s.soft th.there = none) (op : Pole) (hd : Opt.aliasDst op = none)
    (hu : ∀ x ∈ Opt.poleRegs op, x < s.g.re) : StOK (emitS s ⟨[], [op], Termin.hop th⟩) := by
  refine StOK_emit hok _ ?_ ?_ ?_ ?_
  · intro t ht'
    simp [finTargets] at ht'
    rw [ht']; exact ht
  · intro x hx
    simp [Opt.blockDefs, hd] at hx
  · intro x hx
    simp [Opt.finRegs, Opt.jmpRegs, ha] at hx
    exact hu x hx
  · intro t ht'
    simp [finTargets] at ht'
    rw [ht']; exact hts

/-- **The block of one op as a step**: from the goal `[%next laz th]` to `[%next laz [~ o]]`, `o` the new
block.  A HALF (the flag `False`): the op may read registers of no need (`%hde`, `%hme`), which are live at the
new block, so the clause (LIVE-REL) of a whole call is false of this step (ruled 2026-12-23 20:41).  Its view
is stated in the rider form, the registers of the op riding: `Total.VwG.emitOp` (`RunVwHint.lean`). -/
theorem emit_post {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (region : List Nat) (op : Pole) (hok : StOK s)
    (hG : GoalN s laz th) (hst : StatPre s (CGoalL.next laz th) region)
    (ok' : StOK (emitS s ⟨[], [op], Termin.hop th⟩)) (hd : Opt.aliasDst op = none) :
    PostN1 s (emitS s ⟨[], [op], Termin.hop th⟩) laz th region ⟨laz, jmp0 s.g.bo⟩ False :=
  hop_post (hV := fun h => h.elim) (hSh := fun hS => hS.emitHop hok.toLab [op] hG.th_args
      (unpM_lt hok (by obtain ⟨b, hb, _⟩ := hG.th_blk; rw [hb]; rfl)) (par_nil_of_unp hG.th_blk) hG.cel.thC
      (hc := BodyCel.ofOps _ (OpsCel.of_noSplit (fun p hp => by
        rw [List.mem_singleton.1 hp]; exact splitOf_of_noDst hd)))
      (hp := fun d hd' => by simp [opDsts, hd] at hd')
      (ho := OpsCel.of_noSplit (fun p hp => by
        rw [List.mem_singleton.1 hp]; exact splitOf_of_noDst hd))
      (hon := by simp [opDsts, hd]) (hfr := fun d hd' => by simp [opDsts, hd] at hd'))
    (hK := CelKeep.emitS _ _) (hPK := ParKeep.emitS _ _)
    (hCG := ⟨CelLab.emitS_new s (OpsCel.of_noSplit (fun p hp => by
        rw [List.mem_singleton.1 hp]; exact splitOf_of_noDst hd)),
      fun q hq => (hG.cel.entC q hq).emitS_old ((hG.ent q hq).lt hok) _,
      fun q hq => (hG.cel.entP q hq).emitS_old ((hG.ent q hq).lt hok) _⟩)
    region hok ok' hG rfl rfl (fun x hx => by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt hx)])
    ⟨_, by rw [get_unpM_emitS, if_pos rfl], rfl⟩ rfl rfl rfl (fun _ _ => rfl) rfl (fun _ h => h) hG.nodup
    (hst.lax laz (List.mem_singleton.2 rfl)) (hst.norm laz (List.mem_singleton.2 rfl))
    (hst.normB laz (List.mem_singleton.2 rfl)) (hst.keys laz (List.mem_singleton.2 rfl))
    (Jmps.emit _ _ (fun t ht => by simp [finTargets] at ht; exact Or.inr ht))
    (fun x h => h.emit _ (by simp [Opt.blockDefs, hd]))
    ((NoJmp.of_ge hok (Nat.le_refl _)).emit _ (fun hm => by
      obtain ⟨b, hb, _⟩ := hG.th_blk
      have := unpM_lt hok (show (HoonMap.get (unpM s.g) th.there).isSome = true by rw [hb]; rfl)
      have e : s.g.bo = th.there := List.mem_singleton.1 hm
      omega))
    (EJ.emit hok _ (fun t ht => by simp [finTargets] at ht; exact Or.inr ht))

/-! ## 2. The branches of `+past-if`, `+lazy-bound` and `+past` -/

/-- **The two branches of `+past-if`** (Hoon line 5197): the `next` as it is, when the looks of the sure part
are none but the noun itself and the sure need is sound for `nom`; or the block of `+past`. -/
theorem pastIfL_cases (snd : Nomm → NeedOrd → Bool) (nex : NextL LS) (nom : Nomm) (region : List Nat)
    (s s' : GenSf TM) (nex' : NextL LS) (hd : s.g.drop = false)
    (h : liftS (pastIfL snd nex nom region) s = some (nex', s')) :
    (nex' = nex ∧ s' = s ∧ HoonSet.small nex.laz.sure.lok = true ∧
      snd nom (needToOrd nex.laz.sure.ned) = true) ∨
    (sureEmpty nex.laz.sure = false ∧ s' = pastS s nex.th region ∧ nex' = pastNex s nex) := by
  unfold pastIfL at h
  by_cases hc : HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true
  · rw [if_pos hc] at h
    simp [liftS, pure, StateT.pure] at h
    exact Or.inl ⟨h.1.symm, h.2.symm, hc.1, hc.2⟩
  · rw [if_neg hc] at h
    cases he : sureEmpty nex.laz.sure with
    | true =>
      simp [liftS, emit, oo, emir, setTag, hd, bind, StateT.bind, pure, StateT.pure, liftO, entNe, he] at h
    | false =>
      refine Or.inr ⟨rfl, ?_⟩
      simp [liftS, emit, oo, emir, setTag, hd, bind, StateT.bind, pure, StateT.pure, liftO, entNe, he] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, h1.symm⟩
      rw [← h2]
      simp [pastS, tagS, emitS, hd]

/-- **`+lazy-bound`** (Hoon line 5860): the block of `+past`, always; the sure part is its entry when it asks
anything (`+ent-if`). -/
theorem lazyBound_cases (nex : NextL LS) (region : List Nat) (s s' : GenSf TM) (nex' : NextL LS)
    (hd : s.g.drop = false) (h : liftS (lazyBound nex region) s = some (nex', s')) :
    nex.th.args = [] ∧ s' = pastS s nex.th region ∧
      nex' = ⟨⟨Sure.bunt, entIf s.g.bo [] nex.laz.sure ++ nex.laz.ents⟩, jmp0 s.g.bo⟩ := by
  unfold lazyBound at h
  by_cases ha : nex.th.args = []
  · simp [liftS, emit, oo, emir, setTag, hd, bind, StateT.bind, pure, StateT.pure, ha] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨ha, ?_, h1.symm⟩
    rw [← h2]
    simp [pastS, tagS, emitS, hd]
  · simp [liftS, emit, oo, emir, setTag, hd, bind, StateT.bind, pure, StateT.pure, ha] at h

/-- The branch of `+past` that emits: the sure part asks something and `nom` is hinted. -/
theorem pastL_emit (cod : Bell → Option Bool) (nex : NextL LS) (nom : Nomm) (region : List Nat) (s : GenSf TM)
    (hd : s.g.drop = false) (he : sureEmpty nex.laz.sure = false) (hh : hinted cod nom = some true) :
    liftS (pastL cod nex nom region) s = some (pastNex s nex, pastS s nex.th region) := by
  unfold pastL
  rw [if_neg (by rw [he]; exact Bool.false_ne_true)]
  simp only [hh]
  simp [liftS, emit, oo, emir, setTag, hd, bind, StateT.bind, pure, StateT.pure, pastS, pastNex, tagS, emitS]

/-- A request whose sure need is empty does nothing. -/
theorem fillReq_empty (m : Regs) (o : Nat) (sur : Sure LS) (v : Noun) (f : Form) (h : sureEmpty sur = true) :
    fillReq m ⟨o, sur, v, f⟩ = some m := by
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hall : (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [(HoonSet.small_iff sur.lok).1 h.2 a ha, slot?_one]
    rfl
  show (if (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) then fillNeed f sur.ned v m else none) = _
  rw [if_pos hall, h.1]
  rfl

end Formalization.SkaModel.RunSpec
