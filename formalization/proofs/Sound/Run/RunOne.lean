import proofs.Sound.Run.RunEquiv
import proofs.Sound.Run.RunFamLeaf
import proofs.Sound.Run.RunNamesLeaf
import proofs.Sound.Run.RunVwLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for `[%1 p]` toward a goal without a need

The case `[%1 *]` of `$` of `+run` (Hoon lines 4606 to 4621 for a goal `%done` or `%pick`).  It is the base case
that shows the hypotheses of `six_flat` (`RunSix.lean`) can be met: `RunLawA` and `RunLawHA` hold of `[%1 k]` for every `k`.

* `%done` (4027): a new register, the block `[~ [%imm k r]~ %don r]`.  The riders' sure parts are fetched at that
  block: under `%done` their nouns have the parts (`DoneRiders`), so the block returns `k`.
* `%pick` with `k` `0` or `1` (4034, 4035): no code, `then.nex` is the goal's target `z` or `o`.
* `%pick` with another `k` (4033): `+bomb`, the block `[~ ~ %bom ~]`.  It crashes with the trace it is entered
  with, whether a rider's fetch crashes first or not.

`one_flat` is the case for `runLCX` over any call law and hint setting; `run_one_flat` (`mono` `|`) and
`run_one_flat_H` (`mono` `&`) are its two instances.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## `+re` -/

/-- The state after `+re`. -/
def reS (s : GenSf TM) : GenSf TM := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩

theorem re_eq (s : GenSf TM) : liftS re s = some (s.g.re, reS s) := rfl

theorem StOK_re {s : GenSf TM} (h : StOK s) : StOK (reS s) :=
  ⟨h.nodrop, h.lab, h.acyc, fun o b hb x hx => Nat.lt_succ_of_lt (h.defs o b hb x hx),
    fun k e hk => ⟨Nat.lt_succ_of_lt (h.cond k e hk).1, Nat.lt_succ_of_lt (h.cond k e hk).2⟩,
    fun o b hb x hx => Nat.lt_succ_of_lt (h.uses o b hb x hx), h.sofp, h.tagl, h.dom.same (Nat.le_refl _) rfl rfl rfl rfl h.soft.regs (fun _ _ hx => hx),
    h.soft.mono rfl rfl (Nat.le_refl _) (Nat.le_succ _) (fun _ h => h) (fun _ _ h => h), h.zero⟩

/-! ## A request that can be honoured -/

/-- Whether a request can be honoured depends neither on the store nor on the form. -/
theorem fillReq_isSome (m m' : Regs) (o o' : Nat) (sur : Sure LS) (v : Noun) (f f' : Form) :
    (fillReq m ⟨o, sur, v, f⟩).isSome = (fillReq m' ⟨o', sur, v, f'⟩).isSome := by
  simp only [fillReq]
  split
  · rw [fillNeed_isSome, fillNeed_isSome]
  · rfl

/-- The sure parts of riders whose nouns have the parts can be fetched. -/
theorem fills_ridersS_isSome (o : Nat) : ∀ (rs : List Rider) (m : Regs),
    (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) → (fills m (ridersS o rs)).isSome = true
  | [], _, _ => rfl
  | r :: rs, m, h => by
    simp only [ridersS, List.map_cons, fills_cons]
    have h1 : (fillReq m ⟨o, r.1.sure, r.2.1, r.2.2⟩).isSome = true := by
      rw [fillReq_isSome m HoonMap.empty o 0 _ _ r.2.2 whole]; exact h r (by simp)
    cases hf : fillReq m ⟨o, r.1.sure, r.2.1, r.2.2⟩ with
    | none => rw [hf] at h1; cases h1
    | some m1 => exact fills_ridersS_isSome o rs m1 (fun r' hr' => h r' (by simp [hr']))

/-! ## A run that is one block -/

/-- `RunS` from a block that is no block of a bond: that block, then the rest. -/
theorem RunS_block {s : GenSf TM} (w : World σ) (o : Nat) (b : Blob) (rq : List Req)
    (hb : HoonMap.get (unpM s.g) o = some b) (hso : HoonMap.get s.soft o = none) :
    RunS (gul := gul) w s ⟨[], o⟩ rq =
      ((blockStep w.O gul b ((rq ++ w.frames).filter (·.o == o)) w.st w.store w.trace ⟨[], o⟩).bind
        (runCont (runSoft w.O (unpM s.g) (softX w.O gul s (rq ++ w.frames)) (rq ++ w.frames) gul))).map
          (·.1) := by
  rw [RunS_eq, runSoft_eq]
  show ((HoonMap.get (unpM s.g) o).bind _).map _ = _
  rw [hb]
  simp only [Option.bind_some]
  rw [stepX_inert (j := ⟨[], o⟩) (softX_inert hso)]

/-- The block `[~ [%imm k x]~ %don x]` returns `k` when its requests can be honoured. -/
theorem blockStep_imm_don (O : Oracle σ) (scry : Noun) (k : Noun) (x o : Nat) (rqs : List Req) (st : σ)
    (regs regs2 : Regs) (trace : Trace) (h : fills regs rqs = some regs2) :
    blockStep O scry ⟨[], [Pole.imm k x], Termin.don x⟩ rqs st regs trace ⟨[], o⟩ =
      some (.inl (Tone.zero k, st)) := by
  have h' : rqs.foldlM fillReq regs = some regs2 := h
  simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, finStep, read, store,
    HoonMap.get_put]

/-- The block `[~ ~ %bom ~]` crashes with the trace it is entered with. -/
theorem blockStep_bom (O : Oracle σ) (scry : Noun) (miss : Option Nat) (o : Nat) (rqs : List Req) (st : σ)
    (regs : Regs) (trace : Trace) :
    blockStep O scry ⟨[], [], Termin.bom miss⟩ rqs st regs trace ⟨[], o⟩ = some (.inl (Tone.two trace, st)) := by
  simp only [blockStep, evalPass, evalPassLoop]
  cases hf : rqs.foldlM fillReq regs <;> simp [hf, runOps, finStep]

/-- The open code of an old block is the same behind a register and an `+emit`. -/
theorem BFr.emitRe {s : GenSf TM} (hok : StOK s) (b : Blob) : BFr s (emitS (reS s) b) :=
  BFr.of_lt hok (fun o ho => by rw [get_unpM_emitS, ite_eq_right (show o ≠ (reS s).g.bo from Nat.ne_of_lt ho)]; rfl)

theorem entries_ofSure (v : Noun) (s : Sure LS) (f : Form) : entries v (ofSure s) f = [] := rfl

theorem lazyRegs_bunt : lazyRegs (ofSure (Sure.bunt : Sure LS)) = [] := rfl

/-- The requests at a new block: the sure part of the need handed back, then the sure parts of the riders. -/
theorem new_block_reqs {s : GenSf TM} (hok : StOK s) (w : World σ) (subj : Noun) (f : Form) (rs : List Rider)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1))) :
    ((about subj s.g.bo (ofSure Sure.bunt) f ++ riders s.g.bo rs) ++ w.frames).filter (·.o == s.g.bo) =
      ⟨s.g.bo, Sure.bunt, subj, f⟩ :: ridersS s.g.bo rs := by
  have n2 : (riders s.g.bo rs).filter (·.o == s.g.bo) = ridersS s.g.bo rs :=
    riders_at_self _ rs (fun x hx => by have := hN.ridersE_lt hok x hx; omega)
  have n3 : w.frames.filter (·.o == s.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := (hW.frames x hx).1; omega)
  rw [about_eq, entries_ofSure]
  simp [List.filter_append, List.filter_cons, n2, n3, ofSure, Lazy.sure]

/-! ## The case -/

/-- **(RUN) for `[%1 k]` toward a goal without a need**, for `runLCX` over any call law and hint setting. -/
theorem one_flat (env : CallEnv) (code : Bell → Option Nomm)
    (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL LS → List Nat → CM TM (NextL LS))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (k : Noun)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {G : GenSf TM → Lazy LS → Prop}
    (hG0 : ∀ s sur, G s (ofSure sur)) (hm : hintMine env hint = Rets.one) :
    RunLawGA ans gul G pre (fun goal region => liftS (runLCX env call hint (Nomm.n1 k) goal region)) env code
      (Nomm.n1 k) := by
  intro goal region sa sb nex h hflat hps hok hG _
  refine ⟨hpre.same (liftS_soft h).1 hps, ?_⟩
  have href : ∀ (n : Nat) (tr : Trace) (subj : Noun),
      nommA libT gul ans (n + 1) tr subj (Nomm.n1 k) = some (Tone.zero k) := fun _ _ _ => rfl
  cases goal with
  | next laz th => cases hflat
  | done =>
    simp only [runLCX, hm] at h
    rw [liftS_bind] at h
    obtain ⟨r, s1, hr, h⟩ := bind_some h
    rw [re_eq] at hr
    cases hr
    rw [liftS_bind] at h
    obtain ⟨o, s2, ho, h⟩ := bind_some h
    rw [emit_eq (reS sa) _ hok.nodrop] at ho
    cases ho
    simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hok1 := StOK_re hok
    have hb : HoonMap.get (unpM (emitS (reS sa) ⟨[], [Pole.imm k sa.g.re], Termin.don sa.g.re⟩).g) sa.g.bo =
        some ⟨[], [Pole.imm k (unproxy sa.g.cond sa.g.re)], Termin.don (unproxy sa.g.cond sa.g.re)⟩ := by
      rw [get_unpM_emitS]; exact ite_eq_left rfl
    refine ⟨⟨StOK_emit hok1 _ (by simp [finTargets]) (by simp [Opt.blockDefs, Opt.aliasDst, reS])
        (by simp [Opt.poleRegs, Opt.finRegs, reS]) (by simp [finTargets]),
      Nat.le_succ _, Nat.le_succ _, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, Or.inl (Nat.le_refl _), ⟨_, hb, rfl⟩, ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ => rfl, fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl, ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
          fun _ => hok.soft_none (Nat.le_refl _), fun _ => rfl,
          Jmps.emitOf (sa := sa) (s := reS sa) rfl rfl (Nat.le_refl _) _ (by simp [finTargets]),
          Defs.emitOf (sa := sa) (s := reS sa) hok rfl rfl rfl _ (by simp [Opt.blockDefs, Opt.aliasDst]),
          Once.bunt _,
          fun h => (h.same (s' := reS sa) rfl rfl).emit _ (by simp [finTargets]), OwnP.ofAll hok (OwnAll.sameF rfl (BFr.emitRe hok _)) (fun _ => rfl) (fun q hq => by cases hq),
          fun _ => (EJ.emit hok1 _ (fun t ht => by simp [finTargets] at ht)).base rfl rfl, fun hs => BornP.same hs (by rfl) _,
          fun hH => have kk := (hH.emitRe hok hok1 rfl (fun _ => rfl) rfl (Nat.le_succ _)
              (⟨[], [Pole.imm k sa.g.re], Termin.don sa.g.re⟩ : Blob) (fun x hx => Or.inl (by
                simp [Opt.poleRegs, Opt.finRegs] at hx; omega)))
            ⟨FamG.ofSureFree kk.1 (fun x hx => by cases hx), kk.2.1⟩, Names.emitRe hok hok1 rfl (fun _ => rfl) rfl (Nat.le_refl _) _
              (fun x hx => Or.inl (by simp [Opt.poleRegs, Opt.finRegs] at hx; omega)), fun h => ChainN.ofSame h rfl, fun h => (BlkShape.same (s' := reS sa) h rfl).emitEnd hok1.toLab _ _ rfl (hp := by px_fresh hok) (hfr := by def_new hok), by cel_keep, by par_keep, by cel_new, fun _ _ _ => Total.VwF.immDon (s1 := sa) (s0 := reS sa) k sa.g.re rfl rfl rfl rfl rfl hok1⟩, ?_, hG0 _ _⟩
    · intro o ho
      rw [get_unpM_emitS]
      show (if o = sa.g.bo then _ else _) = _
      rw [ite_eq_right (Nat.ne_of_lt ho)]; rfl
    · intro q hq; cases hq
    · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
    · intro σ w subj rs fuel f hW hN _ hDR _ _ _ hS
      refine ⟨whole, ?_⟩
      cases fuel with
      | zero => simp [nommF, nommA] at hS
      | succ n =>
        show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
            | some (Tone.zero v) => KS (gul := gul) w sa CGoalL.done v whole rs
            | x => x)
        rw [href, RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _))]
        have e := new_block_reqs hok w subj f rs hW hN
        have e' : ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter
            (·.o == sa.g.bo) = ⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs := e
        rw [e']
        have hfs := fills_ridersS_isSome sa.g.bo rs w.store (hDR rfl)
        cases hf : fills w.store (ridersS sa.g.bo rs) with
        | none => rw [hf] at hfs; cases hfs
        | some regs2 =>
          rw [blockStep_imm_don _ _ _ _ _ _ _ _ regs2 _ (by rw [fills_cons, fillReq_bunt]; exact hf)]
          rfl
  | pick z o =>
    simp only [runLCX] at h
    obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩, hsz, hsoo⟩ := hG
    have hG' : GoalOK sa (CGoalL.pick z o) := ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩, hsz, hsoo⟩
    -- `then.nex` is a target of the goal: the request of `*sure` in front of the riders does nothing
    have old : ∀ (t : Jmp), t.there < sa.g.bo → HoonMap.get sa.sofp t.there = none →
        ∀ {σ : Type} (w : World σ) (subj : Noun) (f : Form) (rs : List Rider),
          RunS (gul := gul) w sa t (about subj t.there (ofSure Sure.bunt) f ++ riders t.there rs) =
            RunS (gul := gul) w sa t (riders t.there rs) := fun t ht hnl σ w subj f rs =>
      RunS_frame (gul := gul) hok (fun _ _ => rfl) w w rfl rfl rfl rfl _ _
        (fun x _ => HSame.of_labs rfl rfl rfl (by
          show labs sa _ = labs sa _
          rw [about_eq, entries_ofSure, List.cons_append, List.cons_append]
          show labs sa ([_] ++ _) = _
          rw [labs_append, labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact hnl)]; rfl) x)
        (fun x _ m => by
        rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, List.filter_cons]
        split
        · rw [fills_cons]
          show (fillReq m ⟨t.there, Sure.bunt, subj, f⟩).bind _ = _
          rw [fillReq_bunt]; rfl
        · rfl) t ht
    by_cases hk0 : k = A 0
    · rw [ite_eq_left hk0] at h
      simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hz : z.there < sa.g.bo := GoalOK.pickT_lt hok hG' (Or.inl rfl)
      refine ⟨⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hza, Or.inr (Or.inl rfl), ⟨bz, hbz, hpz⟩,
        ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ => rfl, fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl, ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
          fun h => absurd hz (Nat.not_lt.2 h), fun _ => rfl, Jmps.refl _ _, Defs.refl _ _, Once.bunt _, fun h => h, OwnP.ofAll hok (OwnAll.refl _) (fun _ => rfl) (fun q hq => by cases hq), fun _ => EJ.refl hok.elt _, fun hs => BornP.same hs (by rfl) _, fun hH => ⟨FamG.ofSureFree hH (fun x hx => by cases hx), FamFr.refl _⟩, Names.refl _ _ _, fun h => ChainN.ofSame h rfl, fun h => h, CelKeep.refl _, ParKeep.refl _, CelG.ofSure _ (GoalOK.pickT_cel hG' (Or.inl rfl)), fun _ _ _ => Total.VwF.same rfl rfl rfl rfl (List.Mem.head _)⟩, ?_, hG0 _ _⟩
      · intro q hq; cases hq
      · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
      · intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
        refine ⟨whole, ?_⟩
        cases fuel with
        | zero => simp [nommF, nommA] at hS
        | succ n =>
          show RunSpec.blur (RunS (gul := gul) w sa z (about subj z.there (ofSure Sure.bunt) f ++ riders z.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
              | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.pick z o) v whole rs
              | x => x)
          rw [href, old z hz (hok.not_label (by rw [hbz]; rfl)), hk0]
          simp only [KS, ite_true]
    · rw [ite_eq_right hk0] at h
      by_cases hk1 : k = A 1
      · rw [ite_eq_left hk1] at h
        simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ho' : o.there < sa.g.bo := GoalOK.pickT_lt hok hG' (Or.inr rfl)
        refine ⟨⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hoa, Or.inr (Or.inr rfl),
          ⟨bo, hbo, hpo⟩, ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ => rfl, fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl, ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
          fun h => absurd ho' (Nat.not_lt.2 h), fun _ => rfl, Jmps.refl _ _, Defs.refl _ _, Once.bunt _, fun h => h, OwnP.ofAll hok (OwnAll.refl _) (fun _ => rfl) (fun q hq => by cases hq), fun _ => EJ.refl hok.elt _, fun hs => BornP.same hs (by rfl) _, fun hH => ⟨FamG.ofSureFree hH (fun x hx => by cases hx), FamFr.refl _⟩, Names.refl _ _ _, fun h => ChainN.ofSame h rfl, fun h => h, CelKeep.refl _, ParKeep.refl _, CelG.ofSure _ (GoalOK.pickT_cel hG' (Or.inr rfl)), fun _ _ _ => Total.VwF.same rfl rfl rfl rfl (List.Mem.tail _ (List.Mem.head _))⟩, ?_, hG0 _ _⟩
        · intro q hq; cases hq
        · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
        · intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
          refine ⟨whole, ?_⟩
          cases fuel with
          | zero => simp [nommF, nommA] at hS
          | succ n =>
            show RunSpec.blur (RunS (gul := gul) w sa o (about subj o.there (ofSure Sure.bunt) f ++ riders o.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
                | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.pick z o) v whole rs
                | x => x)
            rw [href, old o ho' (hok.not_label (by rw [hbo]; rfl)), hk1]
            have h10 : ¬ (A 1 : Noun) = A 0 := by decide
            simp only [KS, ite_eq_right h10, ite_true]
      · rw [ite_eq_right hk1] at h
        simp only [bombL] at h
        rw [liftS_bind] at h
        obtain ⟨ob, s2, hob, h⟩ := bind_some h
        rw [emit_eq sa _ hok.nodrop] at hob
        cases hob
        simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb : HoonMap.get (unpM (emitS sa ⟨[], [], Termin.bom Option.none⟩).g) sa.g.bo =
            some ⟨[], [], Termin.bom Option.none⟩ := by
          rw [get_unpM_emitS]; exact ite_eq_left rfl
        refine ⟨⟨StOK_emit hok _ (by simp [finTargets]) (by simp [Opt.blockDefs]) (by simp [Opt.finRegs]) (by simp [finTargets]),
          Nat.le_succ _, Nat.le_refl _, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, Or.inl (Nat.le_refl _), ⟨_, hb, rfl⟩, ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ => rfl, fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl, ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
          fun _ => hok.soft_none (Nat.le_refl _), fun _ => rfl,
          Jmps.emit _ _ (by simp [finTargets]), Defs.emit hok _ (by simp [Opt.blockDefs]), Once.bunt _,
          fun h => h.emit _ (by simp [finTargets]), OwnP.ofAll hok (OwnAll.sameF rfl (BFr.emit hok _)) (fun _ => rfl) (fun q hq => by cases hq),
          fun _ => EJ.emit hok _ (fun t ht => by simp [finTargets] at ht), fun hs => BornP.same hs (by rfl) _,
          fun hH => have kk := (hH.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _)
              (⟨[], [], Termin.bom Option.none⟩ : Blob) (fun x hx => by simp [Opt.finRegs] at hx))
            ⟨FamG.ofSureFree kk.1 (fun x hx => by cases hx), kk.2.1⟩, Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) _
              (fun x hx => by simp [Opt.finRegs] at hx), fun h => ChainN.ofSame h rfl, fun h => h.emitEnd hok.toLab _ _ rfl, by cel_keep, by par_keep, by cel_new, fun _ _ _ => Total.VwF.bom (s1 := sa) (s0 := sa) _ rfl rfl rfl rfl rfl hok⟩, ?_, hG0 _ _⟩
        · intro x hx
          rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt hx)]
        · intro q hq; cases hq
        · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
        · intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
          refine ⟨whole, ?_⟩
          cases fuel with
          | zero => simp [nommF, nommA] at hS
          | succ n =>
            show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩
                (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
                | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.pick z o) v whole rs
                | x => x)
            rw [href, RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_bom]
            simp only [KS, ite_eq_right hk0, ite_eq_right hk1, crash]
            rfl

/-- **(RUN) for `[%1 k]` toward a goal without a need, `mono` `|`.**  At `%done` in a function that returns its
product in parts the law is taken as given (`hd`): it is the law toward `[%next ..]` behind `+done-next`. -/
theorem run_one_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (k : Noun) {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur))
    (hd : env.mine ≠ Rets.one →
      RunLawDoneA ans gul G (EnvIf Ev env.need env.mine) (runLCS2 env snd (Nomm.n1 k)) env code (Nomm.n1 k) env.mine) :
    RunLawA ans gul Ev G env snd code (Nomm.n1 k) := by
  intro goal region sa sb nex h hflat
  cases goal with
  | next laz th => cases hflat
  | pick z o =>
    have h' : liftS (runLCX env (callL env) Option.none (Nomm.n1 k) (CGoalL.pick z o) region) sa = some (nex, sb) := by
      simpa [runLCS2, runLC, runLCG] using h
    exact one_flat (gul := gul) env code _ _ k PreOK.envIf hG0 rfl (CGoalL.pick z o) region sa sb nex h' hflat
  | done =>
    by_cases hm : env.mine = Rets.one
    · have h' : liftS (runLCX env (callL env) Option.none (Nomm.n1 k) CGoalL.done region) sa = some (nex, sb) := by
        simpa [runLCS2, runLC, runLCG, hm] using h
      rw [hm]
      exact one_flat (gul := gul) env code _ _ k PreOK.envIf hG0 rfl CGoalL.done region sa sb nex h' hflat
    · exact fun hps hok _ hst => hd hm region sa sb nex h hps hok hst

/-- **(RUN) for `[%1 k]` toward a goal without a need, `mono` `&`.** -/
theorem run_one_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (k : Noun) {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) :
    RunLawHA ans gul G env snd code (Nomm.n1 k) :=
  one_flat (gul := gul) env code _ _ k PreOK.none hG0 rfl

end Formalization.SkaModel.RunSpec
