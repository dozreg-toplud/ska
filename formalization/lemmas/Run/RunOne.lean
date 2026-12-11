import lemmas.Run.RunEquiv

/-! # (RUN) for `[%1 p]` toward a goal without a need (track RN1, 2026-12-10)

The case `[%1 *]` of `$` of `+run` (Hoon lines 3924 to 3936 for a goal `%done` or `%pick`).  It is the base case
that shows the hypotheses of `six_flat` (`RunSixS.lean`) can be met: `RunLaw` and `RunLawH` hold of `[%1 k]` for every `k`.

* `%done` (3927): a new register, the block `[~ [%imm k r]~ %don r]`.  The riders' sure parts are fetched at that
  block: under `%done` their nouns have the parts (`DoneRiders`), so the block returns `k`.
* `%pick` with `k` `0` or `1` (3933, 3934): no code, `then.nex` is the goal's target `z` or `o`.
* `%pick` with another `k` (3932): `+bomb`, the block `[~ ~ %bom ~]`.  It crashes with the trace it is entered
  with, whether a rider's fetch crashes first or not.

`one_flat` is the case for `runLCX` over any call law and hint setting; `run_one_flat` (`mono` `|`) and
`run_one_flat_H` (`mono` `&`) are its two instances.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## `+re` -/

/-- The state after `+re`. -/
def reS (s : GenSf TM) : GenSf TM := ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩

theorem re_eq (s : GenSf TM) : liftS re s = some (s.g.re, reS s) := rfl

theorem StOK_re {s : GenSf TM} (h : StOK s) : StOK (reS s) :=
  ⟨h.nodrop, h.lab, h.acyc, fun o b hb x hx => Nat.lt_succ_of_lt (h.defs o b hb x hx),
    fun k e hk => ⟨Nat.lt_succ_of_lt (h.cond k e hk).1, Nat.lt_succ_of_lt (h.cond k e hk).2⟩,
    fun o b hb x hx => Nat.lt_succ_of_lt (h.uses o b hb x hx)⟩

/-! ## A request that can be honoured -/

/-- Whether a need can be filled from a noun does not depend on the store. -/
theorem fillNeed_isSome : ∀ (n : Need) (v : Noun) (m m' : Regs),
    (fillNeed n v m).isSome = (fillNeed n v m').isSome
  | Need.none, _, _, _ => rfl
  | Need.this _, _, _, _ => rfl
  | Need.pair _ _, Noun.atom _, _, _ => rfl
  | Need.pair p q, Noun.cell a b, m, m' => by
    simp only [fillNeed]
    have h := fillNeed_isSome p a m m'
    cases h1 : fillNeed p a m with
    | none =>
      rw [h1] at h
      cases h2 : fillNeed p a m' with
      | none => rfl
      | some y => rw [h2] at h; cases h
    | some x =>
      rw [h1] at h
      cases h2 : fillNeed p a m' with
      | none => rw [h2] at h; cases h
      | some y => exact fillNeed_isSome q b x y
  | Need.both _ _ _, Noun.atom _, _, _ => rfl
  | Need.both r hd tl, Noun.cell a b, m, m' => by
    simp only [fillNeed]
    have h := fillNeed_isSome hd a (HoonMap.put m r (some (Noun.cell a b)))
      (HoonMap.put m' r (some (Noun.cell a b)))
    cases h1 : fillNeed hd a (HoonMap.put m r (some (Noun.cell a b))) with
    | none =>
      rw [h1] at h
      cases h2 : fillNeed hd a (HoonMap.put m' r (some (Noun.cell a b))) with
      | none => rfl
      | some y => rw [h2] at h; cases h
    | some x =>
      rw [h1] at h
      cases h2 : fillNeed hd a (HoonMap.put m' r (some (Noun.cell a b))) with
      | none => rw [h2] at h; cases h
      | some y => exact fillNeed_isSome tl b x y

theorem fillReq_isSome (m m' : Regs) (o o' : Nat) (sur : Sure LS) (v : Noun) :
    (fillReq m ⟨o, sur, v⟩).isSome = (fillReq m' ⟨o', sur, v⟩).isSome := by
  simp only [fillReq]
  split
  · exact fillNeed_isSome _ _ _ _
  · rfl

/-- The sure parts of riders whose nouns have the parts can be fetched. -/
theorem fills_ridersS_isSome (o : Nat) : ∀ (rs : List (Lazy LS × Noun)) (m : Regs),
    (∀ r ∈ rs, hasParts r.1.sure r.2 = true) → (fills m (ridersS o rs)).isSome = true
  | [], _, _ => rfl
  | r :: rs, m, h => by
    simp only [ridersS, List.map_cons, fills_cons]
    have h1 : (fillReq m ⟨o, r.1.sure, r.2⟩).isSome = true := by
      rw [fillReq_isSome m HoonMap.empty o 0]; exact h r (by simp)
    cases hf : fillReq m ⟨o, r.1.sure, r.2⟩ with
    | none => rw [hf] at h1; cases h1
    | some m1 => exact fills_ridersS_isSome o rs m1 (fun r' hr' => h r' (by simp [hr']))

/-! ## A run that is one block -/

/-- With no soft call open, `Run` from a block: that block, then the rest. -/
theorem Run_block {s : GenSf TM} (hsf : softFree s = true) (w : World σ) (o : Nat) (b : Blob) (rq : List Req)
    (hb : HoonMap.get (unpM s.g) o = some b) :
    Run w s ⟨[], o⟩ rq =
      ((blockStep w.O (A 0) b ((rq ++ w.frames).filter (·.o == o)) w.st w.store w.trace ⟨[], o⟩).bind
        (runCont (runFrom w.O (unpM s.g) (rq ++ w.frames) (A 0)))).map (·.1) := by
  rw [Run_softFree _ _ _ _ hsf, runFrom_eq]
  show ((HoonMap.get (unpM s.g) o).bind _).map _ = _
  rw [hb]; rfl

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

theorem entries_ofSure (v : Noun) (s : Sure LS) : entries v (ofSure s) = [] := rfl

theorem lazyRegs_bunt : lazyRegs (ofSure (Sure.bunt : Sure LS)) = [] := rfl

/-- The requests at a new block: the sure part of the need handed back, then the sure parts of the riders. -/
theorem new_block_reqs {s : GenSf TM} (hok : StOK s) (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun))
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1))) :
    ((about subj s.g.bo (ofSure Sure.bunt) ++ riders s.g.bo rs) ++ w.frames).filter (·.o == s.g.bo) =
      ⟨s.g.bo, Sure.bunt, subj⟩ :: ridersS s.g.bo rs := by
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
      Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (k : Noun) :
    RunLawG (fun goal region => liftS (runLCX env call hint sup (Nomm.n1 k) goal region)) env code
      (Nomm.n1 k) := by
  intro goal region sa sb nex h hflat
  refine ⟨fun hsf => by rw [← softFree_congr (liftS_soft h).1]; exact hsf, fun hsf hok hG _ => ?_⟩
  have href : ∀ (n : Nat) (tr : Trace) (subj : Noun),
      nommF libT (A 0) code (n + 1) tr subj (Nomm.n1 k) = some (Tone.zero k) := fun _ _ _ => rfl
  cases goal with
  | next laz th => cases hflat
  | done =>
    simp only [runLCX] at h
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
      rw [get_unpM_emitS]; exact if_pos rfl
    refine ⟨⟨StOK_emit hok1 _ (by simp [finTargets]) (by simp [Opt.blockDefs, Opt.aliasDst, reS])
        (by simp [Opt.poleRegs, Opt.finRegs, reS]),
      Nat.le_succ _, Nat.le_succ _, ?_, rfl, Or.inl (Nat.le_refl _), ⟨_, hb, rfl⟩, ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ _ h => h, fun q hq => (by cases hq)⟩, ?_⟩
    · intro o ho
      rw [get_unpM_emitS]
      show (if o = sa.g.bo then _ else _) = _
      rw [if_neg (Nat.ne_of_lt ho)]; rfl
    · intro q hq; cases hq
    · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
    · intro σ w subj rs fuel hW hN _ hDR _ _ _ hS
      cases fuel with
      | zero => simp [nommF] at hS
      | succ n =>
        show RunSpec.blur (Run w _ ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure Sure.bunt) ++ riders sa.g.bo rs)) =
          RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n1 k) with
            | some (Tone.zero v) => K w sa CGoalL.done v rs
            | x => x)
        rw [href, Run_block hsf w _ _ _ hb]
        have e := new_block_reqs hok w subj rs hW hN
        have e' : ((about subj sa.g.bo (ofSure Sure.bunt) ++ riders sa.g.bo rs) ++ w.frames).filter
            (·.o == sa.g.bo) = ⟨sa.g.bo, Sure.bunt, subj⟩ :: ridersS sa.g.bo rs := e
        rw [e']
        have hfs := fills_ridersS_isSome sa.g.bo rs w.store (hDR rfl)
        cases hf : fills w.store (ridersS sa.g.bo rs) with
        | none => rw [hf] at hfs; cases hfs
        | some regs2 =>
          rw [blockStep_imm_don _ _ _ _ _ _ _ _ regs2 _ (by rw [fills_cons, fillReq_bunt]; exact hf)]
          rfl
  | pick z o =>
    simp only [runLCX] at h
    obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩⟩ := hG
    have hG' : GoalOK sa (CGoalL.pick z o) := ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩⟩
    -- `then.nex` is a target of the goal: the request of `*sure` in front of the riders does nothing
    have old : ∀ (t : Jmp), t.there < sa.g.bo → softFree sa = true →
        ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)),
          Run w sa t (about subj t.there (ofSure Sure.bunt) ++ riders t.there rs) =
            Run w sa t (riders t.there rs) := fun t ht hsf σ w subj rs =>
      Run_frame hsf hsf hok (fun _ _ => rfl) w w rfl rfl rfl rfl _ _ (fun x _ m => by
        rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, List.filter_cons]
        split
        · rw [fills_cons]
          show (fillReq m ⟨t.there, Sure.bunt, subj⟩).bind _ = _
          rw [fillReq_bunt]; rfl
        · rfl) t ht
    by_cases hk0 : k = A 0
    · rw [if_pos hk0] at h
      simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hz : z.there < sa.g.bo := GoalOK.pickT_lt hok hG' (Or.inl rfl)
      refine ⟨⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, hza, Or.inr (Or.inl rfl), ⟨bz, hbz, hpz⟩,
        ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ _ h => h, fun q hq => (by cases hq)⟩, ?_⟩
      · intro q hq; cases hq
      · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
      · intro σ w subj rs fuel _ _ _ _ _ _ _ hS
        cases fuel with
        | zero => simp [nommF] at hS
        | succ n =>
          show RunSpec.blur (Run w sa z (about subj z.there (ofSure Sure.bunt) ++ riders z.there rs)) =
            RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n1 k) with
              | some (Tone.zero v) => K w sa (CGoalL.pick z o) v rs
              | x => x)
          rw [href, old z hz hsf, hk0]
          simp only [K, if_true]
    · rw [if_neg hk0] at h
      by_cases hk1 : k = A 1
      · rw [if_pos hk1] at h
        simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ho' : o.there < sa.g.bo := GoalOK.pickT_lt hok hG' (Or.inr rfl)
        refine ⟨⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, hoa, Or.inr (Or.inr rfl),
          ⟨bo, hbo, hpo⟩, ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ _ h => h, fun q hq => (by cases hq)⟩, ?_⟩
        · intro q hq; cases hq
        · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
        · intro σ w subj rs fuel _ _ _ _ _ _ _ hS
          cases fuel with
          | zero => simp [nommF] at hS
          | succ n =>
            show RunSpec.blur (Run w sa o (about subj o.there (ofSure Sure.bunt) ++ riders o.there rs)) =
              RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n1 k) with
                | some (Tone.zero v) => K w sa (CGoalL.pick z o) v rs
                | x => x)
            rw [href, old o ho' hsf, hk1]
            have h10 : ¬ (A 1 : Noun) = A 0 := by decide
            simp only [K, if_neg h10, if_true]
      · rw [if_neg hk1] at h
        simp only [bombL] at h
        rw [liftS_bind] at h
        obtain ⟨ob, s2, hob, h⟩ := bind_some h
        rw [emit_eq sa _ hok.nodrop] at hob
        cases hob
        simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb : HoonMap.get (unpM (emitS sa ⟨[], [], Termin.bom Option.none⟩).g) sa.g.bo =
            some ⟨[], [], Termin.bom Option.none⟩ := by
          rw [get_unpM_emitS]; exact if_pos rfl
        refine ⟨⟨StOK_emit hok _ (by simp [finTargets]) (by simp [Opt.blockDefs]) (by simp [Opt.finRegs]),
          Nat.le_succ _, Nat.le_refl _, ?_, rfl, Or.inl (Nat.le_refl _), ⟨_, hb, rfl⟩, ?_, ?_, List.nodup_nil, (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ _ h => h, fun q hq => (by cases hq)⟩, ?_⟩
        · intro x hx
          rw [get_unpM_emitS, if_neg (Nat.ne_of_lt hx)]
        · intro q hq; cases hq
        · intro x hx; rw [lazyRegs_bunt] at hx; cases hx
        · intro σ w subj rs fuel _ _ _ _ _ _ _ hS
          cases fuel with
          | zero => simp [nommF] at hS
          | succ n =>
            show RunSpec.blur (Run w _ ⟨[], sa.g.bo⟩
                (about subj sa.g.bo (ofSure Sure.bunt) ++ riders sa.g.bo rs)) =
              RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n1 k) with
                | some (Tone.zero v) => K w sa (CGoalL.pick z o) v rs
                | x => x)
            rw [href, Run_block hsf w _ _ _ hb, blockStep_bom]
            simp only [K, if_neg hk0, if_neg hk1, crash]
            rfl

/-- **(RUN) for `[%1 k]` toward a goal without a need, `mono` `|`.** -/
theorem run_one_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) : RunLaw env snd code sup (Nomm.n1 k) := by
  intro goal region sa sb nex h hflat
  have h' : liftS (runLCX env (callL env) Option.none sup (Nomm.n1 k) goal region) sa = some (nex, sb) := by
    cases goal with
    | next laz th => cases hflat
    | done => simpa [runLCS2, runLC, runLCG] using h
    | pick z o => simpa [runLCS2, runLC, runLCG] using h
  exact one_flat env code _ _ sup k goal region sa sb nex h' hflat

/-- **(RUN) for `[%1 k]` toward a goal without a need, `mono` `&`.** -/
theorem run_one_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) : RunLawH env snd code sup (Nomm.n1 k) :=
  one_flat env code _ _ sup k

end Formalization.SkaModel.RunSpec
