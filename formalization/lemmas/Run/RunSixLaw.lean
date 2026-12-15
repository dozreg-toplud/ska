import lemmas.Run.RunLerf

/-! # The law of `[%6 p q r]` from the laws of `p`, `q` and `r` (track RN1, 2026-12-15, on the flat lazy need)

`Law run env code nm`: what the induction over `+run` carries for the nomm `nm` compiled by `run`: (RUN) toward
goals without a need (`RunLawG`) and toward goals with a need (`RunLawNG`), each with what the call hands back
(`Post`, `PostN`) and with "the call closes no soft call".  All for final states with no soft call open.

**`law_six`**, **`law_six_H`**: `Law p → Law q → Law r → Law [%6 p q r]`, at `mono` `|` (`runLCS2`) and at `mono`
`&` (`runH`).  No other premise.

1. `+lerf` reading `sofp.gen` is `+lerf` in a state with no soft label (`twin_lerf`): `+lazy-soft-ok` answers
   yes there (`twin_lazySoftOk`), and the gate of the walk is the gate without labels (`twin_lerfGate`).
2. `six_parts`: the product of `[%6 p q r]` has the parts that `lo` names outright, from the laws of `+lay-of`
   and `+lax-ord` (`law_layOf`, `law_laxOrd`).
3. `lerf_mid`, `lerf_then`: the law of `+lerf` (`lerf_law`) in front of the law of the case toward the need
   without entries that `+lerf` hands back.
4. `sixNextLCS_law`, `sixNextLC_law`: the case toward `[%next laz th]` (Hoon lines 4201 to 4207).  With no entry
   that asks, it is the one fork (`six_next_simple`).  With one, `+lerf` answers a need without entries
   (`lerf_law`: it never answers `~` in a state with no soft label, so the path of `+kerf` is not taken), and the
   case is the one fork toward that need.
5. `Law`, `law_one`, `law_one_H` (the law of `[%1 k]`, no premise), `law_six`, `law_six_H`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `+lerf` reading `sofp.gen` -/

/-- A step that is `pure a0` on the code, in front of a step: the twin of the step at `a0`. -/
theorem Twin.pureBind {α β : Type} {f : CMS TM α} {a0 : α} {k : α → CMS TM β} {k0 : CM TM β}
    (hf : Twin f (Pure.pure a0)) (hk : ∀ a, SMono (k a)) (hk0 : Twin (k a0) k0) : Twin (f >>= k) k0 := by
  refine ⟨SMono.bind hf.1 hk, fun s b s' h hl => ?_⟩
  obtain ⟨a, s1, h1, h2⟩ := bind_some h
  obtain ⟨e1, e2, e3⟩ := hf.2 s a s1 h1 hl
  have e3' : some (a0, s.g) = some (a, s1.g) := e3
  injection e3' with e3'
  injection e3' with ea eg
  subst ea
  have hl1 : NoLabel s1 := fun o => by rw [e2]; exact hl o
  obtain ⟨f1, f2, f3⟩ := hk0.2 s1 b s' h2 hl1
  exact ⟨f1.trans e1, f2.trans e2, by rw [eg]; exact f3⟩

theorem SMono.softSaneGot (l : Nat) (sur : Sure LS) : SMono (softSaneGot l sur : CMS TM SoftPart) :=
  SMono.of_soft (fun s a s' h => by
    unfold Comp.softSaneGot at h
    cases hg : HoonMap.get s.sofp l with
    | none => rw [hg] at h; cases h
    | some c =>
      rw [hg] at h
      simp only [Option.bind_some] at h
      split at h
      · cases h; rfl
      · cases h)

/-- The gate of `+lazy-soft-ok` answers yes at a block that is no soft label. -/
theorem twin_softOkEnt (lo : NeedOrd) (e : LazyEnt LS) : Twin (softOkEnt lo e) (Pure.pure true : CM TM Bool) := by
  unfold softOkEnt
  refine Twin.sofp e.o (Twin.pure true) (fun sp => ?_)
  refine SMono.bind (SMono.softSaneGot _ _) (fun _ => ?_)
  split
  · exact SMono.crash
  · exact SMono.pure _

/-- `+lazy-soft-ok` answers yes in a state with no soft label. -/
theorem twin_lazySoftOk (lo : NeedOrd) :
    ∀ es : List (LazyEnt LS), Twin (lazySoftOk lo es) (Pure.pure true : CM TM Bool)
  | [] => by simp only [lazySoftOk]; exact Twin.pure true
  | e :: rest => by
    simp only [lazySoftOk]
    refine Twin.pureBind (twin_softOkEnt lo e) (fun b => ?_) ?_
    · cases b
      · simp only [Bool.false_eq_true, if_false]; exact SMono.pure _
      · simp only [if_true]; exact (twin_lazySoftOk lo rest).1
    · simp only [if_true]; exact twin_lazySoftOk lo rest

/-- The gate of the walk of `+lerf` reading `sofp.gen` is the gate at a block that is no soft label. -/
theorem twin_lerfGate (l : Need) (oLaz : Nat) (sur : Sure LS) :
    Twin (lerfGateS l oLaz sur) (lerfGate l oLaz sur) := by
  unfold lerfGateS lerfGate
  refine Twin.sofp oLaz ?_ ?_
  · simp only [softLookA, pure_bind]
    refine Twin.bind (Twin.lift _) (fun p => ?_)
    obtain ⟨t, lop⟩ := p
    simp only
    by_cases hn : t = Need.none
    · rw [if_pos hn, if_pos hn]; exact Twin.pure ()
    · rw [if_neg hn, if_neg hn]; exact Twin.lift _
  · intro sp
    refine SMono.bind (SMono.softLookA _ _) (fun _ => SMono.bind (SMono.lift _) (fun p => ?_))
    obtain ⟨t, lop⟩ := p
    simp only
    split
    · exact SMono.softEnd _
    · split
      · exact SMono.crash
      · exact SMono.bind (SMono.lift _) (fun _ => SMono.bind (SMono.lift _) (fun _ => SMono.softEnd _))

/-- **`+lerf` reading `sofp.gen` is `+lerf`** in a state with no soft label. -/
theorem twin_lerf (nex : NextL LS) (q r : Nomm) : Twin (lerfS nex q r) (lerf nex q r) := by
  unfold lerfS lerf
  refine Twin.bind (Twin.lift _) (fun lo => ?_)
  have rest : ∀ (l : Need) (o : Nat),
      Twin (do
        let (ned, ops) ← liftS (copyNeed nex.laz.sure.ned l [])
        liftS (addOps o ops)
        pure (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS)) : CMS TM (Option (NextL LS)))
        (do
        let (ned, ops) ← copyNeed nex.laz.sure.ned l []
        addOps o ops
        pure (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS)) : CM TM (Option (NextL LS))) :=
    fun l o => Twin.bind (Twin.lift _) (fun p => Twin.bind (Twin.lift _) (fun _ => Twin.pure _))
  have main : Twin (do
        let l ← liftS (needOrdAllocRegs lo)
        let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
        let s ← get
        if s.g.drop then pure () else walkLazyS (lerfGateS l) o (⟨Sure.bunt, nex.laz.ents⟩ : Lazy LS)
        let (ned, ops) ← liftS (copyNeed nex.laz.sure.ned l [])
        liftS (addOps o ops)
        pure (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS)) : CMS TM (Option (NextL LS)))
      (do
        let l ← needOrdAllocRegs lo
        let o ← emit ⟨[], [], Termin.hop nex.th⟩
        let g ← get
        if g.drop then pure () else walkLazy (lerfGate l) o (⟨Sure.bunt, nex.laz.ents⟩ : Lazy LS)
        let (ned, ops) ← copyNeed nex.laz.sure.ned l []
        addOps o ops
        pure (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS)) : CM TM (Option (NextL LS))) := by
    refine Twin.bind (Twin.lift _) (fun l => Twin.bind (Twin.lift _) (fun o => Twin.get (fun s => ?_)))
    by_cases hd : s.g.drop = true
    · simp only [hd, ↓reduceIte]; exact rest l o
    · simp only [hd]
      exact Twin.bind (twin_walkLazy (twin_lerfGate l) o _) (fun _ => rest l o)
  refine Twin.pureBind (twin_lazySoftOk lo _) (fun b => ?_) ?_
  · cases b
    · simp only [Bool.not_false, if_true]; exact SMono.pure _
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]; exact main.1
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]; exact main

/-! ## 2. The product of the case has the parts of `lo` -/

/-- The product of `[%6 p q r]` is a product of `q` or of `r`, so it fits the lay of one of them, and it has the
parts that `+lax-ord` asks for outright. -/
theorem six_parts {code : Bell → Option Nomm} {laz : Lazy LS} {p q r : Nomm} {lo : NeedOrd} {fuel : Nat}
    {t : Trace} {subj v : Noun} (hlo : loOf laz q r = some lo)
    (h : nommF libT (A 0) code fuel t subj (Nomm.n6 p q r) = some (Tone.zero v)) : hasPartsOrd lo v = true := by
  obtain ⟨w, a, b, ha, hb, rfl⟩ := loOf_parts hlo
  refine law_laxOrd w a b v ?_
  cases fuel with
  | zero => cases h
  | succ n =>
    have h' : nommStep libT (A 0) code (nommF libT (A 0) code n) (minkF libT (A 0) n) t subj (Nomm.n6 p q r) =
        some (Tone.zero v) := h
    simp only [nommStep] at h'
    obtain ⟨x, _, h'⟩ := tbind_zero h'
    cases x with
    | cell _ _ => cases h'
    | atom k =>
      match k, h' with
      | 0, h' => exact Or.inl (law_layOf code q Lay.p a subj v n t ha (fitsLay_p subj) h')
      | 1, h' => exact Or.inr (law_layOf code r Lay.p b subj v n t hb (fitsLay_p subj) h')
      | _ + 2, h' => cases h'

/-! ## 3. `+lerf` in front of the case -/

/-- **The state after `+lerf` is a state for the case toward the need it hands back**: the goal is well formed
there, the need has no entry, no pair of two `%none`s and no pair inside a `%lax` part. -/
theorem lerf_mid {s0 s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {lo : NeedOrd} {sur : Sure LS} {region : List Nat}
    (L : LerfPost s0 s1 laz th lo ⟨ofSure sur, jmp0 s0.g.bo⟩) :
    GoalN s1 (ofSure sur) (jmp0 s0.g.bo) ∧ StatPre s1 (CGoalL.next (ofSure sur) (jmp0 s0.g.bo)) region ∧
      noneEquivalentL (⟨Sure.bunt, (ofSure sur).ents⟩ : Lazy LS) = true := by
  refine ⟨⟨rfl, L.blk, fun x hx => (by cases hx), fun x hx => ?_, ?_, fun x hx => ?_⟩,
    StatPre.of_sure L.norm L.lax, rfl⟩
  · rw [lazyRegs_ofSure] at hx; exact (L.regs x hx).2
  · rw [lazyRegs_ofSure]; exact L.nodup
  · rw [lazyRegs_ofSure] at hx; exact L.ncond x hx

set_option maxHeartbeats 800000 in
/-- **`+lerf` and then the case.**  From the law of `+lerf` (`LerfPost`) and (RUN) of the case toward the need
that `+lerf` hands back, from the state after `+lerf`: (RUN) of the case toward the goal's need, from the state
before `+lerf`.  The form of the goal's need is the one that the law of `+lerf` gives for the form in which the
case meets the need of `+lerf`. -/
theorem lerf_then {env : CallEnv} {code : Bell → Option Nomm} {p q r : Nomm} {laz : Lazy LS} {th : Jmp}
    {region : List Nat} {s0 s1 s7 : GenSf TM} {lo : NeedOrd} {sur : Sure LS} {nex : NextL LS}
    (hlo : loOf laz q r = some lo) (L : LerfPost s0 s1 laz th lo ⟨ofSure sur, jmp0 s0.g.bo⟩)
    (hP : PostN s1 s7 (ofSure sur) (jmp0 s0.g.bo) region nex)
    (hR : RunEqN env code (Nomm.n6 p q r) (ofSure sur) (jmp0 s0.g.bo) s1 s7 nex)
    (hth : s1.g.bo ≤ nex.th.there) :
    PostN s0 s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s0 s7 nex := by
  have hbo := L.bo_lt
  have hre := L.re_le
  have hbo7 := hP.bo_le
  have hre7 := hP.re_le
  have hreg : ∀ x ∈ lazyRegs (ofSure sur), (s0.g.re ≤ x ∨ x ∈ lazyRegs laz) ∧ x < s1.g.re := fun x hx => by
    rw [lazyRegs_ofSure] at hx
    obtain ⟨h1, h2⟩ := L.regs x hx
    exact ⟨h1.imp id (fun h => mem_lazyRegs.2 (Or.inl h)), h2⟩
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure sur) whole → False := fun hx => by cases hx
  refine ⟨?_, ?_⟩
  · exact
      { ok := hP.ok
        bo_le := by omega
        re_le := by omega
        frame := fun o ho hne => by
          rw [hP.frame o (by omega) (fun x hx => (noE hx).elim)]
          exact L.frame o ho hne
        keep := fun o b hb => by
          obtain ⟨b1, hb1, hp1⟩ := L.keep o b hb
          obtain ⟨b2, hb2, hp2⟩ := hP.keep o b1 hb1
          exact ⟨b2, hb2, hp2.trans hp1⟩
        th_args := hP.th_args
        th_new := Or.inl (by omega)
        th_blk := hP.th_blk
        ent := fun x hx => by
          obtain ⟨h1, h2⟩ := hP.ent x hx
          refine ⟨Or.inl ?_, h2⟩
          rcases h1 with h1 | ⟨e, he, _⟩
          · omega
          · exact (noE he).elim
        regs := fun x hx => by
          obtain ⟨h1, h2⟩ := hP.regs x hx
          refine ⟨?_, h2⟩
          rcases h1 with h1 | h1
          · exact Or.inl (by omega)
          · exact (hreg x h1).1
        nodup := hP.nodup
        ncond := hP.ncond
        cond := fun k e hk => by
          rcases hP.cond k e hk with h1 | ⟨h1, h2⟩
          · rcases L.cond k e h1 with h3 | ⟨h3, h4⟩
            · exact Or.inl h3
            · exact Or.inr ⟨h3, Or.inr h4⟩
          · refine Or.inr ⟨by omega, ?_⟩
            rcases h2 with h2 | ⟨x, hx, _⟩
            · exact Or.inl h2
            · exact (noE hx).elim
        tags := fun o t ho ht => hP.tags o t (by omega) (by rw [L.tags o ho]; exact ht)
        ent_tag := fun x hx => by
          obtain ⟨t, h1, h2⟩ := hP.ent_tag x hx
          refine ⟨t, h1, ?_⟩
          rcases h2 with h2 | ⟨y, hy, _⟩
          · exact Or.inl h2
          · exact (noE hy).elim
        lax := hP.lax
        norm := hP.norm
        keys := hP.keys }
  · intro σ w subj rs fuel f hW hN hRA hO hFit hRide hSome
    have hRA' : (∀ b ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs b.1) ∧ RidersApart rs :=
      List.pairwise_cons.1 hRA
    have hW1 : WOld w s1 (ofSure sur :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
      rw [List.mem_cons] at hl
      rcases hl with rfl | hl
      · rcases (hreg x hmem).1 with h1 | h1
        · have := (hyr x hx).1; omega
        · exact (hyr x hx).2 laz (List.mem_cons_self ..) h1
      · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
    have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl => by
      obtain ⟨h1, h2⟩ := hN l hl
      refine ⟨fun x hx => by have := h1 x hx; omega, fun y hy => ?_⟩
      have h3 := h2 y hy
      cases hb : HoonMap.get (unpM s0.g) y.o with
      | none => rw [hb] at h3; cases h3
      | some b =>
        obtain ⟨b', hb', _⟩ := L.keep y.o b hb
        rw [hb']; rfl
    have hRA1 : RidersApart ((ofSure sur, A 0, whole) :: rs) := by
      refine List.pairwise_cons.2 ⟨fun b hb x hx hmem => ?_, hRA'.2⟩
      rcases (hreg x hx).1 with h1 | h1
      · have := (hN b.1 (List.mem_map_of_mem hb)).1 x hmem
        omega
      · exact hRA'.1 b hb x h1 hmem
    obtain ⟨f1, hE1⟩ := hR w subj rs fuel f hW1 hN1 hRA1 hO hFit hRide hSome
    have hE1' : RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => K w s1 (CGoalL.next (ofSure sur) (jmp0 s0.g.bo)) v f1 rs
          | x => x) := hE1
    show ∃ f', RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => K w s0 (CGoalL.next laz th) v f' rs
          | x => x)
    rw [hE1']
    cases hn : nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
    | none => exact ⟨whole, rfl⟩
    | some tq =>
      cases tq with
      | zero v =>
        obtain ⟨f', J⟩ := L.run w v f1 rs hW hN hRA (six_parts hlo hn)
        rw [riders_cons, riders_cons] at J
        exact ⟨f', congrArg RunSpec.blur J⟩
      | _ => exact ⟨whole, rfl⟩

/-- **`+lerf` on the code, at a goal of the case.**  It answers a need without entries at a new block, with the
law `LerfPost`. -/
theorem lerf_at {s0 s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {region : List Nat}
    {ler : Option (NextL LS)} (hl0 : lerf ⟨laz, th⟩ q r s0.g = some (ler, s1.g)) (e1 : s1.soft = s0.soft)
    (e2 : s1.sofp = s0.sofp) (hsf0 : softFree s0 = true) (hok : StOK s0) (hG : GoalN s0 laz th)
    (hpre : StatPre s0 (CGoalL.next laz th) region) :
    ∃ lo sur, loOf laz q r = some lo ∧ ler = some ⟨ofSure sur, jmp0 s0.g.bo⟩ ∧
      LerfPost s0 s1 laz th lo ⟨ofSure sur, jmp0 s0.g.bo⟩ := by
  have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
  obtain ⟨lo, nex', hlo, hres, L⟩ := lerf_law hl0 hsf0 hok hG (hpre.keys laz hm) (hpre.lax laz hm)
    (hpre.norm laz hm).1
  have es : (⟨s1.g, s0.soft, s0.sofp⟩ : GenSf TM) = s1 := by
    cases s1 with
    | mk g1 a b =>
      have e1' : a = s0.soft := e1
      have e2' : b = s0.sofp := e2
      subst e1' e2'; rfl
  rw [es] at L
  obtain ⟨⟨sur, ents⟩, th'⟩ := nex'
  have he : ents = [] := L.ents
  have ht : th' = jmp0 s0.g.bo := L.th_eq
  subst he ht
  exact ⟨lo, sur, hlo, hres, L⟩

/-! ## 4. The case toward a goal with a need -/

set_option maxHeartbeats 800000 in
/-- **(RUN) for `[%6 p q r]` toward `[%next laz th]`, `mono` `|`** (the model `sixNextLCS`), from (RUN) for
`p`, `q` and `r`. -/
theorem sixNextLCS_law (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (sa sb : GenSf TM) (nex : NextL LS) (h : sixNextLCS rp rq rr q r laz th region sa = some (nex, sb)) :
    (softFree sb = true → softFree sa = true) ∧
    (softFree sb = true → StOK sa → GoalN sa laz th → StatPre sa (CGoalL.next laz th) region →
      PostN sa sb laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th sa sb nex) := by
  unfold sixNextLCS at h
  by_cases hne : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [if_pos hne] at h
    obtain ⟨ler, s1, hl, h2⟩ := bind_some h
    cases ler with
    | some n =>
      have h2 : sixNextSimpleCS rp rq rr n.laz n.th region s1 = some (nex, sb) := h2
      have hsf1 : softFree sb = true → softFree s1 = true :=
        six_next_simple_soft env code rp rq rr p q r hp hq hr _ _ _ _ _ _ h2
      refine ⟨fun hsf => (twin_lerf _ q r).1 _ _ _ hl (hsf1 hsf), fun hsf hok hG hpre => ?_⟩
      obtain ⟨hsf0, e1, e2, hl0⟩ := (twin_lerf _ q r).use hl (hsf1 hsf) hok
      obtain ⟨lo, sur, hlo, hres, L⟩ := lerf_at hl0 e1 e2 hsf0 hok hG hpre
      cases hres
      obtain ⟨hG1, hpre1, hnone1⟩ := lerf_mid (region := region) L
      obtain ⟨P, R, hth⟩ := six_next_simple env code rp rq rr p q r hp hq hr (ofSure sur) (jmp0 sa.g.bo) region
        hnone1 s1 sb nex h2 hsf L.ok hG1 hpre1
      exact lerf_then hlo L P R hth
    | none =>
      obtain ⟨⟨out, pro⟩, s2, hk, h3⟩ := bind_some h2
      have h3 : sixNextSimpleCS rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s2 =
          some (nex, sb) := h3
      have hsf1 : softFree sb = true → softFree s1 = true := fun hsf =>
        (twin_kerf _).1 _ _ _ hk (six_next_simple_soft env code rp rq rr p q r hp hq hr _ _ _ _ _ _ h3 hsf)
      refine ⟨fun hsf => (twin_lerf _ q r).1 _ _ _ hl (hsf1 hsf), fun hsf hok hG hpre => ?_⟩
      obtain ⟨hsf0, e1, e2, hl0⟩ := (twin_lerf _ q r).use hl (hsf1 hsf) hok
      obtain ⟨lo, sur, hlo, hres, L⟩ := lerf_at hl0 e1 e2 hsf0 hok hG hpre
      cases hres
  · rw [if_neg hne] at h
    have hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true := by simpa using hne
    refine ⟨six_next_simple_soft env code rp rq rr p q r hp hq hr laz th region sa sb nex h,
      fun hsf hok hG hpre => ?_⟩
    obtain ⟨P, R, _⟩ := six_next_simple env code rp rq rr p q r hp hq hr laz th region hnone sa sb nex h hsf hok
      hG hpre
    exact ⟨P, R⟩

set_option maxHeartbeats 800000 in
/-- **The same at `mono` `&`** (the model `sixNextLC`, every step on the code alone). -/
theorem sixNextLC_law (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawG (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNG (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNG (fun g rg => liftS (rr g rg)) env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (sa sb : GenSf TM) (nex : NextL LS) (h : liftS (sixNextLC rp rq rr q r laz th region) sa = some (nex, sb)) :
    (softFree sb = true → softFree sa = true) ∧
    (softFree sb = true → StOK sa → GoalN sa laz th → StatPre sa (CGoalL.next laz th) region →
      PostN sa sb laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th sa sb nex) := by
  unfold sixNextLC at h
  by_cases hne : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [if_pos hne, liftS_bind] at h
    obtain ⟨ler, s1, hl, h2⟩ := bind_some h
    have e1 : s1.soft = sa.soft := (liftS_soft hl).1
    have e2 : s1.sofp = sa.sofp := liftS_sofp hl
    have hl0 : lerf ⟨laz, th⟩ q r sa.g = some (ler, s1.g) := (liftS_soft hl).2
    have hsfa : softFree s1 = true → softFree sa = true := fun hsf => by
      rw [← softFree_congr e1]; exact hsf
    cases ler with
    | some n =>
      have h2 : liftS (sixNextSimpleC rp rq rr n.laz n.th region) s1 = some (nex, sb) := h2
      have hsf1 : softFree sb = true → softFree s1 = true :=
        six_next_simple_soft_H env code rp rq rr p q r hp hq hr _ _ _ _ _ _ h2
      refine ⟨fun hsf => hsfa (hsf1 hsf), fun hsf hok hG hpre => ?_⟩
      obtain ⟨lo, sur, hlo, hres, L⟩ := lerf_at hl0 e1 e2 (hsfa (hsf1 hsf)) hok hG hpre
      cases hres
      obtain ⟨hG1, hpre1, hnone1⟩ := lerf_mid (region := region) L
      obtain ⟨P, R, hth⟩ := six_next_simple_H env code rp rq rr p q r hp hq hr (ofSure sur) (jmp0 sa.g.bo) region
        hnone1 s1 sb nex h2 hsf L.ok hG1 hpre1
      exact lerf_then hlo L P R hth
    | none =>
      have h2 : liftS (do
          let (out, pro) ← kerf ⟨laz, th⟩
          sixNextSimpleC rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region) s1 =
            some (nex, sb) := h2
      rw [liftS_bind] at h2
      obtain ⟨⟨out, pro⟩, s2, hk, h3⟩ := bind_some h2
      have h3 : liftS (sixNextSimpleC rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region) s2 =
          some (nex, sb) := h3
      have hsf1 : softFree sb = true → softFree s1 = true := fun hsf => by
        rw [← softFree_congr (liftS_soft hk).1]
        exact six_next_simple_soft_H env code rp rq rr p q r hp hq hr _ _ _ _ _ _ h3 hsf
      refine ⟨fun hsf => hsfa (hsf1 hsf), fun hsf hok hG hpre => ?_⟩
      obtain ⟨lo, sur, hlo, hres, L⟩ := lerf_at hl0 e1 e2 (hsfa (hsf1 hsf)) hok hG hpre
      cases hres
  · rw [if_neg hne] at h
    have hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true := by simpa using hne
    refine ⟨six_next_simple_soft_H env code rp rq rr p q r hp hq hr laz th region sa sb nex h,
      fun hsf hok hG hpre => ?_⟩
    obtain ⟨P, R, _⟩ := six_next_simple_H env code rp rq rr p q r hp hq hr laz th region hnone sa sb nex h hsf
      hok hG hpre
    exact ⟨P, R⟩

/-! ## 5. The law of a nomm, and the step of the induction at `[%6 p q r]` -/

/-- **What the induction over `+run` carries for the nomm `nm` compiled by `run`**, for final states with no
soft call open: (RUN) toward goals without a need and toward goals with a need, each with what the call hands
back (`Post`, `PostN`) and with "the call closes no soft call". -/
structure Law (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop where
  flat : RunLawG run env code nm
  next : RunLawNG run env code nm

/-- **The law of `[%1 k]`, `mono` `|`**, with no premise: the base of the induction. -/
theorem law_one (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (k : Noun) : Law (runLCS2 env snd sup (Nomm.n1 k)) env code (Nomm.n1 k) :=
  ⟨run_one_flat env snd code sup k, one_next_S env snd code sup k⟩

/-- **The law of `[%1 k]`, `mono` `&`**, with no premise. -/
theorem law_one_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (k : Noun) : Law (runH env snd sup (Nomm.n1 k)) env code (Nomm.n1 k) :=
  ⟨run_one_flat_H env snd code sup k, one_next_H env snd code sup k⟩

/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `|`** (`runLCS2`). -/
theorem law_six (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q r : Nomm) (hp : Law (runLCS2 env snd sup p) env code p) (hq : Law (runLCS2 env snd sup q) env code q)
    (hr : Law (runLCS2 env snd sup r) env code r) :
    Law (runLCS2 env snd sup (Nomm.n6 p q r)) env code (Nomm.n6 p q r) :=
  ⟨six_flat env snd code sup p q r hp.flat hq.flat hr.flat, fun laz th region sa sb nex h => by
    have h' : sixNextLCS (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) q r laz th
        region sa = some (nex, sb) := by simpa only [runLCS2] using h
    exact sixNextLCS_law env code _ _ _ p q r hp.flat hq.next hr.next laz th region sa sb nex h'⟩

/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `&`** (`runH`, the lifted `runLCHR`). -/
theorem law_six_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q r : Nomm) (hp : Law (runH env snd sup p) env code p) (hq : Law (runH env snd sup q) env code q)
    (hr : Law (runH env snd sup r) env code r) :
    Law (runH env snd sup (Nomm.n6 p q r)) env code (Nomm.n6 p q r) :=
  ⟨six_flat_H env snd code sup p q r hp.flat hq.flat hr.flat, fun laz th region sa sb nex h => by
    have h' : liftS (sixNextLC (runLCHR env snd true sup p) (runLCHR env snd true sup q)
        (runLCHR env snd true sup r) q r laz th region) sa = some (nex, sb) := by
      simpa only [runH, runLCHR, runLCHG, runLCX] using h
    exact sixNextLC_law env code _ _ _ p q r hp.flat hq.next hr.next laz th region sa sb nex h'⟩

end Formalization.SkaModel.RunSpec
