import lemmas.RunS.RunCall

/-! # The direct call that is not soft, toward a goal with a need (`mono` `|`)

Track RN1, round of 2026-12-16, Stage 4 part 3b (SPEC-CASES sections 5.2 (ALLOC), 5.6 (CALL), 5.7).

```
=^  sub-ned  gen  (need-ord-alloc-regs b-ned)        ::  the registers of the need of the call
...
=^  nex  gen  simple-next
=^  [out=@uwoo pro=@uvre]  gen  (kerf nex)
=^  o  gen  (emit ~ ~[(call-op ~ pro)] %hop ~ out)   ::  the block of the call
```

The registers of the need of the call are made BEFORE `+kerf`.  So in the state after `+kerf` they are old
registers, and the ending shared by the paths of a direct call (`direct_tail`), which is stated from a state in
which they are new, cannot start there.  It starts from the state after `+kerf` with `re-gen` set back to what
it was before `+need-ord-alloc-regs` (`rew`): the facts that `direct_tail` gives of the frame are true of that
state, and the run does not read `re-gen`.

Contents: `rew` and what does not read `re-gen`; `kerf_then_rew`, the frame facts of `+kerf` and then a case
whose base state has `re-gen` set back; `RunS_drop_freshN`, a request whose registers are all new does nothing
that the run sees; `call_core`, the law of the direct call that is not soft toward a need, from the state
before `+need-ord-alloc-regs`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. A state with `re-gen` set to another value -/

/-- The state with `re-gen` set to `N`. -/
def rew (s : GenSf TM) (N : Nat) : GenSf TM := ⟨{ s.g with re := N }, s.soft, s.sofp⟩

/-- The run does not read `re-gen`. -/
theorem RunS_rew (w : World σ) (s : GenSf TM) (N : Nat) (j : Jmp) (L : List Req) :
    RunS w (rew s N) j L = RunS w s j L := rfl

theorem rew_self (s : GenSf TM) : rew s s.g.re = s := rfl

/-- A well-formed state with `re-gen` higher is well formed. -/
theorem StOK_rew {s : GenSf TM} (h : StOK s) {M : Nat} (hM : s.g.re ≤ M) : StOK (rew s M) :=
  StOK_grow h h.nodrop (Nat.le_refl _) hM rfl rfl rfl id (fun _ h => h) (fun _ _ hb => Or.inl hb) h.tagl

/-- What `+need-ord-alloc-regs` does to the state: `re-gen` grows, and nothing else changes. -/
theorem alloc_rew {lo : NeedOrd} {sa s0 : GenSf TM} {l : Need}
    (h : liftS (needOrdAllocRegs lo) sa = some (l, s0)) :
    s0 = rew sa s0.g.re ∧ sa.g.re ≤ s0.g.re ∧ (flattenNeed l).Nodup ∧
      (∀ x ∈ flattenNeed l, sa.g.re ≤ x ∧ x < s0.g.re) ∧ needToOrd l = lo ∧ NoPNN l := by
  unfold liftS at h
  cases hg : needOrdAllocRegs lo sa.g with
  | none => rw [hg] at h; cases h
  | some r =>
    obtain ⟨l', g'⟩ := r
    rw [hg] at h
    have h' : some (l', ({ sa with g := g' } : GenSf TM)) = some (l, s0) := h
    have h'' := Option.some.inj h'
    have e1 : l' = l := congrArg Prod.fst h''
    have e2 : ({ sa with g := g' } : GenSf TM) = s0 := congrArg Prod.snd h''
    subst e1
    subst e2
    obtain ⟨e, hle, hnd, hx, ho, hn⟩ := alloc_sem lo sa.g g' l' hg
    refine ⟨?_, hle, hnd, hx, ho, hn⟩
    show ({ sa with g := g' } : GenSf TM) = rew sa g'.re
    unfold rew
    rw [e]

/-- The state after the blocks of a call, seen from the state before them with `re-gen` set back. -/
theorem CallExt.rew {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) {N : Nat}
    (hN : N ≤ s1.g.re) : CallExt (rew s1 N) s3 region where
  ok := X.ok
  bo_le := X.bo_le
  re_le := Nat.le_trans hN X.re_le
  frame := X.frame
  soft_old := X.soft_old
  sofp_old := X.sofp_old
  cond_old := fun k hk => X.cond_old k (Nat.lt_of_lt_of_le hk hN)
  cond := fun k e h => (X.cond k e h).imp id (fun ⟨h1, h2⟩ => ⟨Nat.le_trans hN h1, h2⟩)
  tags := X.tags

/-- A need without `%lax` holds no `%lax` part with a pair. -/
theorem laxInO_noLax : ∀ (o : NeedOrd), ordNoLax o = true → laxInO false o = true
  | NeedOrd.none, _ => rfl
  | NeedOrd.this, _ => rfl
  | NeedOrd.pair p q, h => by
    simp only [ordNoLax, Bool.and_eq_true] at h
    simp only [laxInO, laxInO_noLax p h.1, laxInO_noLax q h.2]; rfl
  | NeedOrd.both p q, h => by
    simp only [ordNoLax, Bool.and_eq_true] at h
    simp only [laxInO, laxInO_noLax p h.1, laxInO_noLax q h.2]; rfl
  | NeedOrd.lax _ _, h => by simp [ordNoLax] at h

/-! ## 2. `+kerf` and then a case whose base state has `re-gen` set back -/

set_option maxHeartbeats 800000 in
/-- **`+kerf` after registers were made, and then the case**: the frame facts.  `sa` is the state before the
registers, `+kerf` runs from `sa` with `re-gen` at `M`, and the case toward the one register of `+kerf` has its
frame facts from the state after `+kerf` with `re-gen` set back to that of `sa`.  Then the frame facts hold
from `sa` toward the goal's need.  (`kerf_thenS` of `RunSixSoft.lean` is this at `M = sa.g.re`.) -/
theorem kerf_then_rew {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s7 : GenSf TM} {M o r : Nat}
    {nex : NextL LS} (hM : sa.g.re ≤ M) (KF : KerfPostS (rew sa M) s1 laz th o r)
    (P : PostN (rew s1 sa.g.re) s7 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) region nex) :
    PostN sa s7 laz th region nex := by
  have ho : o = sa.g.bo := KF.o_eq
  have hr : r = M := KF.r_eq
  have hbo1 : s1.g.bo = sa.g.bo + 1 := KF.bo
  have hre1 : M < s1.g.re := KF.re_lt
  have hbo7 : s1.g.bo ≤ s7.g.bo := P.bo_le
  have hre7 : sa.g.re ≤ s7.g.re := P.re_le
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) whole → False :=
    fun hx => by cases hx
  exact
    { ok := P.ok
      bo_le := by omega
      re_le := hre7
      frame := fun x hx hne _ => by
        have e1 : HoonMap.get (unpM s7.g) x = HoonMap.get (unpM s1.g) x :=
          P.frame x (by show x < s1.g.bo; omega) (fun y hy => (noE hy).elim) (fun ⟨y, hy, _⟩ => noE hy)
        rw [e1]
        exact KF.frame x hx hne
      soft_keys := fun x hx h => P.soft_keys x (by show x < s1.g.bo; omega) (KF.soft_keys x h)
      soft_old := fun x hx hno => by
        have e1 : HoonMap.get s7.soft x = HoonMap.get s1.soft x :=
          P.soft_old x (by show x < s1.g.bo; omega) (fun y hy => (noE hy).elim)
        rw [e1]
        exact KF.soft_old x hno
      sofp_old := fun l hl hno => by
        have e1 : HoonMap.get s7.sofp l = HoonMap.get s1.sofp l :=
          P.sofp_old l (by show l < s1.g.bo; omega) (fun y hy => (noE hy).elim)
        rw [e1, KF.sofp l,
          if_neg (fun hmem => by
            obtain ⟨y, hy, hyo⟩ := List.mem_map.1 hmem
            exact hno y hy hyo)]
        rfl
      cond_old := fun k hk => by
        have e1 : HoonMap.get s7.g.cond k = HoonMap.get s1.g.cond k := P.cond_old k hk
        rw [e1]
        exact KF.cond_old k (Nat.lt_of_lt_of_le hk hM)
      keep := fun x b hb => by
        obtain ⟨K, hK⟩ := KF.keep x b hb
        obtain ⟨b2, hb2, hp2⟩ := P.keep x _ hK
        exact ⟨b2, hb2, hp2⟩
      th_args := P.th_args
      th_new := by
        rcases P.th_new with h1 | h1
        · exact Or.inl (by have h1' : s1.g.bo ≤ nex.th.there := h1; omega)
        · exact Or.inl (by
            have h1' : nex.th.there = o := h1
            omega)
      th_blk := P.th_blk
      ent := fun x hx => by
        obtain ⟨h1, h2⟩ := P.ent x hx
        refine ⟨Or.inl ?_, h2⟩
        rcases h1 with h1 | ⟨e, he, _⟩
        · have h1' : s1.g.bo ≤ x.o := h1
          omega
        · exact (noE he).elim
      th_soft := P.th_soft
      regs := fun x hx => by
        obtain ⟨h1, h2⟩ := P.regs x hx
        refine ⟨Or.inl ?_, h2⟩
        rcases h1 with h1 | h1
        · exact h1
        · have := mem_regs_thisS h1
          omega
      nodup := P.nodup
      ncond := P.ncond
      cond := fun k e hk => by
        rcases P.cond k e hk with h1 | ⟨h1, h2⟩
        · rcases KF.cond k e h1 with h3 | ⟨h3, h4⟩
          · exact Or.inl h3
          · have h3' : M < k := h3
            exact Or.inr ⟨by omega, Or.inr h4⟩
        · refine Or.inr ⟨h1, ?_⟩
          rcases h2 with h2 | ⟨x, hx, _⟩
          · exact Or.inl h2
          · exact (noE hx).elim
      tags := fun x hx => by
        have e1 : HoonMap.get s7.g.tags x = HoonMap.get s1.g.tags x := P.tags x (by show x < s1.g.bo; omega)
        rw [e1, KF.tags]
        rfl
      ent_tag := fun x hx t ht => by
        rcases P.ent_tag x hx t ht with h2 | ⟨y, hy, _⟩
        · exact Or.inl h2
        · exact (noE hy).elim
      blk := fun x hx hb => by
        obtain ⟨y, hy, _⟩ := P.blk x (by show x < s1.g.bo; omega) hb
        exact (noE hy).elim
      lax := P.lax
      norm := P.norm
      keys := P.keys
      lab_new := fun x hx sp hsp => by
        rcases P.lab_new x hx sp hsp with h1 | ⟨e, he, _⟩
        · exact Or.inl (by have h1' : s1.g.bo ≤ sp.o := h1; omega)
        · exact (noE he).elim }

/-! ## 3. A request whose registers are all new -/

set_option maxHeartbeats 800000 in
/-- **A request that writes only registers at or above `re-gen`, and can be honoured, does nothing that the run
sees** (`RunS_drop_fresh` of `RunZero.lean` for any need). -/
theorem RunS_drop_freshN {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (q : Req) (hqo : q.o = t) (L : List Req)
    (hq : ∀ m, ∃ m', fillReq m q = some m' ∧ Agree s.g.re m m')
    (hreg : ∀ e ∈ L ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    RunS w s (jmp0 t) (q :: L) = RunS w s (jmp0 t) L := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have hql : HoonMap.get s.sofp q.o = none := by rw [hqo]; exact hok.not_label (by rw [hbt]; rfl)
  refine RunS_prepX (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun x => ?_) t
    ⟨bt, hbt, hpt⟩ hso w L (q :: L) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O (A 0) he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk) ?_ J hJ
    · intro a a' hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a') =
          e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1, List.cons_append, pend_cons_none hql]
      exact TakenR.refl _ _ _ _
    · intro a ts hts
      refine takenAt_regs (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) (fun ts' hts' t' ht' r' hr' => ?_) hts
      obtain ⟨q', hq', hn⟩ := pend_regs hts' t' ht'
      rw [hn] at hr'
      exact hreg q' (mem_labs hq') r' hr'
  · intro x hxt hx st tr a a' hA _
    refine entryRel_nil w.O (A 0) st tr _ a' _ ?_
    rw [List.cons_append, List.filter_cons_of_neg (by simpa [hqo] using fun h => hxt h.symm)]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O (A 0) w.st w.trace _ w.store _ ?_
    obtain ⟨m', hm, hA⟩ := hq w.store
    rw [List.cons_append, List.filter_cons_of_pos (by simp [hqo]), fills_cons, hm]
    exact FRel.fills _ hA

/-- **The request of a need whose registers are all new, in the middle of the riders of a goal**: the run toward
the goal's need does not see it. -/
theorem KS_drop_new {s : GenSf TM} (hok : StOK s) {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th)
    (w : World σ) (v : Noun) (f : Form) (ned : Need) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s (laz :: rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hnew : ∀ r ∈ flattenNeed ned, s.g.re ≤ r) (hfx : fits ned x = true) :
    RunS w s th (riders th.there ((laz, v, f) :: (ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs)) =
      KS w s (CGoalL.next laz th) v f rs := by
  have hta : th = jmp0 th.there := by
    cases th with
    | mk ta tt =>
      have : ta = [] := hG.th_args
      subst this; rfl
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have n1 : HoonMap.get s.sofp th.there = none := hok.not_label (by rw [hbt]; rfl)
  have eL : riders th.there ((laz, v, f) :: (ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs) =
      about v th.there laz f ++ ([(⟨th.there, ⟨ned, HoonSet.empty⟩, x, fP⟩ : Req)] ++ riders th.there rs) := by
    rw [riders_cons, riders_cons]; rfl
  have hlab : labs s [(⟨th.there, ⟨ned, HoonSet.empty⟩, x, fP⟩ : Req)] = [] :=
    labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact n1)
  have hap : Apart (about v th.there laz f) [(⟨th.there, ⟨ned, HoonSet.empty⟩, x, fP⟩ : Req)] := by
    intro q hq e he r hr hr'
    rw [List.mem_singleton.1 he] at hr'
    have h1 : r < s.g.re := by
      rw [about_eq] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hG.regs r (mem_lazyRegs.2 (Or.inl hr))
      · exact hG.regs r (entries_regs hq r hr)
    have := hnew r hr'
    omega
  show _ = RunS w s th (about v th.there laz f ++ riders th.there rs)
  rw [eL, RunS_reqEq w th (ReqEq.swap3 (riders th.there rs) hap)
    (by rw [labs_append, labs_append, labs_append, labs_append, hlab, List.nil_append, List.nil_append]), hta]
  refine RunS_drop_freshN hok th.there ⟨bt, hbt, hpt⟩ hG.th_soft w _ rfl _ (fun m => ?_) (fun e he y hy => ?_)
  · rw [fillReq_nolook]
    cases hf : fillNeed fP ned x m with
    | none =>
      have := fillNeed_isSome fP ned x m
      rw [hf, hfx] at this; cases this
    | some m' => exact ⟨m', rfl, fillNeed_above fP ned x m m' hf hnew⟩
  · rcases List.mem_append.1 he with h1 | h1
    · have h1' : e ∈ about v th.there laz f ++ riders th.there rs := h1
      rcases List.mem_append.1 h1' with h2 | h2
      · rw [about_eq] at h2
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact hG.regs y (mem_lazyRegs.2 (Or.inl hy))
        · exact hG.regs y (entries_regs h2 y hy)
      · simp only [riders, List.mem_flatMap] at h2
        obtain ⟨rd, hrd, hx'⟩ := h2
        rw [about_eq] at hx'
        have hNr := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact hNr y (mem_lazyRegs.2 (Or.inl hy))
        · exact hNr y (entries_regs hx' y hy)
    · exact ((hW.frames e h1).2 y hy).1

/-! ## 4. The oracle's answer up to the content of mean frames -/

/-- An answer that is the same as `(r, st)`: the oracle leaves the state, and its tone is `r` up to the content
of mean frames. -/
theorem sameAnswer_some {a : Option (Tone × σ)} {r : Tone} {st : σ} (h : sameAnswer a (some (r, st))) :
    ∃ ton, a = some (ton, st) ∧ RunSpec.blur (some ton) = RunSpec.blur (some r) := by
  obtain ⟨h1, h2⟩ := h
  cases a with
  | none => cases h2
  | some p =>
    obtain ⟨ton, st'⟩ := p
    have h2' : some st' = some st := h2
    cases h2'
    exact ⟨ton, rfl, h1⟩

/-- Two tones equal up to the content of mean frames are both products of the same noun, both the same block,
or both crashes. -/
theorem blur_cases {a b : Tone} (h : RunSpec.blur (some a) = RunSpec.blur (some b)) :
    (∃ v, a = Tone.zero v ∧ b = Tone.zero v) ∨ (∃ v, a = Tone.one v ∧ b = Tone.one v) ∨
      ∃ t t', a = Tone.two t ∧ b = Tone.two t' := by
  cases a <;> cases b <;> simp [RunSpec.blur] at h
  · exact Or.inl ⟨_, rfl, by rw [h]⟩
  · exact Or.inr (Or.inl ⟨_, rfl, by rw [h]⟩)
  · exact Or.inr (Or.inr ⟨_, _, rfl, rfl⟩)

end Formalization.SkaModel.RunSpec
