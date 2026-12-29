import proofs.Sound.Run.Domain
import proofs.Sound.Run.RunCall
import proofs.Sound.Run.RunVwComb
import proofs.Sound.Run.RunFrontVSite
import proofs.Sound.Run.RunCallVw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The direct call that is not soft, toward a goal with a need (`mono` `|`)

The calls: (ALLOC), (CALL).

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
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. A state with `re-gen` set to another value -/

/-- The state with `re-gen` set to `N`. -/
def rew (s : GenSf TM) (N : Nat) : GenSf TM := ⟨{ s.g with re := N }, s.soft, s.sofp⟩

/-- The run does not read `re-gen`. -/
theorem RunS_rew (w : World σ) (s : GenSf TM) (N : Nat) (j : Jmp) (L : List Req) :
    RunS (gul := gul) w (rew s N) j L = RunS (gul := gul) w s j L := rfl

/-- **`+simple-next` toward a goal without a need keeps a register that occurs nowhere**: its one block names the one
new register. -/
theorem simple_flat_unused {goal : CGoalL LS} (hflat : Flat goal) {sa sx : GenSf TM} {nz : NextL LS}
    (hok : StOK sa) (hG : GoalOK sa goal) (h : liftS (simpleNextL goal) sa = some (nz, sx)) {x : Nat}
    (hx : x < sa.g.re) (hu : Unused sa x) : Unused sx x := by
  have hu' : unproxy sa.g.cond sa.g.re = sa.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  cases goal with
  | next laz th => cases hflat
  | done =>
    obtain ⟨rfl, _⟩ := simple_done hok h
    exact hu.emitOf (s := reS sa) rfl (fun _ => rfl) rfl _ (fun y hy => by
      simp [Opt.finRegs] at hy
      rw [hy, hu']; omega)
  | pick z o =>
    obtain ⟨rfl, _⟩ := simple_pick hok z o h
    obtain ⟨hza, hoa, _⟩ := hG
    exact hu.emitOf (s := reS sa) rfl (fun _ => rfl) rfl _ (fun y hy => by
      simp [Opt.finRegs, Opt.jmpRegs, hza, hoa] at hy
      rw [hy, hu']; omega)

/-- A well-formed state with `re-gen` higher is well formed. -/
theorem StOK_rew {s : GenSf TM} (h : StOK s) {M : Nat} (hM : s.g.re ≤ M) : StOK (rew s M) :=
  StOK_grow h h.nodrop (Nat.le_refl _) hM rfl rfl rfl id (fun _ h => h) (fun _ _ hb => Or.inl hb) h.tagl
    (fun o b hb ho => by have := (h.lab o b hb).1; omega) (fun _ _ h => h)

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
  shape := fun h => X.shape (h.same rfl)
  celKeep := fun o ho h => X.celKeep o ho (h.same rfl)
  parKeep := fun o ho h => X.parKeep o ho (h.same rfl)
  bo_le := X.bo_le
  re_le := Nat.le_trans hN X.re_le
  frame := X.frame
  soft_old := X.soft_old
  sofp_old := X.sofp_old
  cond_old := fun k hk => X.cond_old k (Nat.lt_of_lt_of_le hk hN)
  cond := fun k e h => (X.cond k e h).imp id (fun ⟨h1, h2⟩ => ⟨Nat.le_trans hN h1, h2⟩)
  tags := X.tags
  owns := ⟨fun o ho h => X.owns.1 o ho h, X.owns.2.1, fun h => X.owns.2.2.1 h,
    fun al h hB => X.owns.2.2.2 al h hB⟩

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
from `sa` toward the goal's need.  (`kerf_thenS` of `RunSixSoft.lean` is this at `M = sa.g.re`.)  `hV` is
the view of the case from that set-back state: `P.vw` is vacuous there, since `GoalN` of
the set-back state asks `r` below its `re-gen`. -/
theorem kerf_then_rew {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s7 : GenSf TM} {M o r : Nat}
    {nex : NextL LS} (hM : sa.g.re ≤ M) (KF : KerfPostS (gul := gul) (rew sa M) s1 laz th o r)
    (P : PostN (rew s1 sa.g.re) s7 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) region nex)
    (hV : Total.VwTodo → Total.VwN (rew s1 sa.g.re) s7 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) nex) :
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
      shape := fun hS => P.shape ((KF.shape (hS.same rfl)).same rfl)
      celKeep := fun o ho h => P.celKeep o (by show o < s1.g.bo; omega) ((KF.celKeep o ho (h.same rfl)).same rfl)
      parKeep := fun o ho h => P.parKeep o (by show o < s1.g.bo; omega) ((KF.parKeep o ho (h.same rfl)).same rfl)
      entReg := EntReg.ofSureG laz P.entReg (by show sa.g.bo ≤ s1.g.bo; omega) (Nat.le_refl _)
      celG := P.celG
      defs := fun x hx hn hd => P.defs x hx (fun h => by have := mem_regs_thisS h; omega)
        (NoDef.same (s := s1) (s' := rew s1 sa.g.re)
          (KF.defs x (Nat.lt_of_lt_of_le hx hM) hn (NoDef.same (s := sa) (s' := rew sa M) hd rfl rfl rfl))
          rfl rfl rfl)
      once := P.once
      names := fun x ep hx hn hep he hq =>
        P.names x ep hx (fun h => by have := mem_regs_thisS h; omega) (by show ep < s1.g.bo; omega)
          (fun ⟨q, hq', _⟩ => noE hq')
          (Quiet.reSet.1 (KF.names x ep (Nat.lt_of_lt_of_le hx hM) hn hep he (Quiet.reSet.1 hq)))
      fam := fun hG => by
        obtain ⟨g1, f1⟩ := KF.fam (FamG.reSet.1 hG)
        obtain ⟨g7, f7⟩ := P.fam (FamG.reSet.1 g1)
        exact ⟨g7, FamFr.trans (FamFr.reR (f1.ofReL hM)) f7 (Nat.le_refl _)⟩
      bo_le := by omega
      re_le := hre7
      frame := fun x hx _ hne _ => by
        have e1 : HoonMap.get (unpM s7.g) x = HoonMap.get (unpM s1.g) x :=
          P.frame x (by show x < s1.g.bo; omega) (fun h => absurd h (by show x ≠ o; omega))
            (fun y hy => (noE hy).elim) (fun ⟨y, hy, _⟩ => noE hy)
        rw [e1]
        exact KF.frame x hx hne
      th_lax := fun h _ => absurd h (by
        rcases P.th_new with h1 | h1
        · have h1' : s1.g.bo ≤ nex.th.there := h1
          omega
        · have h1' : nex.th.there = o := h1
          omega)
      jumps := (KF.jumps.base (sa := sa) (Nat.le_refl _) rfl rfl).trans
        (P.jumps.base (sa := s1) (Nat.le_refl _) rfl rfl) (by omega) (fun t ht h => by
          have h' : t = o := h
          omega)
      born := fun hs => P.bornAfter (KF.ok.lite.same rfl rfl rfl) (n := sa.g.bo) (by show sa.g.bo ≤ s1.g.bo; omega)
        ((BornP.keys (s := sa) hs KF.soft_keys o).tail (s' := rew s1 sa.g.re) rfl rfl)
      chain := fun hs =>
        (show ChainN sa.g.bo s1 from ChainN.ofKeys hs KF.soft_keys).seq (P.chain KF.ok.softTop)
          ((P.edges (KF.ok.elt.same rfl rfl rfl)).base (sa := s1) rfl rfl) KF.ok P.ok
          (by show sa.g.bo ≤ s1.g.bo; omega) (P.softFr KF.ok.softLt) (fun t ht _ _ => by
            have e : t = o := ht
            subst e
            exact KF.own_o.lp)
      edges := fun hok =>
        (KF.edges.base (sa := sa) rfl rfl).seq ((P.edges (KF.ok.elt.same rfl rfl rfl)).base (sa := s1) rfl rfl)
          (by show sa.g.bo ≤ s1.g.bo; omega) (Or.inl (by show sa.g.bo ≤ o; omega))
          (fun h => KF.nojmp ((NoJmp.of_elt hok h).same (s' := rew sa M) rfl rfl))
      own := OwnP.trans (show Owns sa (rew s1 sa.g.re) from KF.ownA.owns) P.own (by show sa.g.bo ≤ s1.g.bo; omega)
        (fun h1 h2 => by
          have h2x : nex.th.there < s1.g.bo := h2
          have e : nex.th.there = o := P.th_new.resolve_left (fun h3 => by
            have h3x : s1.g.bo ≤ nex.th.there := h3
            omega)
          rw [e]; exact KF.own_o)
      th_nojmp := fun h => P.th_nojmp (NoJmp.same (s := s1) (s' := rew s1 sa.g.re) (by
        rcases P.th_new with h' | h'
        · exact NoJmp.of_ge KF.ok (show s1.g.bo ≤ nex.th.there from h')
        · have e : nex.th.there = o := h'
          rw [e] at h ⊢
          exact KF.nojmp (NoJmp.same (s := sa) (s' := rew sa M) h rfl rfl)) rfl rfl)
      soft_keys := fun x hx h => P.soft_keys x (by show x < s1.g.bo; omega) (KF.soft_keys x h)
      soft_old := fun x hx hno => by
        have e1 : HoonMap.get s7.soft x = HoonMap.get s1.soft x :=
          P.soft_old x (by show x < s1.g.bo; omega) (fun y hy => (noE hy).elim)
        rw [e1]
        exact KF.soft_old x hno
      req_old := ReqOld.trans (sa := sa) (sm := s1) (R2 := []) (KF.req_old.base (sa := sa) (Nat.le_refl _) hM rfl)
        (ReqOld.of_eq (fun x hx => P.soft_old x hx (fun y hy => (noE hy).elim)))
        (by show sa.g.bo ≤ s1.g.bo; omega) (by show sa.g.re ≤ s1.g.re; omega) (fun r hr => Or.inr hr)
        (fun r hr => by cases hr)
      sofp_old := fun l hl hno => by
        have e1 : HoonMap.get s7.sofp l = HoonMap.get s1.sofp l :=
          P.sofp_old l (by show l < s1.g.bo; omega) (fun y hy => (noE hy).elim)
        rw [e1, KF.sofp l,
          ite_eq_right (fun hmem => by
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
      vw := fun _ hT hok hG =>
        kerf_then_vw (gul := gul) (sa := sa) (s := rew sa M) (s1' := rew s1 sa.g.re) KF (StOK_rew hok hM)
          (⟨hG.th_args, hG.th_blk, hG.th_soft, hG.ent, fun r hr => Nat.lt_of_lt_of_le (hG.regs r hr) hM,
            hG.nodup, hG.ncond, fun x hx => NoDef.same (s := sa) (s' := RunSpec.rew sa M) (hG.once x hx) rfl rfl rfl,
            ⟨fun h => hG.own.th h, fun q hq => hG.own.ent q hq⟩, hG.cel.same rfl⟩ : GoalN (rew sa M) laz th)
          (hV hT) rfl rfl rfl rfl rfl hM rfl rfl rfl rfl (by show sa.g.bo ≤ s1.g.bo; omega) (Nat.le_refl _)
      front := fun x b hx hb _ => by
        obtain ⟨K, hK⟩ := KF.keep x b hb
        exact front_trans hK (P.front x _ (by show x < s1.g.bo; omega) hK (fun y hy => (noE hy).elim))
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
      normB := P.normB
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
    RunS (gul := gul) w s (jmp0 t) (q :: L) = RunS (gul := gul) w s (jmp0 t) L := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have hql : HoonMap.get s.sofp q.o = none := by rw [hqo]; exact hok.not_label (by rw [hbt]; rfl)
  refine RunS_prepX (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun x => ?_) t
    ⟨bt, hbt, hpt⟩ hso w L (q :: L) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O gul he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk) (fun _ _ _ _ _ _ => trivial) J hJ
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
  · intro x hxt hx st tr a a' hA _
    refine entryRel_nil w.O gul st tr _ a' _ ?_
    rw [List.cons_append, List.filter_cons_of_neg (by simpa [hqo] using fun h => hxt h.symm)]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O gul w.st w.trace _ w.store _ ?_
    obtain ⟨m', hm, hA⟩ := hq w.store
    rw [List.cons_append, List.filter_cons_of_pos (by simp [hqo]), fills_cons, hm]
    exact FRel.fills _ hA

/-- **The request of a need whose registers are all new, in the middle of the riders of a goal**: the run toward
the goal's need does not see it. -/
theorem KS_drop_new {s : GenSf TM} (hok : StOK s) {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th)
    (w : World σ) (v : Noun) (f : Form) (ned : Need) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s (laz :: rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hnew : ∀ r ∈ flattenNeed ned, s.g.re ≤ r) (hfx : fits ned x = true) :
    RunS (gul := gul) w s th (riders th.there ((laz, v, f) :: (ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs)) =
      KS (gul := gul) w s (CGoalL.next laz th) v f rs := by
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
  show _ = RunS (gul := gul) w s th (about v th.there laz f ++ riders th.there rs)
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

/-- `+hinted` of a direct call is false only when the callee is pure in `code.long-ska`. -/
theorem hinted_direct_cod (cod : Bell → Option Bool) (p q : Nomm) (b : Bell) (k : Option Noun)
    (h : hinted cod (Nomm.n2 p q (some (b, k, ka))) = some false) : cod b = some true := by
  simp only [hinted] at h
  cases hb : cod b with
  | none => rw [hb] at h; simp [orB] at h
  | some bb =>
    cases bb with
    | true => rfl
    | false => rw [hb] at h; simp [orB] at h

/-- Requests one of which can never be honoured are not honoured. -/
theorem fills_none_of_mem : ∀ (L : List Req) (m : Regs) (q : Req), q ∈ L → (∀ m', fillReq m' q = none) →
    fills m L = none
  | [], _, _, h, _ => by cases h
  | a :: L, m, q, h, hq => by
    rw [fills_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hq]; rfl
    · cases hf : fillReq m a with
      | none => rfl
      | some m' => exact fills_none_of_mem L m' q h hq

/-- **A rider whose noun lacks a part of its sure need, at the target of a goal**: what the goal does with a
product is a crash with the trace of the entry. -/
theorem KS_rider_crash {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) (w : World σ) (v : Noun)
    (f : Form) (rs : List Rider) (h : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    KS (gul := gul) w s (CGoalL.next laz th) v f rs = some (Tone.two w.trace) := by
  obtain ⟨r, hr, hno⟩ := h
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hso := hG.th_soft
  have hta := hG.th_args
  cases th with
  | mk ta tt =>
    have hta' : ta = [] := hta
    subst hta'
    show RunS (gul := gul) w s ⟨[], tt⟩ (about v tt laz f ++ riders tt rs) = _
    refine RunS_entry_crash w tt bt _ hbt hpt hso
      (fills_none_of_mem _ _ ⟨tt, r.1.sure, r.2.1, r.2.2⟩ (List.mem_filter.2 ⟨List.mem_append_left _
        (List.mem_append_right _ ?_), by simp⟩) (fun m' => ?_))
    · simp only [riders, List.mem_flatMap]
      exact ⟨r, hr, by rw [about_eq]; exact List.mem_cons_self⟩
    · cases hf : fillReq m' ⟨tt, r.1.sure, r.2.1, r.2.2⟩ with
      | none => rfl
      | some m1 =>
        have hr' : hasParts r.1.sure r.2.1 = true := by
          unfold hasParts
          rw [fillReq_isSome HoonMap.empty m' 0 tt _ _ whole r.2.2, hf]
          rfl
        rw [hr'] at hno; cases hno

/-- A noun that has the parts of a need can be requested with it. -/
theorem hasParts_fits (ned : Need) (v : Noun) (h : fits ned v = true) :
    hasParts (⟨ned, HoonSet.empty⟩ : Sure LS) v = true := by
  unfold hasParts
  rw [fillReq_nolook, fillNeed_isSome]
  exact h

/-- **What the proof of a direct call that is not soft takes of the need of the call and of the version of the
callee that the op calls.**  `md` false: the op is on the registers of the need `bNed` of the call, which is the
callee's need (`%cal`, `%caf`, `%cam`).  `md` true: the op hands the subject whole to the subject version of
the callee, and `bNed` is `this` (`%csm` of a memo key that is a cell, Hoon lines 4088 to 4090).  The fields:
the need holds no `%lax`; `sof` of the case `%2` is false of it, which is `+cell-sound` of the sock `ka` of the
call's info, or `+need-soft` false with neither part hinted; (SURE) of the callee when a noun can lack a part of the need; and
the oracle answers the op as the code table does on a subject that fits the bell and has the parts. -/
structure CallNeedOKA {Dom : Type} (project : Dom → Noun) (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (b : Bell)
    (ka : Sock) (p q : Nomm) (md : Bool) (bNed : NeedOrd) : Prop where
  nolax : ordNoLax bNed = true
  sof : (∀ x m t v, nommF libT gul code m t (project x) p = some (.zero v) →
    FitsStrict ka v → hasPartsOrd bNed v = true) ∨ (needSoft bNed (env.sure b) b.less = some false ∧
    hinted env.cod p = some false ∧ hinted env.cod q = some false)
  sure : needSoft bNed (env.sure b) b.less = some false → (∃ x, hasPartsOrd bNed x = false) →
    ∀ {σ : Type} (O : Oracle σ) (n k : Nat), OracleAtA O ans gul code env n k →
    ∀ m nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → hasPartsOrd bNed x = false →
      ∀ t r, ans.ask m t x b = some r → r = Tone.two t
  oracle : ∀ {σ : Type} (O : Oracle σ) (n : Nat), OracleAtA O ans gul code env (n + 1) 0 → ∀ st nb x vals t r, code b = some nb →
    SkaModel.Fits b.less x → split bNed x = some vals → ans.ask n t x b = some r → traceG t →
    sameAnswer (O.call st b md vals t gul) (some (r, st))

/-- The call on the registers of the callee's need, when `sof` is false. -/
theorem CallNeedOKA.ofNeed {Dom : Type} {project : Dom → Noun} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hen : EnvOK (gul := gul) env snd code) {b : Bell} {p q : Nomm} {bNed : NeedOrd}
    (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false) :
    CallNeedOKA project ans gul env code b ka p q false bNed where
  nolax := hen.nolax b bNed hbn
  sof := (hen.sof ka p q b bNed hsof).imp_left fun h _ _ _ v _ => cellSound_parts bNed ka v h
  sure := fun hns _ _ O n k hO m nb hnb x hx hp t r hr =>
    hO.sure m b bNed hbn hns (hen.sure b bNed hbn hns) nb hnb x hx hp t r hr
  oracle := fun O n hO st nb x vals t r hnb hfit hv hr =>
    hO.args st b nb x vals t r n (Nat.lt_succ_self n) hnb hfit (by rw [hbn]; exact hv) hr

/-- The call of the subject version on the subject whole, when `sof` is false: (ORACLE-S). -/
theorem CallNeedOKA.whole {Dom : Type} {project : Dom → Noun} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hen : EnvOK (gul := gul) env snd code) {b : Bell} {p q : Nomm}
    (hsof : env.sof ka p q b NeedOrd.this = false) :
    CallNeedOKA project ans gul env code b ka p q true NeedOrd.this where
  nolax := rfl
  sof := .inl fun _ _ _ v _ _ => by cases v <;> rfl
  sure := fun _ ⟨x, hx⟩ => by cases x <;> cases hx
  oracle := fun O n hO st nb x vals t r hnb hfit hv hr => by
    have e : vals = [x] := by cases hv; rfl
    rw [e]
    exact hO.subj st b nb x t r n (by omega) hnb hfit hr

/-! ## 5. The direct call that is not soft, from the block of the call on -/

/-- **What stands between `+need-ord-alloc-regs` and the block of the call** (`+simple-next` and `+kerf`), as
the block of the call sees it.  `sa` is the state before the registers of the need of the call, which are below
`M`; `s1` is the state in which the block is emitted, `out` the block that it jumps to, `pro` the register of
the product. -/
structure CallMid (sa : GenSf TM) (M : Nat) (s1 : GenSf TM) (out pro : Nat) : Prop where
  ok : StOK s1
  bo : sa.g.bo ≤ s1.g.bo
  blk : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []
  pro_ge : M ≤ pro
  pro_lt : pro < s1.g.re
  ncond : HoonMap.get s1.g.cond pro = none
  cond_old : ∀ k, k < M → HoonMap.get s1.g.cond k = HoonMap.get sa.g.cond k
  /-- the block that the block of the call jumps to is no block of a bond ((DOM), for `SoftDom` of the state
  after) -/
  nsoft : HoonMap.get s1.soft out = none
  /-- (ONCE): nothing writes a register made between `sa` and `M` -/
  nodef : ∀ r, sa.g.re ≤ r → r < M → NoDef s1 r
  /-- (RAW-ONCE): nothing writes the register of the product before the block of the call -/
  pro_nodef : NoDef s1 pro
  /-- (CEL-G): the block that the block of the call jumps to is guarded -/
  cel_o : CelLab s1 out

/-- The registers of a call op: its destination and its arguments. -/
theorem callOp_regs' {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    Opt.aliasDst pl = some d ∧ ∀ x ∈ Opt.poleRegs pl, x = d ∨ x ∈ v := by
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
      exact ⟨rfl, fun x hx => by simp [Opt.poleRegs] at hx; rcases hx with h | h <;> simp [h]⟩
  | true =>
    obtain ⟨s, rfl, rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩⟩ := hpl <;>
      exact ⟨rfl, fun x hx => by simp [Opt.poleRegs] at hx; rcases hx with h | h <;> simp [h]⟩

/-- The registers of the block of a call, as the open code reads it when the registers of the op are no
proxies. -/
theorem callBlk_bregs {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md)
    (u : Nat → Nat) (hd : u d = d) (hv : ∀ x ∈ v, u x = x) (out : Nat) :
    ∀ x ∈ bregs (renBlob u ⟨[], [pl], Termin.hop (jmp0 out)⟩), x = d ∨ x ∈ v := by
  intro x hx
  have hx' : x ∈ (renBlob u ⟨[], [pl], Termin.hop (jmp0 out)⟩).body.flatMap Opt.poleRegs ++
      Opt.finRegs (renBlob u ⟨[], [pl], Termin.hop (jmp0 out)⟩).fin := hx
  simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs, jmp0, poleRegs_renPole] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  rcases (callOp_regs' hpl).2 y hy with h | h
  · rw [h, hd]; exact Or.inl rfl
  · rw [hv y h]; exact Or.inr h

/-- `+kerf` after the registers of the need of the call. -/
theorem CallMid.of_kerf {sa s1 : GenSf TM} {M out pro : Nat} {laz : Lazy LS} {th : Jmp}
    (KF : KerfPostS (gul := gul) (rew sa M) s1 laz th out pro) (hok : StOK (rew sa M)) (hoka : StOK sa)
    (hlz : ∀ x ∈ lazyRegs laz, x < sa.g.re) : CallMid sa M s1 out pro where
  nodef := fun r h1 h2 => KF.defs r h2 (fun hl => by have := hlz r hl; omega)
    (NoDef.same (s := sa) (s' := rew sa M) (NoDef.of_ge hoka h1) rfl rfl rfl)
  pro_nodef := KF.nodef
  ok := KF.ok
  bo := by have h : s1.g.bo = sa.g.bo + 1 := KF.bo; omega
  blk := KF.blk
  pro_ge := by have h : pro = M := KF.r_eq; omega
  pro_lt := by have h : pro = M := KF.r_eq; have h2 : M < s1.g.re := KF.re_lt; omega
  ncond := KF.ncond
  cond_old := KF.cond_old
  cel_o := KF.cel_o
  nsoft := by rw [KF.o_eq]; exact KF.soft_keys _ (hok.soft_none (Nat.le_refl _))

set_option maxHeartbeats 3200000 in
/-- **The direct call that is not soft, `mono` `|`** (Hoon lines 4081 to 4193 at `sof` false and no memo key),
from the block of the call on: the block of the call op in the state `s1`, then the ending shared by the paths
of a direct call.  `sa` is the state before `+need-ord-alloc-regs`.  The frame facts are from `s1` with `re-gen`
set back to that of `sa`.  (RUN) is in this form, for a world and riders old for `sa`: the run of the code is,
when the call returns `v`, what the code from `out` does with `v` in `pro` (`Kont v`, a premise: `e1` when every
request can be honoured, `e2` when a rider lacks a part), and the outcome of the nomm otherwise.

From the laws of `p` and `q`, `CodeOK`, and the promises of the analysis that builds `env` (`EnvOK`): `sof`
false means that the product of the subject part has the parts of the callee's need, or that the
callee crashes when a part is missing and the call may crash where it stands ((SURE), with `+hinted` false of
both parts); and a rider that lacks a part of its need rides on a call that is not hinted only, whose callee
returns ((PURE)).  The first alternative is `+cell-sound` of the sock `ka` of the call's info and the callee's
need: every product of the subject part fits `ka` in the strict reading (`Fits.directStrict`, from the
annotation), and such a noun has the parts of the need (`cellSound_parts`). -/
theorem call_mid {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : NextOn project ans gul (Ents E) pre rp env code p) (hq : NextOn project ans gul (Ents E) pre rq env code q)
    (region : List Nat) {sa s1 s4 s5 s6 sb : GenSf TM} {M : Nat} (hok : StOK sa)
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOKA project ans gul env code b ka p q md bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) {out pro : Nat} (MID : CallMid sa M s1 out pro)
    (hun : ∀ r ∈ flattenNeed subNed, Unused s1 r) (hp1 : pre s1)
    (pl : Pole) (hpl : CallOp pl b (flattenNeed subNed) pro md)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 s1.g.bo⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) region)
        (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region nex ∧
      (Total.VwTodo → Total.VwN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) nex) ∧
      Ents E sb nex.laz ∧
      ∀ {σ : Type} (w : World σ) (argD : Dom), let subj := project argD; ∀ (rs : List Rider) (fuel : Nat) (f : Form)
        (Kont : Noun → Option Tone),
        WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs →
        OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code (Nomm.n2 p q (some (b, key, ka))) subj →
        (∀ r ∈ rs, ridesOn env.cod (Nomm.n2 p q (some (b, key, ka))) r.1 r.2.1 = true) →
        (nommA libT gul ans fuel w.trace subj (Nomm.n2 p q (some (b, key, ka)))).isSome = true →
        (∀ v vp fP, fits subNed vp = true → (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
          RunSpec.blur (RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
            (ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs))) = RunSpec.blur (Kont v)) →
        ((∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) → ∀ v, Kont v = some (Tone.two w.trace)) →
        RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
            | some (Tone.zero v) => Kont v
            | x => x) := by
  have hbo1 : sa.g.bo ≤ s1.g.bo := MID.bo
  have hprM : M ≤ pro := MID.pro_ge
  have hre1 : pro < s1.g.re := MID.pro_lt
  have hok1 : StOK s1 := MID.ok
  have hpc : HoonMap.get s1.g.cond pro = none := MID.ncond
  obtain ⟨bo', hbo', hpo'⟩ := MID.blk
  have hout : out < s1.g.bo := unpM_lt hok1 (by rw [hbo']; rfl)
  have hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none := fun r hr' => by
    rw [MID.cond_old r (hreg r hr').2]
    exact cond_none_of_ge hok (hreg r hr').1
  have hnl : ordNoLax (needToOrd subNed) = true := by rw [hord]; exact hcn.nolax
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 = emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩ := ⟨_, rfl⟩
  have X0 : CallExt s1 s3 region := by
    rw [hs3]
    exact call_ext hok1 out pro hout hre1 pl b (flattenNeed subNed)
      (fun x hx => by have := (hreg x hx).2; omega) hpl region MID.nsoft (par_nil_of_unp MID.blk) hpc MID.cel_o
      (DefFresh.of_noDef fun r hr => by rw [List.mem_singleton.1 hr]; exact ⟨MID.pro_nodef, MID.ncond⟩)
  have X : CallExt (rew s1 sa.g.re) s3 region := X0.rew (by omega)
  have hso3 : s3.soft = s1.soft := by rw [hs3]; rfl
  have hco3 : s3.g.cond = s1.g.cond := by rw [hs3]; rfl
  have hblk := call_blk (s1 := s1) out pro b pl subNed hpl hpc hsc
  rw [← hs3] at h4 hblk
  have hp3 : pre s3 := hpre.same hso3 hp1
  have hlax : laxIn false subNed = true := by
    rw [laxIn_ord, hord]; exact laxInO_noLax bNed hcn.nolax
  obtain ⟨hpb, PP, gb, RUN⟩ := direct_tail (gul := gul) env code hpre hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X hp3 (thA := jmp0 s1.g.bo) rfl
    ⟨_, hblk, rfl⟩ (by rw [hso3]; exact hok1.soft_none (Nat.le_refl _))
    (by rw [hs3]; exact CelLab.emitS_new s1 hpl.opsCel)
    (surP := ⟨subNed, HoonSet.empty⟩)
    (fun r hr' => ⟨(hreg r hr').1, by have := (hreg r hr').2; have := X0.re_le; omega⟩) hnd
    (fun r hr' => by rw [hco3]; exact hsc r hr')
    (fun r hr' => by
      rw [hs3]
      exact (MID.nodef r (hreg r hr').1 (hreg r hr').2).emit _ (fun d hd => by
        rw [callOp_defs hpl _ d hd, unproxy_fix hpc]; have := (hreg r hr').2; omega))
    hnn hlax hnb h4 h5 h6 h7
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (fun _ _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3)
    (fun _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  have VT := direct_tail_vw (gul := gul) env code hpre hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X hp3 (thA := jmp0 s1.g.bo) rfl
    ⟨_, hblk, rfl⟩ (by rw [hso3]; exact hok1.soft_none (Nat.le_refl _))
    (by rw [hs3]; exact CelLab.emitS_new s1 hpl.opsCel)
    (surP := ⟨subNed, HoonSet.empty⟩)
    (fun r hr' => ⟨(hreg r hr').1, by have := (hreg r hr').2; have := X0.re_le; omega⟩) hnd
    (fun r hr' => by rw [hco3]; exact hsc r hr')
    (fun r hr' => by
      rw [hs3]
      exact (MID.nodef r (hreg r hr').1 (hreg r hr').2).emit _ (fun d hd => by
        rw [callOp_defs hpl _ d hd, unproxy_fix hpc]; have := (hreg r hr').2; omega))
    hnn hlax hnb h4 h5 h6 h7
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (fun _ _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3)
    (fun _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  -- the form of the block of the call (`VwG.emit`): it reads the registers of the need of the call, which are no
  -- proxies, defines `pro` and hops to `out`
  have hOp : Total.VwG (rew s1 sa.g.re) s3 [] out [pro] [] s1.g.bo (flattenNeed subNed) := by
    rw [hs3]
    exact Total.VwG.emit (s1 := rew s1 sa.g.re) (s0 := s1) (b := ⟨[], [pl], Termin.hop (jmp0 out)⟩) (E := [])
      (t := out) (gs := [pro]) (sr := flattenNeed subNed) rfl rfl rfl rfl rfl hok1 (by omega)
      (fun x hx => by simp [finTargets, jmp0] at hx; omega)
      (fun j hj => by simp [Opt.getJmps, jmp0] at hj; rw [hj])
      (fun i r hr _ _ => callBlk_hread hpl _ (unproxy_fix hpc) (fun x hx => unproxy_fix (hsc x hx)) out i r hr)
      (fun x hx => by simpa [finTargets, jmp0] using hx)
      (fun r hr hn => absurd (by
        rw [List.mem_singleton.1 hr]
        exact callBlk_hdef hpl _ (unproxy_fix hpc) (fun x hx => unproxy_fix (hsc x hx)) _) hn)
  refine ⟨hpb, PP ⟨Need.this pro, HoonSet.empty⟩ (jmp0 out) (by
    rw [hs3]
    exact Jmps.emitOf (sa := rew s1 sa.g.re) (s := s1) rfl rfl (Nat.le_refl _) _ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht))
    (by
      rw [hs3]
      exact fun x hx hn hd => (NoDef.same (s := rew s1 sa.g.re) (s' := s1) hd rfl rfl rfl).emit _
        (fun d hd' => by
          rw [callOp_defs hpl _ d hd', unproxy_fix hpc]
          exact fun e => hn (by rw [lazyRegs_ofSure]; simp [flattenNeed, e])))
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (by
      rw [hs3]
      exact EJ.emitOf (sa := rew s1 sa.g.re) (s := s1) hok1 rfl rfl _ (fun t ht => by
        simp [finTargets] at ht; exact Or.inr ht))
    (fun _ => by
      rw [hs3]
      exact (NoJmp.of_ge hok1 (Nat.le_refl _)).emit _ (fun hm => by
        have e : s1.g.bo = out := List.mem_singleton.1 hm
        omega))
    (fun hs => BornP.same (s := rew s1 sa.g.re) hs hso3 _)
    (fun hG => by
      -- the block of the call names the registers of the need of the call, which occur nowhere, and `pro`
      have hX : FamX s1 s3 (ofSure ⟨Need.this pro, HoonSet.empty⟩) (ofSure Sure.bunt) ⟨subNed, HoonSet.empty⟩ := by
        rw [hs3]
        exact FamX.ofEmit (sa := s1) (s := s1) hok1 hok1 rfl (fun _ => rfl) rfl (Nat.le_refl _) _
          (fun x hx => by
            simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
            rcases (callOp_regs' hpl).2 x hx with h | h
            · rw [h]; exact Or.inr ⟨hpc, Or.inl (by simp [ofSure, flattenNeed])⟩
            · exact Or.inr ⟨hsc x h, Or.inr (hun x h).noFam⟩)
          (fun x hx => by cases hx) (fun x hx => Or.inr (Or.inr (hun x hx).noFam))
      obtain ⟨⟨g3, f3⟩, hn⟩ := hX (FamG.reSet.2 hG)
      exact ⟨⟨g3, f3.reL (Nat.le_trans hM (Nat.le_trans hprM (Nat.le_of_lt hre1)))⟩, hn⟩)
    (by
      -- (NAMES): the block of the call names `pro` and the registers of the need of the call, which are new
      -- for the state with `re-gen` set back
      rw [hs3]
      exact Names.ofEmitNC (sa := rew s1 sa.g.re) (s := s1) hok1 rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => by
          simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases (callOp_regs' hpl).2 x hx with h | h
          · rw [h]; exact ⟨hpc, Or.inr (by simp [flattenNeed])⟩
          · exact ⟨hsc x h, Or.inl (hreg x h).1⟩))
    (fun _ _ _ => hOp),
    (fun hT => Total.VwG.toN (laz := ofSure ⟨Need.this pro, HoonSet.empty⟩) (th := jmp0 out)
      (hOp.then (VT hT) (by rw [hs3]; exact Nat.le_succ _) (by rw [hs3]; show sa.g.re ≤ s1.g.re; omega)
        (fun q hq => by cases hq) (fun l _ h => by rw [hs3] at h; exact h)
        (fun r hr => Or.inl (hreg r (Total.mem_sideRegs_nil.1 hr)).1))), gb, ?_⟩
  -- (RUN)
  intro σ w argD subj rs fuel f Kont hW hN hRA' hO hF hR hS e1 e2
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  have hcape := hF.directStrict hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct (ka := ka) env.cod p q b key
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sa.g.re := fun l hl => (hN l hl).1
  have hsofc := hcn.sof
  -- the world and the riders, old for the state `s1` with `re-gen` set back
  have hWr : WOld w (rew s1 sa.g.re) (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨by have := (hW.frames e he).1; show e.o < s1.g.bo; omega, (hW.frames e he).2⟩, by wold_good⟩
  have hNr : NeedsOK (rew s1 sa.g.re) (rs.map (·.1)) := fun l hl =>
    ⟨(hN l hl).1, fun e he => by have := (hN l hl).2 e he; show e.o < s1.g.bo; omega⟩
  have hW1 : WOld w s1 (rs.map (·.1)) :=
    ⟨fun k x hk => by have := hW.store k x hk; omega, fun e he =>
      ⟨by have := (hW.frames e he).1; omega, fun r hr' =>
        ⟨by have := ((hW.frames e he).2 r hr').1; omega, ((hW.frames e he).2 r hr').2⟩⟩, by wold_good⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun e he => by have := (hN l hl).2 e he; omega⟩
  -- the need of the call may ride on the run of `q`
  have hrq : ∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (ofSure ⟨subNed, HoonSet.empty⟩) vp = true := fun vp hpv => by
    rcases hsofc with hsd | ⟨_, _, hhq⟩
    · have h1 := hsd argD _ _ vp (nommA_prod hO hpv).choose_spec (hcape _ _ vp (nommA_prod hO hpv).choose_spec)
      rw [← hord, ← fits_ord] at h1
      exact ridesOn_parts env.cod q _ vp (hasParts_fits subNed vp h1)
    · simp [ridesOn, hhq]
  obtain ⟨fP, hE1⟩ := RUN w argD rs n f hWr hNr hRA' hO.pred hFp hFq hfol
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr'))
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr'))
    hrq (tbind_isSome2 _ _ _ hS)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | two x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
          some (Tone.two x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace vp b).isSome = true := hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hS2; cases hS2
      | some tq =>
        rw [hqv] at hE1 hS2
        cases tq with
        | one x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | two x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | zero g =>
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) = some r := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w s3 (jmp0 s1.g.bo)
                  (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs))) := hE1
            rw [e2', hE1', hs3]
            have hbfit := hfit _ w.trace vp (nommA_prod hO hpv).choose_spec
            cases hfx : fits subNed vp with
            | false =>
              -- the product of the subject part lacks a part of the callee's need: the block crashes on
              -- entry, and so does the callee ((SURE))
              rw [call_block_crash hok1 out pro hpc b pl subNed hpl hsc w vp fP rs hW1 hN1 hRA' (Or.inl hfx)]
              rcases hsofc with hsd | ⟨hns, _, _⟩
              · have h1 := hsd argD _ _ vp (nommA_prod hO hpv).choose_spec (hcape _ _ vp (nommA_prod hO hpv).choose_spec)
                rw [← hord, ← fits_ord, hfx] at h1
                cases h1
              · have h1 : hasPartsOrd bNed vp = false := by rw [← hord, ← fits_ord]; exact hfx
                rw [hcn.sure hns ⟨vp, h1⟩ w.O _ _ hO n nb hnb vp hbfit h1 w.trace r hcv]
            | true =>
              by_cases hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true
              · -- every request at the block can be honoured: the oracle is asked
                obtain ⟨m1, hm1⟩ : ∃ m1, fillNeed whole subNed vp HoonMap.empty = some m1 := by
                  have := fillNeed_isSome whole subNed vp HoonMap.empty
                  rw [hfx] at this
                  cases hf : fillNeed whole subNed vp HoonMap.empty with
                  | none => rw [hf] at this; cases this
                  | some m1 => exact ⟨m1, rfl⟩
                obtain ⟨vals, hvals, _⟩ := fill_split whole subNed vp HoonMap.empty m1 hnl hnd hm1
                obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
                  (hcn.oracle w.O n hO w.st nb vp vals w.trace r hnb hbfit (by rw [← hord]; exact hvals) hcv (by wold_good))
                have hRAc : RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, A 0, whole) ::
                    (ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) := by
                  refine List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_,
                    List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_, hRA'⟩⟩
                  · have e1 := mem_regs_thisS hx
                    rcases List.mem_cons.1 hy with rfl | hy
                    · have hx' : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx'
                      rw [lazyRegs_ofSure] at hx'
                      have := (hreg x hx').2; omega
                    · have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega
                  · have hx : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx
                    rw [lazyRegs_ofSure] at hx
                    have := (hreg x hx).1
                    have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega
                rw [call_block hok1 out pro ⟨bo', hbo', hpo'⟩ hpc b pl subNed hpl hnl hnd hsc w vp fP whole rs hW1
                  hN1 hRAc hfx hH ton (fun vals' hv' => by rw [hvals] at hv'; cases hv'; exact hcall)]
                rcases blur_cases hbl with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
                · exact e1 v vp fP hfx hH
                · rfl
                · exact hbl
              · -- a rider lacks a part of its need: the block crashes on entry; the call is not hinted, so
                -- the callee returns ((PURE)), and the rider crashes where the goal takes the product
                have hex : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false := by
                  refine Classical.byContradiction fun hne => hH (fun y hy => ?_)
                  cases hy' : hasParts y.1.sure y.2.1 with
                  | true => rfl
                  | false => exact (hne ⟨y, hy, hy'⟩).elim
                rw [call_block_crash hok1 out pro hpc b pl subNed hpl hsc w vp fP rs hW1 hN1 hRA' (Or.inr hex)]
                obtain ⟨y, hy, hyf⟩ := hex
                have hnh : hinted env.cod (Nomm.n2 p q (some (b, key, ka))) = some false := by
                  have := hR y hy
                  simpa [ridesOn, hyf] using this
                obtain ⟨v, rfl⟩ := hO.pure hen.pure n b nb (Or.inr (hinted_direct_cod env.cod p q b key hnh)) hnb vp hbfit w.trace r hcv
                show _ = RunSpec.blur (Kont v)
                rw [e2 ⟨y, hy, hyf⟩ v]

/-! ## 6. Toward a goal with a need -/

set_option maxHeartbeats 1600000 in
/-- **The direct call that is not soft, toward a goal with a need, `mono` `|`**, from the state `sa` before
`+need-ord-alloc-regs`: the registers of the need of the call up to `M`, `+kerf` from there (`KF`), then
`call_mid`.  On a product, `+kerf` hands it to the goal's need, and the request of the need of the call is
dropped in the state `sa`, where its registers are new. -/
theorem call_core {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : NextOn project ans gul (Ents E) pre rp env code p) (hq : NextOn project ans gul (Ents E) pre rq env code q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {sa s1 s4 s5 s6 sb : GenSf TM} {M : Nat}
    (hok : StOK sa) (hps : pre sa) (hG : GoalN sa laz th)
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOKA project ans gul env code b ka p q md bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) {out pro : Nat} (KF : KerfPostS (gul := gul) (rew sa M) s1 laz th out pro)
    (hun : ∀ r ∈ flattenNeed subNed, Unused s1 r)
    (pl : Pole) (hpl : CallOp pl b (flattenNeed subNed) pro md)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 s1.g.bo⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) region)
        (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧
      NextEqOn project ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  have hp1 : pre s1 := hpre sa s1 (RecK.of_reqOld (sa := rew sa M) hok.softTop KF.soft_keys KF.req_old) hps
  obtain ⟨hpb, PP, VP, gb, RUN⟩ := call_mid (gul := gul) env snd code hc hen hpre hE rp rq p q b key hp hq region hok hcn
    hM hnd hreg hord hnn hnb (CallMid.of_kerf KF (StOK_rew hok hM) hok hG.regs) hun hp1 pl hpl h4 h5 h6 h7
  refine ⟨hpb, kerf_then_rew hM KF PP VP, ?_, gb⟩
  intro σ w argD subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hRAl : ∀ r ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs r.1 := (List.pairwise_cons.1 hRA).1
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sa.g.re := fun l hl => (hN l hl).1
  have hWs : WOld w sa (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  refine ⟨whole, ?_⟩
  refine RUN w argD rs fuel f (fun v => KS (gul := gul) w sa (CGoalL.next laz th) v whole rs) hWs hN hRA' hO hF hR hS
    (fun v vp fP hfx _ => ?_) (fun hex v => KS_rider_crash (gul := gul) hG w v whole rs hex)
  -- a product: `+kerf`, and the request of the need of the call is dropped where its registers are new
  have hW0 : WOld w (rew sa M) (laz ::
      (((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs : List Rider).map (·.1))) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hM, fun e he => by
      obtain ⟨heo, hrg⟩ := hW.frames e he
      refine ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, fun l hl => ?_⟩⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with rfl | rfl | hl
      · exact (hrg y hy).2 _ List.mem_cons_self
      · intro hx; rw [lazyRegs_ofSure] at hx
        have := (hreg y hx).1; have := (hrg y hy).1; omega
      · exact (hrg y hy).2 l (List.mem_cons_of_mem _ hl), by wold_good⟩
  have hN0 : NeedsOK (rew sa M)
      (((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · refine ⟨fun y hy => ?_, fun e he => by cases he⟩
      rw [lazyRegs_ofSure] at hy
      exact (hreg y hy).2
    · exact ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  have hRA0 : RidersApart ((laz, A 0, whole) :: (ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) := by
    refine List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_,
      List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_, hRA'⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · have hx' : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx'
        rw [lazyRegs_ofSure] at hx'
        have := (hreg x hx').1; have := hG.regs x hx; omega
      · exact hRAl y hy x hx hx'
    · have hx : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx
      rw [lazyRegs_ofSure] at hx
      have := (hreg x hx).1
      have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega
  have J : RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
        (ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)) =
      RunS (gul := gul) w sa th (riders th.there ((laz, v, whole) :: (ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)) :=
    KF.run w v whole ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) hW0 hN0 hRA0 hLA
  rw [J]
  exact congrArg RunSpec.blur
    (KS_drop_new hok hG w v whole subNed vp fP rs hW hN (fun y hy => (hreg y hy).1) hfx)

/-! ## 7. The model `callLS` toward a goal with a need -/

/-- The call op of a direct call without a memo key that passes the parts of the need: `%cal`, or `%caf` when
the callee has a ring. -/
theorem callOpR_cases (b : Bell) (rin : Option Ring) (subV : List Nat) (pro : Nat) :
    callOpR b rin none none subV pro = Pole.cal b subV pro ∨
      (∃ n, callOpR b rin none none subV pro = Pole.caf b subV pro n) ∨
      ∃ k, callOpR b rin none none subV pro = Pole.cam b subV pro k := by
  cases rin with
  | none => exact Or.inl rfl
  | some u => exact Or.inr (Or.inl ⟨_, rfl⟩)

/-- The need that `+need-ord-alloc-regs` makes holds no `%both` of two `%none`s. -/
theorem alloc_rew_noBNN {lo : NeedOrd} {sa s0 : GenSf TM} {l : Need}
    (h : liftS (needOrdAllocRegs lo) sa = some (l, s0)) : NoBNN l := by
  unfold liftS at h
  cases hh : needOrdAllocRegs lo sa.g with
  | none => rw [hh] at h; cases h
  | some r =>
    obtain ⟨l', g'⟩ := r
    rw [hh] at h; cases h
    exact alloc_noBNN lo sa.g g' l' hh

/-- `+need-ord-alloc-regs` in the terms of `rew`. -/
theorem alloc_rew' {lo : NeedOrd} {sa s0 : GenSf TM} {l : Need}
    (h : liftS (needOrdAllocRegs lo) sa = some (l, s0)) :
    ∃ M, s0 = rew sa M ∧ sa.g.re ≤ M ∧ (flattenNeed l).Nodup ∧
      (∀ x ∈ flattenNeed l, sa.g.re ≤ x ∧ x < M) ∧ needToOrd l = lo ∧ NoPNN l := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := alloc_rew h
  exact ⟨s0.g.re, e, h1, h2, h3, h4, h5⟩

/-- A goal of a state is a goal of the state with `re-gen` higher. -/
theorem GoalN.rew {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) {M : Nat} (hM : s.g.re ≤ M) :
    GoalN (rew s M) laz th :=
  ⟨hG.th_args, hG.th_blk, hG.th_soft, hG.ent, fun r hr => Nat.lt_of_lt_of_le (hG.regs r hr) hM, hG.nodup, hG.ncond,
    fun x hx => NoDef.same (s := s) (s' := RunSpec.rew s M) (hG.once x hx) rfl rfl rfl,
    ⟨fun h => hG.own.th h, fun q hq => hG.own.ent q hq⟩, hG.cel.same rfl⟩

/-- The block of a call that is not a tail call (Hoon lines 4123 to 4140, with no `+soft-new`): `+simple-next`,
`+kerf`, and the block of the call op `plf pro`, which hops to the block that `+kerf` made.  A name for a part of
the model `callLS`, so that the call with a memo key and the call without one share their proofs. -/
def callBlk (plf : Nat → Pole) (goal : CGoalL LS) : CMS TM Nat :=
  liftS (simpleNextL goal) >>= fun nx => kerfS nx >>= fun (out, pro) =>
    liftS (emit ⟨[], [plf pro], Termin.hop (jmp0 out)⟩) >>= fun o => pure o

/-- What follows the block of the call in `callLS` (Hoon lines 4178 to 4193): `+soft-bond` when the block is
soft, the formula part, `+past`, the subject part toward the need of the call, `+copy`. -/
def callEnd (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (subNed : Need)
    (region : List Nat) (callBlock : Nat) : CMS TM (NextL LS) := do
  let nexArg ← withSoft fun sf => if sf callBlock
    then softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL LS) region
    else pure (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL LS)
  let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
    else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
  let nexFol ← liftS (pastL env.cod nexFol p region)
  let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
  copyLS nexSub nexFol.laz

set_option maxHeartbeats 1600000 in
/-- **A direct call that is not soft and is made by a call op, toward a goal with a need, `mono` `|`**, with or
without a memo key: from the registers of the need of the call on (`callBlk`, `callEnd`). -/
theorem call_next {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s3 sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOKA project ans gul env code b ka p q md bNed)
    {subNed : Need} {M : Nat} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) (plf : Nat → Pole)
    (hpl : ∀ pro, CallOp (plf pro) b (flattenNeed subNed) pro md)
    {callBlock : Nat} (hblk : callBlk plf (CGoalL.next laz th) (rew sa M) = some (callBlock, s3))
    (hrest : callEnd env rp rq p q subNed region callBlock s3 = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalN sa laz th) (hkeys : KeysOK laz) (hg : Ents E sa laz)
    (hnormA : NormA laz) (hnormB : NormB laz) :
    (EnvIf Ev env.need) sb ∧ PostN sa sb laz th region nex ∧
      NextEqOn project ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callBlk at hblk
  unfold callEnd at hrest
  have hcb := hblk
  have h := hrest
  obtain ⟨nx, s0', hsn, hcb⟩ := bind_some hcb
  have hsn' : some ((⟨laz, th⟩ : NextL LS), rew sa M) = some (nx, s0') := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := bind_some hcb
  have KF := kerf_lawS (gul := gul) hk (StOK_rew hok hM) (hG.rew hM) hkeys
    (fun q hq p hp c hc => hE.sh sa q (hg q hq) p hp c hc) hnormA hnormB
  obtain ⟨o, s3', he, hcb⟩ := bind_some hcb
  cases (emit_eq s1 _ KF.ok.nodrop).symm.trans he
  have hcb' : some (s1.g.bo, emitS s1 ⟨[], [plf pro],
      Termin.hop (jmp0 out)⟩) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexArg, s3'', hw, h⟩ := bind_some h
  have hns : (emitS s1 ⟨[], [plf pro],
      Termin.hop (jmp0 out)⟩).isSoft s1.g.bo = false := by
    show (HoonMap.get s1.soft s1.g.bo).isSome = false
    rw [KF.ok.soft_none (Nat.le_refl _)]; rfl
  have hw2 : (if (emitS s1 ⟨[], [plf pro],
        Termin.hop (jmp0 out)⟩).isSoft s1.g.bo = true then
        softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS) region
      else pure (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS))
      (emitS s1 ⟨[], [plf pro], Termin.hop (jmp0 out)⟩) =
        some (nexArg, s3'') := hw
  rw [hns, ite_eq_right (by decide)] at hw2
  have hw' : some ((⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS),
      emitS s1 ⟨[], [plf pro], Termin.hop (jmp0 out)⟩) =
        some (nexArg, s3'') := hw2
  cases hw'
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact call_core (gul := gul) env snd code hc hen PreOK.envIf hE rp rq p q b key hp hq region hok hps hG hcn hM hnd
    hreg hord hnn hnb KF (fun r hr => kerf_unusedS hk (StOK_rew hok hM) (hG.rew hM) hkeys (x := r) (hreg r hr).2
      (fun hl => by have h1 := hG.regs r hl; have h2 := (hreg r hr).1; omega)
      (Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1))) _ (hpl pro) h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

set_option maxHeartbeats 1600000 in
/-- **The direct call that is not soft, toward a goal with a need, `mono` `|`** (the model `callLS` at no memo
key, when the call is not dropped and `sof` is false), whatever soft calls are open. -/
theorem two_callS {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    (hdrop : (env.pure b && noneEquivalentL laz) = false)
    (h : callLS env rp rq p q (some (b, none, ka)) (CGoalL.next laz th) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalN sa laz th) (hkeys : KeysOK laz) (hg : Ents E sa laz)
    (hnormA : NormA laz) (hnormB : NormB laz) :
    (EnvIf Ev env.need) sb ∧ PostN sa sb laz th region nex ∧
      NextEqOn project ans gul env code (Nomm.n2 p q (some (b, none, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hdrop, hbn, hsof, Bool.false_eq_true, ite_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  exact call_next (gul := gul) env snd code hc hen hE rp rq p q b none hp hq (CallNeedOKA.ofNeed hen hbn hsof) hM hnd hreg hord hnn hnb
    (fun pro => callOpR b (env.ring b) none none (flattenNeed subNed) pro)
    (fun pro => callOpR_cases b (env.ring b) (flattenNeed subNed) pro) hcb h hps hok hG hkeys hg hnormA hnormB

/-! ## 8. Toward `%pick` -/

/-- **`+simple-next` after registers were made, then a case toward what it handed back**: the frame facts.
`Post.then` of `RunSeven.lean` when the base state of the second has `re-gen` set back. -/
theorem Post.then_rew {sa s1 sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nq nex : NextL LS} {M : Nat}
    (hM : sa.g.re ≤ M) (Pq : Post (rew sa M) s1 goal region nq)
    (Pp : PostN (rew s1 sa.g.re) sb nq.laz nq.th region nex)
    (hV : Total.VwTodo → Total.VwN (rew s1 sa.g.re) sb nq.laz nq.th nex) : Post sa sb goal region nex where
  shape := fun hS => Pp.shape ((Pq.shape (hS.same rfl)).same rfl)
  celKeep := fun o ho h =>
    Pp.celKeep o (Nat.lt_of_lt_of_le ho Pq.bo_le) ((Pq.celKeep o ho (h.same rfl)).same rfl)
  parKeep := fun o ho h =>
    Pp.parKeep o (Nat.lt_of_lt_of_le ho Pq.bo_le) ((Pq.parKeep o ho (h.same rfl)).same rfl)
  celG := Pp.celG
  names := fun x ep hx _ hep _ hq =>
    Pp.names x ep hx (fun h => by have h1 : M ≤ x := (Pq.regs x h).1; omega)
      (Nat.lt_of_lt_of_le hep Pq.bo_le)
      (fun ⟨q, hq', e⟩ => by have h : sa.g.bo ≤ q.o := (Pq.ent q hq').1; omega)
      (Quiet.reSet.1 (Pq.names x ep (Nat.lt_of_lt_of_le hx hM) (fun h => h) hep (fun h => h)
        (Quiet.reSet.1 hq)))
  fam := fun hH => by
    obtain ⟨g1, f1⟩ := Pq.fam (FamHome.reSet.1 hH)
    obtain ⟨g2, f2⟩ := Pp.fam (FamG.reSet.1 g1)
    exact ⟨g2, FamFr.trans (FamFr.reR (f1.ofReL hM)) f2 (Nat.le_refl _)⟩
  defs := fun x hx _ hd => Pp.defs x hx (fun h => by have h1 : M ≤ x := (Pq.regs x h).1; omega)
    (NoDef.same (s := s1) (s' := rew s1 sa.g.re)
      (Pq.defs x (Nat.lt_of_lt_of_le hx hM) (fun h => h) (NoDef.same (s := sa) (s' := rew sa M) hd rfl rfl rfl))
      rfl rfl rfl)
  once := Pp.once
  ok := Pp.ok
  bo_le := Nat.le_trans Pq.bo_le Pp.bo_le
  re_le := Pp.re_le
  frame := fun o ho => by
    have e1 : HoonMap.get (unpM sb.g) o = HoonMap.get (unpM s1.g) o :=
      Pp.frame o (Nat.lt_of_lt_of_le ho Pq.bo_le) (fun h => Pq.th_lax (h ▸ ho))
        (fun q hq e => by have h : sa.g.bo ≤ q.o := (Pq.ent q hq).1; omega) (Pq.blk o ho)
    rw [e1]
    exact Pq.frame o ho
  th_lax := fun h => by
    have h1 : nex.th.there < s1.g.bo := Nat.lt_of_lt_of_le h Pq.bo_le
    have h2 : nex.th.there = nq.th.there := Pp.th_new.resolve_left (fun h3 => by
      have h3' : s1.g.bo ≤ nex.th.there := h3
      omega)
    exact Pp.th_lax h1 (Pq.th_lax (h2 ▸ h))
  born := fun hs => Pp.bornAfter (Pq.ok.lite.same rfl rfl rfl) (n := sa.g.bo) Pq.bo_le
    ((Pq.born (hs.same (s' := rew sa M) rfl rfl)).tail (s' := rew s1 sa.g.re) rfl rfl)
  chain := fun hs =>
    (show ChainN sa.g.bo s1 from Pq.chain (hs.same (s' := rew sa M) rfl rfl)).seq (Pp.chain Pq.ok.softTop)
      ((Pp.edges (Pq.ok.elt.same rfl rfl rfl)).base (sa := s1) rfl rfl) Pq.ok Pp.ok Pq.bo_le
      (Pp.softFr Pq.ok.softLt) (fun t ht hn _ => by
        have e : t = nq.th.there := ht
        subst e
        exact (Pq.own.th hn).lp)
  edges := fun hok =>
    ((Pq.edges (hok.same rfl rfl rfl)).base (sa := sa) rfl rfl).seq
      ((Pp.edges (Pq.ok.elt.same rfl rfl rfl)).base (sa := s1) rfl rfl) Pq.bo_le Pq.th_new
      (fun h => Pq.th_nojmp ((NoJmp.of_elt hok h).same (s' := rew sa M) rfl rfl))
  jumps := (Pq.jumps.base (sa := sa) (Nat.le_refl _) rfl rfl).trans
    (Pp.jumps.base (sa := s1) (Nat.le_refl _) rfl rfl) Pq.bo_le (fun t ht h => by
      have h' : t = nq.th.there := h
      rcases Pq.th_new with h2 | h2
      · have h2' : sa.g.bo ≤ nq.th.there := h2
        omega
      · rw [h']; exact h2)
  vw := fun hT hok hG =>
    (Total.VwF.base (sa := sa) (Pq.vw hT (StOK_rew hok hM) (by cases goal <;> exact hG)) rfl rfl rfl rfl rfl hM).then (hV hT)
      rfl rfl rfl rfl Pq.bo_le (Nat.le_refl _)
      (fun q hq => (Pq.ent ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1)
      (fun r hr => Nat.le_trans hM (Pq.regs r hr).1)
  th_nojmp := fun h => Pp.th_nojmp (NoJmp.same (s := s1) (s' := rew s1 sa.g.re) (by
    rcases Pp.th_new with h' | h'
    · exact NoJmp.of_ge Pq.ok (show s1.g.bo ≤ nex.th.there from h')
    · have e : nex.th.there = nq.th.there := h'
      rw [e] at h ⊢
      exact Pq.th_nojmp (NoJmp.same (s := sa) (s' := rew sa M) h rfl rfl)) rfl rfl)
  own := OwnP.trans (show Owns sa (rew s1 sa.g.re) from Pq.own.old) Pp.own Pq.bo_le
    (fun h1 h2 => by
      have h2x : nex.th.there < s1.g.bo := h2
      have e : nex.th.there = nq.th.there := Pp.th_new.resolve_left (fun h3 => by
        have h3x : s1.g.bo ≤ nex.th.there := h3
        omega)
      rw [e] at h1 ⊢; exact Pq.own.th h1)
  soft_old := fun o ho => by
    have e1 : HoonMap.get sb.soft o = HoonMap.get s1.soft o :=
      Pp.soft_old o (Nat.lt_of_lt_of_le ho Pq.bo_le)
        (fun q hq p hp e => by have h : sa.g.bo ≤ p.o := Pq.lab_new q hq p hp; omega)
    rw [e1]
    exact Pq.soft_old o ho
  sofp_old := fun l hl => by
    have e1 : HoonMap.get sb.sofp l = HoonMap.get s1.sofp l :=
      Pp.sofp_old l (Nat.lt_of_lt_of_le hl Pq.bo_le)
        (fun q hq e => by have h : sa.g.bo ≤ q.o := (Pq.ent q hq).1; omega)
    rw [e1]
    exact Pq.sofp_old l hl
  cond_old := fun k hk => by
    have e1 : HoonMap.get sb.g.cond k = HoonMap.get s1.g.cond k := Pp.cond_old k hk
    rw [e1]
    exact Pq.cond_old k (Nat.lt_of_lt_of_le hk hM)
  th_args := Pp.th_args
  th_new := by
    rcases Pp.th_new with h | h
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [h]; exact Pq.th_new
  th_blk := Pp.th_blk
  ent := fun q hq => by
    obtain ⟨h, he⟩ := Pp.ent q hq
    refine ⟨?_, he⟩
    rcases h with h | ⟨e, he', heq⟩
    · exact Nat.le_trans Pq.bo_le h
    · rw [← heq]; exact (Pq.ent e he').1
  regs := fun r hr => by
    obtain ⟨h, hlt⟩ := Pp.regs r hr
    refine ⟨?_, hlt⟩
    rcases h with h | h
    · exact h
    · exact Nat.le_trans hM (Pq.regs r h).1
  nodup := Pp.nodup
  ncond := Pp.ncond
  cond := fun k e he => by
    rcases Pp.cond k e he with h | ⟨hk, h⟩
    · exact (Pq.cond k e h).imp id (fun ⟨a, c⟩ => ⟨Nat.le_trans hM a, c⟩)
    · refine Or.inr ⟨hk, ?_⟩
      rcases h with h | ⟨q, hq, h⟩
      · exact h
      · exact Pq.ent_tag q hq e.2 h
  tags := fun o ho => by
    have e1 : HoonMap.get sb.g.tags o = HoonMap.get s1.g.tags o := Pp.tags o (Nat.lt_of_lt_of_le ho Pq.bo_le)
    rw [e1]
    exact Pq.tags o ho
  ent_tag := fun q hq t ht => by
    rcases Pp.ent_tag q hq t ht with h | ⟨q', hq', h⟩
    · exact h
    · exact Pq.ent_tag q' hq' t h
  blk := fun o ho h => Pq.blk o ho (Pp.blk o (Nat.lt_of_lt_of_le ho Pq.bo_le) h)
  lax := Pp.lax
  norm := Pp.norm
  normB := Pp.normB
  keys := Pp.keys
  lab_new := fun q hq p hp => by
    rcases Pp.lab_new q hq p hp with h | ⟨e, he, p', hp', hpo⟩
    · exact Nat.le_trans Pq.bo_le h
    · rw [← hpo]; exact Pq.lab_new e he p' hp'
  th_soft := fun _ => Pp.th_soft

/-- **The request of a need whose registers are all new, in front of the riders at a block**: the run from the
block does not see it. -/
theorem RunS_drop_rider {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (ned : Need) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hnew : ∀ r ∈ flattenNeed ned, s.g.re ≤ r) (hfx : fits ned x = true) :
    RunS (gul := gul) w s (jmp0 t) (riders t ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS (gul := gul) w s (jmp0 t) (riders t rs) := by
  have eL : riders t ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs) =
      (⟨t, ⟨ned, HoonSet.empty⟩, x, fP⟩ : Req) :: riders t rs := by rw [riders_cons]; rfl
  rw [eL]
  refine RunS_drop_freshN hok t hb hso w _ rfl _ (fun m => ?_) (fun e he y hy => ?_)
  · rw [fillReq_nolook]
    cases hf : fillNeed fP ned x m with
    | none =>
      have := fillNeed_isSome fP ned x m
      rw [hf, hfx] at this; cases this
    | some m' => exact ⟨m', rfl, fillNeed_above fP ned x m m' hf hnew⟩
  · rcases List.mem_append.1 he with h2 | h1
    · simp only [riders, List.mem_flatMap] at h2
      obtain ⟨rd, hrd, hx'⟩ := h2
      rw [about_eq] at hx'
      have hNr := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact hNr y (mem_lazyRegs.2 (Or.inl hy))
      · exact hNr y (entries_regs hx' y hy)
    · exact ((hW.frames e h1).2 y hy).1

/-- A rider whose noun lacks a part of its sure need, at a block without parameters that is no block of a bond:
the run from the block is a crash with the trace of the entry. -/
theorem RunS_rider_crash {s : GenSf TM} (t : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = [])
    (hso : HoonMap.get s.soft t = none) (w : World σ) (rs : List Rider)
    (h : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    RunS (gul := gul) w s ⟨[], t⟩ (riders t rs) = some (Tone.two w.trace) := by
  obtain ⟨r, hr, hno⟩ := h
  obtain ⟨bt, hbt, hpt⟩ := hb
  refine RunS_entry_crash w t bt _ hbt hpt hso
    (fills_none_of_mem _ _ ⟨t, r.1.sure, r.2.1, r.2.2⟩ (List.mem_filter.2 ⟨List.mem_append_left _ ?_, by simp⟩)
      (fun m' => ?_))
  · simp only [riders, List.mem_flatMap]
    exact ⟨r, hr, by rw [about_eq]; exact List.mem_cons_self⟩
  · cases hf : fillReq m' ⟨t, r.1.sure, r.2.1, r.2.2⟩ with
    | none => rfl
    | some m1 =>
      have hr' : hasParts r.1.sure r.2.1 = true := by
        unfold hasParts
        rw [fillReq_isSome HoonMap.empty m' 0 t _ _ whole r.2.2, hf]
        rfl
      rw [hr'] at hno; cases hno

/-- What a `%pick` does with a product does not see the request of a need whose registers are all new. -/
theorem KS_pick_drop {s : GenSf TM} (hok : StOK s) {z o : Jmp} (hG : GoalOK s (CGoalL.pick z o))
    (w : World σ) (v : Noun) (f f' : Form) (ned : Need) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hnew : ∀ r ∈ flattenNeed ned, s.g.re ≤ r) (hfx : fits ned x = true) :
    KS (gul := gul) w s (CGoalL.pick z o) v f ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs) =
      KS (gul := gul) w s (CGoalL.pick z o) v f' rs := by
  obtain ⟨hza, hoa, hzb, hob, hzs, hos, _, _⟩ := hG
  have h1 : RunS (gul := gul) w s z (riders z.there ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS (gul := gul) w s z (riders z.there rs) := by
    rw [jmp_eta z hza]
    exact RunS_drop_rider (gul := gul) hok z.there hzb hzs w ned x fP rs hW hN hnew hfx
  have h2 : RunS (gul := gul) w s o (riders o.there ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS (gul := gul) w s o (riders o.there rs) := by
    rw [jmp_eta o hoa]
    exact RunS_drop_rider (gul := gul) hok o.there hob hos w ned x fP rs hW hN hnew hfx
  show (if v = A 0 then RunS (gul := gul) w s z (riders z.there ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs))
      else if v = A 1 then RunS (gul := gul) w s o (riders o.there ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs))
      else crash w) =
    (if v = A 0 then RunS (gul := gul) w s z (riders z.there rs) else if v = A 1 then RunS (gul := gul) w s o (riders o.there rs)
      else crash w)
  rw [h1, h2]

/-- What a `%pick` does with a product, when a rider lacks a part of its sure need: a crash with the trace of
the entry. -/
theorem KS_pick_crash {s : GenSf TM} {z o : Jmp} (hG : GoalOK s (CGoalL.pick z o)) (w : World σ) (v : Noun)
    (f : Form) (rs : List Rider) (h : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    KS (gul := gul) w s (CGoalL.pick z o) v f rs = some (Tone.two w.trace) := by
  obtain ⟨hza, hoa, hzb, hob, hzs, hos, _, _⟩ := hG
  have h1 : RunS (gul := gul) w s z (riders z.there rs) = some (Tone.two w.trace) := by
    rw [jmp_eta z hza]
    exact RunS_rider_crash (gul := gul) z.there hzb hzs w rs h
  have h2 : RunS (gul := gul) w s o (riders o.there rs) = some (Tone.two w.trace) := by
    rw [jmp_eta o hoa]
    exact RunS_rider_crash (gul := gul) o.there hob hos w rs h
  show (if v = A 0 then RunS (gul := gul) w s z (riders z.there rs) else if v = A 1 then RunS (gul := gul) w s o (riders o.there rs)
      else crash w) = _
  rw [h1, h2]
  by_cases a : v = A 0
  · rw [ite_eq_left a]
  · rw [ite_eq_right a]
    by_cases c : v = A 1
    · rw [ite_eq_left c]
    · rw [ite_eq_right c]; rfl

/-- The world and the riders of a state, with one more rider whose registers were made since: old for the state
with `re-gen` above those registers, and apart. -/
theorem new_rider_old {sa : GenSf TM} {M : Nat} (hM : sa.g.re ≤ M) {subNed : Need}
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (w : World σ) (rs : List Rider) (vp : Noun)
    (fP : Form) (hW : WOld w sa (rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1))) (hRA : RidersApart rs) :
    WOld w (rew sa M) (((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs : List Rider).map (·.1)) ∧
      NeedsOK (rew sa M) (((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs : List Rider).map (·.1)) ∧
      RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) := by
  refine ⟨⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hM, fun e he => ?_, by wold_good⟩, fun l hl => ?_,
    List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_, hRA⟩⟩
  · obtain ⟨heo, hrg⟩ := hW.frames e he
    refine ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, fun l hl => ?_⟩⟩
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · intro hx; rw [lazyRegs_ofSure] at hx
      have := (hreg y hx).1; have := (hrg y hy).1; omega
    · exact (hrg y hy).2 l hl
  · simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · refine ⟨fun y hy => ?_, fun e he => by cases he⟩
      rw [lazyRegs_ofSure] at hy
      exact (hreg y hy).2
    · exact ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  · have hx : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx
    rw [lazyRegs_ofSure] at hx
    have := (hreg x hx).1
    have := (hN y.1 (List.mem_map_of_mem hy)).1 x hx'; omega

/-- What a goal does with a product does not read `re-gen`. -/
theorem KS_rew (w : World σ) (s : GenSf TM) (N : Nat) (goal : CGoalL LS) (v : Noun) (f : Form) (rs : List Rider) :
    KS (gul := gul) w (rew s N) goal v f rs = KS (gul := gul) w s goal v f rs := by
  cases goal <;> rfl

/-- What a goal without a need does with a product does not see a rider whose registers are all new and whose
noun has the parts asked for.  (Toward `%done` no rider is fetched at all.) -/
theorem KS_flat_drop {s : GenSf TM} (hok : StOK s) {goal : CGoalL LS} (hflat : Flat goal) (hG : GoalOK s goal)
    (w : World σ) (v : Noun) (f f' : Form) (ned : Need) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hnew : ∀ r ∈ flattenNeed ned, s.g.re ≤ r) (hfx : fits ned x = true) :
    KS (gul := gul) w s goal v f ((ofSure ⟨ned, HoonSet.empty⟩, x, fP) :: rs) = KS (gul := gul) w s goal v f' rs := by
  cases goal with
  | next laz th => exact hflat.elim
  | done => rfl
  | pick z o => exact KS_pick_drop (gul := gul) hok hG w v f f' ned x fP rs hW hN hnew hfx

/-- What a goal without a need does with a product, when a rider lacks a part of its sure need: a crash with
the trace of the entry.  Toward `%done` there is no such rider (`DoneRiders`). -/
theorem KS_flat_crash {s : GenSf TM} {goal : CGoalL LS} (hflat : Flat goal) (hG : GoalOK s goal) (w : World σ)
    (v : Noun) (f : Form) (rs : List Rider) (hD : DoneRiders goal rs)
    (h : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) : KS (gul := gul) w s goal v f rs = some (Tone.two w.trace) := by
  cases goal with
  | next laz th => exact hflat.elim
  | done =>
    obtain ⟨r, hr, hf⟩ := h
    rw [hD rfl r hr] at hf
    cases hf
  | pick z o => exact KS_pick_crash (gul := gul) hG w v f rs h

set_option maxHeartbeats 3200000 in
/-- **A direct call that is not soft and is made by a call op, toward a goal without a need, `mono` `|`**, with
or without a memo key: from the registers of the need of the call on (`callBlk`, `callEnd`).  `+simple-next`
emits the block of the goal on one new register (the branch of a `%pick`, or the return of a `%done` when the
call is not a tail call), `+kerf` goes toward that register, then the block of the call (`call_mid`).  On a
product, `+kerf` and the block of `+simple-next` hand it to the goal, and the request of the need of the call
is dropped there, in the state before its registers were made. -/
theorem call_flat {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {goal : CGoalL LS} (hflat : Flat goal) {region : List Nat} {sa s3 sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOKA project ans gul env code b ka p q md bNed)
    {subNed : Need} {M : Nat} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) (plf : Nat → Pole)
    (hpl : ∀ pro, CallOp (plf pro) b (flattenNeed subNed) pro md)
    {callBlock : Nat} (hblk : callBlk plf goal (rew sa M) = some (callBlock, s3))
    (hrest : callEnd env rp rq p q subNed region callBlock s3 = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb goal region nex ∧
      FlatEqOn project ans gul env code (Nomm.n2 p q (some (b, key, ka))) goal sa sb nex ∧ Ents E sb nex.laz := by
  unfold callBlk at hblk
  unfold callEnd at hrest
  have hcb := hblk
  have h := hrest
  obtain ⟨nz, sx, hsn, hcb⟩ := bind_some hcb
  -- `+simple-next` toward the `%pick`, as the case `[%0 1]`
  have hz : zeroRun 1 goal (rew sa M) = some (nz, sx) := by
    unfold zeroRun
    rw [ite_eq_right (by decide), cms_bind_some _ hsn, ite_eq_left rfl]
    rfl
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hG0 : GoalOK (rew sa M) goal := by cases goal <;> exact hG
  obtain ⟨hpx, Pq, Eq, gz⟩ := zero_flat (gul := gul) (G := Ents E) (fun s sur => Ents.ofSure E s sur) PreOK.envIf env code 1
    goal region (rew sa M) sx nz hz hflat (PreOK.envIf.same (s := sa) rfl hps) hok0 hG0 ⟨hst.norm, hst.keys, hst.laxB⟩
  have hGz : GoalN sx nz.laz nz.th := Pq.goalN hok0 hG0
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := bind_some hcb
  have KF := kerf_lawS (gul := gul) hk Pq.ok hGz Pq.keys (fun q hq => hE.sh _ _ (gz q hq)) Pq.norm Pq.normB
  obtain ⟨o', s3', he, hcb⟩ := bind_some hcb
  cases (emit_eq s1 _ KF.ok.nodrop).symm.trans he
  have hcb' : some (s1.g.bo, emitS s1 ⟨[], [plf pro],
      Termin.hop (jmp0 out)⟩) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexArg, s3'', hw, h⟩ := bind_some h
  have hns : (emitS s1 ⟨[], [plf pro],
      Termin.hop (jmp0 out)⟩).isSoft s1.g.bo = false := by
    show (HoonMap.get s1.soft s1.g.bo).isSome = false
    rw [KF.ok.soft_none (Nat.le_refl _)]; rfl
  have hw2 : (if (emitS s1 ⟨[], [plf pro],
        Termin.hop (jmp0 out)⟩).isSoft s1.g.bo = true then
        softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS) region
      else pure (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS))
      (emitS s1 ⟨[], [plf pro], Termin.hop (jmp0 out)⟩) =
        some (nexArg, s3'') := hw
  rw [hns, ite_eq_right (by decide)] at hw2
  have hw' : some ((⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS),
      emitS s1 ⟨[], [plf pro], Termin.hop (jmp0 out)⟩) =
        some (nexArg, s3'') := hw2
  cases hw'
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  -- the state in which the block of the call is emitted
  have hbox : sa.g.bo ≤ sx.g.bo := Pq.bo_le
  have hrex : M ≤ sx.g.re := Pq.re_le
  have hbo1 : s1.g.bo = sx.g.bo + 1 := KF.bo
  have hpro : pro = sx.g.re := KF.r_eq
  have hre1 : sx.g.re < s1.g.re := KF.re_lt
  have MID : CallMid sa M s1 out pro :=
    { ok := KF.ok
      pro_nodef := KF.nodef
      nodef := fun r h1 h2 => KF.defs r (by omega) (fun hl => by have h3 : M ≤ r := (Pq.regs r hl).1; omega)
        (Pq.defs r h2 (fun h => h) (NoDef.same (s := sa) (s' := rew sa M) (NoDef.of_ge hok h1) rfl rfl rfl))
      bo := by omega
      blk := KF.blk
      pro_ge := by omega
      pro_lt := by omega
      ncond := KF.ncond
      cond_old := fun k hk => by
        rw [KF.cond_old k (by omega)]
        exact Pq.cond_old k hk
      cel_o := KF.cel_o
      nsoft := by rw [KF.o_eq]; exact KF.soft_keys _ (Pq.ok.soft_none (Nat.le_refl _)) }
  obtain ⟨hpb, PP, VP, gb, RUN⟩ := call_mid (gul := gul) env snd code hc hen PreOK.envIf hE rp rq p q b key hp hq region hok hcn
    hM hnd hreg hord hnn hnb MID (fun r hr => kerf_unusedS hk Pq.ok hGz Pq.keys (x := r)
      (Nat.lt_of_lt_of_le (hreg r hr).2 hrex)
      (fun hl => by have h1 : M ≤ r := (Pq.regs r hl).1; have h2 := (hreg r hr).2; omega)
      (simple_flat_unused hflat hok0 hG0 hsn (hreg r hr).2 (Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1))))
    (PreOK.envIf sx s1 (RecK.of_reqOld Pq.ok.softTop KF.soft_keys KF.req_old) hpx) _ (hpl pro) h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)
  have Pk : PostN (rew sx sa.g.re) sb nz.laz nz.th region nex := by
    exact kerf_then_rew (gul := gul) (sa := rew sx sa.g.re) (M := sx.g.re) (Nat.le_trans hM hrex) KF PP VP
  refine ⟨hpb, Post.then_rew hM Pq Pk (fun hT =>
    -- the view of `+kerf` then the case toward its register, from the state of `+simple-next` with `re-gen` set
    -- back (`kerf_then_vw`)
    kerf_then_vw (gul := gul) (sa := rew sx sa.g.re) (s := sx) (s1' := rew s1 sa.g.re) KF Pq.ok hGz (VP hT)
      rfl rfl rfl rfl rfl (Nat.le_trans hM hrex) rfl rfl rfl rfl (by show sx.g.bo ≤ s1.g.bo; omega)
      (Nat.le_refl _)), ?_, gb⟩
  -- (RUN)
  intro σ w argD subj rs fuel f hW hN hRA hD hO hF hR hS
  refine ⟨whole, ?_⟩
  refine RUN w argD rs fuel f (fun v => KS (gul := gul) w sa goal v whole rs) hW hN hRA hO hF hR hS
    (fun v vp fP hfx _ => ?_) (fun hex v => KS_flat_crash (gul := gul) hflat hG w v whole rs hD hex)
  obtain ⟨hW0, hN0, hRA0⟩ := new_rider_old hM hreg w rs vp fP hW hN hRA
  -- `+kerf` hands the product to the register of `+simple-next`
  have hW1 : WOld w sx (nz.laz :: ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs : List Rider).map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW0.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW0.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have h1 : M ≤ r := (Pq.regs r hx).1; have h2 : r < M := hlt; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK sx (((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs : List Rider).map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN0 l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN0 l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nz.laz, A 0, whole) :: (ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) :=
    List.pairwise_cons.2 ⟨fun y hy x hx hx' => by
      have a : x < M := (hN0 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)).1 x hx'
      have c : M ≤ x := (Pq.regs x hx).1
      omega, hRA0⟩
  have hL1 : LabApart sx nz.laz (ridersE ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) ++ w.frames) :=
    fun e he _ x hx hxe => by
      have h1 : sa.g.bo ≤ e.o := (Pq.ent e he).1
      rcases List.mem_append.1 hx with hx | hx
      · have h2 : x.o < sa.g.bo := hN0.ridersE_lt hok0 x hx
        omega
      · have h2 : x.o < sa.g.bo := (hW0.frames x hx).1
        omega
  have J : RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
        (ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)) =
      RunNexS (gul := gul) w sx nz v whole (riders nz.th.there ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)) := by
    have J0 := KF.run w v whole ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) hW1 hN1 hA1 hL1
    rw [riders_cons nz.th.there nz.laz] at J0
    exact J0
  -- the block of `+simple-next` hands it to the `%pick`
  have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
    nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
  obtain ⟨f', hqE0⟩ := Eq w v ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) 1 whole hW0 hN0 hRA0
    (fun e r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hasParts_fits subNed vp hfx
      · exact hD e r hr) (hO.oneS hS) (Fits.simple code 1 v) (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
  have hqE : RunSpec.blur (RunNexS (gul := gul) w sx nz v whole
        (riders nz.th.there ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs))) =
      RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
        | some (Tone.zero u) => KS (gul := gul) w (rew sa M) goal u f'
            ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)
        | r => r) := hqE0
  rw [hz1] at hqE
  rw [J, hqE]
  -- the request of the need of the call is dropped at the target of the `%pick`
  have hd : KS (gul := gul) w (rew sa M) goal v f' ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs) =
      KS (gul := gul) w sa goal v whole rs :=
    (KS_rew (gul := gul) w sa M goal v f' _).trans
      (KS_flat_drop hok hflat hG w v f' whole subNed vp fP rs hW hN (fun y hy => (hreg y hy).1) hfx)
  exact congrArg RunSpec.blur hd

/-- **The direct call that is not soft, toward `%pick`, `mono` `|`** (the model `callLS` at no memo key and
`sof` false), whatever soft calls are open: `call_flat`. -/
theorem two_callS_pick {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {z o : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    (h : callLS env rp rq p q (some (b, none, ka)) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o))
    (hst : StatPre sa (CGoalL.pick z o) region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      FlatEqOn project ans gul env code (Nomm.n2 p q (some (b, none, ka))) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hbn, hsof, Bool.false_eq_true, ite_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  exact call_flat (gul := gul) env snd code hc hen hE rp rq p q b none hp hq (goal := CGoalL.pick z o) trivial
    (CallNeedOKA.ofNeed hen hbn hsof) hM hnd hreg hord hnn hnb
    (fun pro => callOpR b (env.ring b) none none (flattenNeed subNed) pro)
    (fun pro => callOpR_cases b (env.ring b) (flattenNeed subNed) pro) hcb h hps hok hG hst

/-! ## 9. The tail call: toward `%done` -/

/-- What a run toward a need that asks nothing and has no entry hands back, whatever its target, is what a run
toward a goal without a need hands back, when the block handed back is new. -/
theorem PostN0.toFlat {sa sb : GenSf TM} {region : List Nat} {nex : NextL LS} (goal : CGoalL LS)
    (P : PostN0 sa sb (ofSure Sure.bunt) ⟨[], sa.g.bo⟩ region nex) (hJ : Jmps sa sb (PickT goal))
    (hN : NoJmp sa nex.th.there → NoJmp sb nex.th.there) (hE : ELt sa → EJ sa.g.bo sa sb (PickT goal))
    (hB : SoftTop sa → BornP sa.g.bo sb nex.th.there) (hC : SoftTop sa → ChainN sa.g.bo sb)
    (hF : FamHome sa → FamG sb nex.laz ∧ FamFr sa sb)
    (hNm : Names sa sb (fun _ => False) (fun _ => False)) (hSh : BlkShape sa → BlkShape sb)
    (hK : CelKeep sa sb) (hPK : ParKeep sa sb) (hCG : CelG sb nex.laz nex.th)
    (hV : Total.VwTodo → Total.VwF sa sb (Total.flatHeads goal) nex) :
    Post sa sb goal region nex where
  shape := hSh
  celKeep := hK
  parKeep := hPK
  celG := hCG
  names := hNm
  fam := hF
  edges := hE
  born := hB
  chain := hC
  defs := P.defs.wide (fun x _ h => by rw [lazyRegs_bunt] at h; cases h)
  once := P.once
  ok := P.ok
  bo_le := P.bo_le
  re_le := P.re_le
  frame := fun o ho => P.frame o ho (fun _ => rfl) (fun q hq => by cases hq) (fun ⟨y, hy, _⟩ => by cases hy)
  th_lax := fun h => P.th_lax h rfl
  jumps := hJ
  vw := fun hT _ _ => hV hT
  th_nojmp := hN
  own := P.own
  soft_old := fun o ho => P.soft_old o ho (fun q hq => by cases hq)
  sofp_old := fun l hl => P.sofp_old l hl (fun q hq => by cases hq)
  cond_old := P.cond_old
  th_args := P.th_args
  th_new := by
    rcases P.th_new with h | h
    · exact Or.inl h
    · exact Or.inl (by have h' : nex.th.there = sa.g.bo := h; omega)
  th_blk := P.th_blk
  ent := fun q hq => by
    obtain ⟨h, he⟩ := P.ent q hq
    refine ⟨?_, he⟩
    rcases h with h | ⟨e, he', _⟩
    · exact h
    · cases he'
  regs := fun r hr => by
    obtain ⟨h, hlt⟩ := P.regs r hr
    refine ⟨?_, hlt⟩
    rcases h with h | h
    · exact h
    · rw [lazyRegs_bunt] at h; cases h
  nodup := P.nodup
  ncond := P.ncond
  cond := fun k e he => by
    rcases P.cond k e he with h | ⟨hk, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨hk, ?_⟩
      rcases h with h | ⟨q, hq, _⟩
      · exact h
      · cases hq
  tags := P.tags
  ent_tag := fun q hq t ht => by
    rcases P.ent_tag q hq t ht with h | ⟨q', hq', _⟩
    · exact h
    · cases hq'
  blk := fun o ho h => by
    obtain ⟨y, hy, _⟩ := P.blk o ho h
    cases hy
  lax := P.lax
  norm := P.norm
  normB := P.normB
  keys := P.keys
  lab_new := fun q hq p hp => by
    rcases P.lab_new q hq p hp with h | ⟨e, he, _⟩
    · exact h
    · cases he
  th_soft := fun _ => P.th_soft

/-- The same of a run that jumps to no old block. -/
theorem PostN.toFlat {sa sb : GenSf TM} {region : List Nat} {nex : NextL LS} (goal : CGoalL LS)
    (P : PostN sa sb (ofSure Sure.bunt) ⟨[], sa.g.bo⟩ region nex)
    (hV : Total.VwTodo → Total.VwF sa sb (Total.flatHeads goal) nex) : Post sa sb goal region nex :=
  P.toPostN0.toFlat goal (P.jumps.wide (fun t ht h => absurd h (by
    show t ≠ sa.g.bo
    omega))) P.th_nojmp (fun hok => (P.edges hok).wide (fun t ht h => absurd h (by
    show t ≠ sa.g.bo
    omega))) P.born P.chain (fun hH => P.fam (FamG.ofSureFree hH (fun x hx => by cases hx)))
    ((P.names).wide (fun x _ h => by rw [lazyRegs_bunt] at h; cases h)
      (fun _ _ ⟨q, hq, _⟩ => by cases hq)) P.shape P.celKeep P.parKeep P.celG hV

/-- A tail jump names precisely the registers of its chosen entry. -/
inductive TailOp (b : Bell) : Termin → List Nat → Bool → Prop
  | jmp (v) : TailOp b (.jmp b v) v false
  | jmf (v n) : TailOp b (.jmf b v n) v false
  | jsp (r) : TailOp b (.jsp b r) [r] true
  | jsf (r n) : TailOp b (.jsf b r n) [r] true

theorem TailOp.parts {fin b v} (h : fin = Termin.jmp b v ∨ ∃ n, fin = Termin.jmf b v n) :
    TailOp b fin v false := by
  rcases h with rfl | ⟨n,rfl⟩
  · exact .jmp _
  · exact .jmf _ _

theorem TailOp.regs {b fin v md} (h : TailOp b fin v md) : Opt.finRegs fin = v := by cases h <;> rfl
theorem TailOp.targets {b fin v md} (h : TailOp b fin v md) : finTargets fin = [] := by cases h <;> rfl
theorem TailOp.jmps {b fin v md} (h : TailOp b fin v md) : Opt.getJmps fin = [] := by cases h <;> rfl

theorem TailOp.fixed {b fin v md} (h : TailOp b fin v md) (f : Nat → Nat) (hv : v.map f = v) :
    renFin f fin = fin := by
  cases h <;> simp [renFin] at hv ⊢ <;> simp [hv]

/-- The step of the block `[~ ~ jump-op]` for a jump op with arguments, `%jmp` or `%jmf`, when its requests can
be honoured and its argument registers hold nouns: the oracle's answer is the outcome. -/
theorem blockStep_tail {md : Bool} (O : Oracle σ) (scry : Noun) (fin : Termin) (a : Bell) (v : List Nat) (o : Nat)
    (rqs : List Req) (st st' : σ) (regs m1 : Regs) (trace : Trace) (vs : List Noun) (ton : Tone)
    (hfin : TailOp a fin v md)
    (h : fills regs rqs = some m1) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a md vs trace scry = some (ton, st')) :
    blockStep O scry ⟨[], [], fin⟩ rqs st regs trace ⟨[], o⟩ = some (.inl (ton, st')) := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  cases hfin <;>
    simp [blockStep, evalPass, evalPassLoop, h', runOps, hv, hO, finStep]
  all_goals
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x,hr,hx⟩ := hv
    obtain ⟨ys,hy,hv⟩ := hx; cases hy; cases hv
    simp [hr,hO]

/-- The state after the block of the tail call, from the state before the registers of the need of the call. -/
theorem jump_ext {md : Bool} {sa : GenSf TM} (hok : StOK sa) {M : Nat} (hM : sa.g.re ≤ M) (fin : Termin) (bl : Bell)
    (v : List Nat) (hv : ∀ x ∈ v, x < M) (hfin : TailOp bl fin v md)
    (region : List Nat) : CallExt sa (emitS (rew sa M) ⟨[], [], fin⟩) region := by
  have ok3 : StOK (emitS (rew sa M) ⟨[], [], fin⟩) := by
    refine StOK_emit (StOK_rew hok hM) _ ?_ ?_ ?_
      (by intro t ht; cases hfin <;> simp [finTargets] at ht)
    · intro t ht
      cases hfin <;> simp [finTargets] at ht
    · intro x hx
      simp [Opt.blockDefs] at hx
    · intro x hx
      rw [hfin.regs] at hx; exact hv x hx
  exact
    { ok := ok3
      shape := fun hS => (BlkShape.same (s' := rew sa M) hS rfl).emitEnd (StOK_rew hok hM).toLab _ _
        (by cases hfin <;> rfl)
      celKeep := fun o ho h => (h.same (s' := rew sa M) rfl).emitS_old ho _
      parKeep := fun o ho h => (h.same (s' := rew sa M) rfl).emitS_old ho _
      bo_le := Nat.le_succ _
      re_le := hM
      frame := fun o ho => by
        rw [get_unpM_emitS]
        show (if o = sa.g.bo then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt ho)]
        rfl
      soft_old := fun _ _ => rfl
      sofp_old := fun _ _ => rfl
      cond_old := fun _ _ => rfl
      cond := fun _ _ h => Or.inl h
      tags := fun _ _ => rfl
      owns := Owns.sameF rfl (BFr.emit hok _) }

/-- The block of the tail call in the open code: no register of it is a proxy. -/
theorem tail_blk {md : Bool} {s0 : GenSf TM} (bl : Bell) (fin : Termin) (subNed : Need)
    (hfin : TailOp bl fin (flattenNeed subNed) md)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none) :
    HoonMap.get (unpM (emitS s0 ⟨[], [], fin⟩).g) s0.g.bo = some ⟨[], [], fin⟩ := by
  have huv : (flattenNeed subNed).map (unproxy s0.g.cond) = flattenNeed subNed := by
    have e : ∀ l : List Nat, (∀ r ∈ l, HoonMap.get s0.g.cond r = none) → l.map (unproxy s0.g.cond) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h
        rw [List.map_cons, unproxy_fix (h a List.mem_cons_self), ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    exact e _ hsc
  rw [get_unpM_emitS]
  show (if s0.g.bo = s0.g.bo then some (renBlob (unproxy s0.g.cond) ⟨[], [], fin⟩) else _) = _
  rw [ite_eq_left rfl]
  simp only [renBlob, List.map, hfin.fixed _ huv]

set_option maxHeartbeats 1600000 in
/-- **(TAIL), the block of a tail call.**  In the state after the block is emitted, the run from the block with
the need of the callee requested about `x` and the riders: the oracle's answer to the call with the arguments
of `x` when every request can be honoured, and a crash with the trace of the entry when `x` lacks a part of
the need. -/
theorem jump_block {md : Bool} {s0 : GenSf TM} (hok : StOK s0) (bl : Bell) (fin : Termin) (subNed : Need)
    (hfin : TailOp bl fin (flattenNeed subNed) md)
    (hnl : ordNoLax (needToOrd subNed) = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s0 (rs.map (·.1))) (hN : NeedsOK s0 (rs.map (·.1)))
    (hRA : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs))
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) :
    (fits subNed x = false → RunS (gul := gul) w (emitS s0 ⟨[], [], fin⟩) (jmp0 s0.g.bo)
      (riders s0.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) = some (Tone.two w.trace)) ∧
    (fits subNed x = true → ∀ ton, (∀ vals, split (needToOrd subNed) x = some vals →
        w.O.call w.st bl md vals w.trace gul = some (ton, w.st)) →
      RunS (gul := gul) w (emitS s0 ⟨[], [], fin⟩) (jmp0 s0.g.bo)
        (riders s0.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) = some ton) := by
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have n1 : HoonMap.get s0.sofp s0.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hEl : ∀ q ∈ ridersE rs, q.o < s0.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s0.g.bo := fun q hq => (hW.frames q hq).1
  have hblk := tail_blk (s0 := s0) bl fin subNed hfin hsc
  have eS : ∀ y, ((⟨0, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS 0 rs).map (atO y) =
      ⟨y, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS y rs := by
    intro y; rw [List.map_cons, ridersS_atO]; rfl
  have stepA : RunS (gul := gul) w (emitS s0 ⟨[], [], fin⟩) (jmp0 s0.g.bo)
        (riders s0.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS (gul := gul) w (emitS s0 ⟨[], [], fin⟩) ⟨[], s0.g.bo⟩
        ((⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s0.g.bo rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ (L := [⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ riders s0.g.bo rs)
      (L' := [⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ (ridersS s0.g.bo rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s0 ([_] ++ riders s0.g.bo rs) = labs s0 ([_] ++ (ridersS s0.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  have hf : (((⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS s0.g.bo rs) ++ ridersE rs ++
        w.frames).filter (·.o == s0.g.bo) =
      ⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s0.g.bo rs := by
    rw [← eS, List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => Nat.ne_of_lt (hEl q hq)), filter_o_nil (fun q hq => Nat.ne_of_lt (hFl q hq)),
      List.append_nil, List.append_nil]
  refine ⟨fun hfx => ?_, fun hfx ton hO => ?_⟩
  · rw [stepA]
    refine RunS_entry_crash w s0.g.bo _ _ hblk rfl (hok.soft_none (Nat.le_refl _)) ?_
    rw [hf, fills_cons, fillReq_nolook]
    cases hm0 : fillNeed fP subNed x w.store with
    | none => rfl
    | some m0 =>
      have hs := fillNeed_isSome fP subNed x w.store
      rw [hm0, hfx] at hs
      cases hs
  · have hfs : (fillNeed fP subNed x w.store).isSome = true := by rw [fillNeed_isSome]; exact hfx
    cases hm0 : fillNeed fP subNed x w.store with
    | none => rw [hm0] at hfs; cases hfs
    | some m0 =>
    have hsome := fills_ridersS_isSome s0.g.bo rs m0 hH
    cases hm1 : fills m0 (ridersS s0.g.bo rs) with
    | none => rw [hm1] at hsome; cases hsome
    | some m1 =>
    have hS1 : fills w.store (⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s0.g.bo rs) = some m1 := by
      rw [fills_cons, fillReq_nolook, hm0, Option.bind_some]
      exact hm1
    obtain ⟨vals, hsp, hrd0⟩ := fill_split fP subNed x w.store m0 hnl hnd hm0
    have noR : ∀ q ∈ ridersS s0.g.bo rs, ∀ r ∈ flattenNeed subNed, r ∉ flattenNeed q.sur.ned := by
      intro q hq r hr hin
      simp only [ridersS, List.mem_map] at hq
      obtain ⟨rd, hrd, rfl⟩ := hq
      exact (List.pairwise_cons.1 hRA).1 rd hrd r (by rw [lazyRegs_ofSure]; exact hr)
        (mem_lazyRegs.2 (Or.inl hin))
    have hrd : (flattenNeed subNed).mapM (fun r => read r m1) = some vals := by
      rw [← hrd0]
      exact mapM_congr_mem (fun r hr => read_congr (fills_get _ _ _ hm1 r (fun q hq => noR q hq r hr)))
    have hst := blockStep_tail w.O gul fin bl (flattenNeed subNed) s0.g.bo
      (⟨s0.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s0.g.bo rs)
      w.st w.st w.store m1 w.trace vals ton hfin hS1 hrd (hO vals hsp)
    rw [stepA, RunS_block w s0.g.bo _ _ hblk (hok.soft_none (Nat.le_refl _)), hf, hst]
    rfl

/-- The jump op of a direct call that passes the parts of the need: `%jmp`, or `%jmf` when the callee has a
ring. -/
theorem blockStep_jump (O : Oracle σ) (scry : Noun) (fin : Termin) (a : Bell) (v : List Nat) (o : Nat)
    (rqs : List Req) (st st' : σ) (regs m1 : Regs) (trace : Trace) (vs : List Noun) (ton : Tone)
    (hfin : fin = Termin.jmp a v ∨ ∃ n, fin = Termin.jmf a v n)
    (h : fills regs rqs = some m1) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a false vs trace scry = some (ton, st')) :
    blockStep O scry ⟨[], [], fin⟩ rqs st regs trace ⟨[], o⟩ = some (.inl (ton, st')) := by
  exact blockStep_tail O scry fin a v o rqs st st' regs m1 trace vs ton (.parts hfin) h hv hO

theorem jump_blk {s0 : GenSf TM} (bl : Bell) (fin : Termin) (subNed : Need)
    (hfin : fin = Termin.jmp bl (flattenNeed subNed) ∨ ∃ n, fin = Termin.jmf bl (flattenNeed subNed) n)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none) :
    HoonMap.get (unpM (emitS s0 ⟨[], [], fin⟩).g) s0.g.bo = some ⟨[], [], fin⟩ := by
  exact tail_blk bl fin subNed (.parts hfin) hsc

theorem jumpOpR_cases (b : Bell) (rin : Option Ring) (subV : List Nat) :
    jumpOpR b rin none subV = Termin.jmp b subV ∨ ∃ n, jumpOpR b rin none subV = Termin.jmf b subV n := by
  cases rin with
  | none => exact Or.inl rfl
  | some u => exact Or.inr ⟨_, rfl⟩

set_option maxHeartbeats 3200000 in
/-- **The direct call that is not soft, toward `%done`, `mono` `|`** (the model `callLS` at no memo key and
`sof` false; Hoon lines 4139 to 4145): the tail call.  The registers of the need of the call, the block that
is the jump op alone, then the ending shared by the paths of a direct call.  The oracle's answer to the jump is
the outcome.  The riders of a run toward `%done` have their parts (`DoneRiders`), so the block is entered
unless the product of the subject part lacks a part of the callee's need: then `sof` false is (SURE), and the
callee crashes as the block does. -/
theorem tail_done {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOKA project ans gul env code b ka p q md bNed)
    {subNed : Need} {M : Nat} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) {fin : Termin}
    (hfin : TailOp b fin (flattenNeed subNed) md)
    (h : callEnd env rp rq p q subNed region sa.g.bo (emitS (rew sa M) ⟨[], [], fin⟩) = some (nex,sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) :
    (EnvIf Ev env.need) sb ∧ Post sa sb CGoalL.done region nex ∧
      FlatEqOn project ans gul env code (Nomm.n2 p q (some (b, none, ka))) CGoalL.done sa sb nex ∧ Ents E sb nex.laz := by
  unfold callEnd at h
  obtain ⟨nexArg, s3'', hw, h⟩ := bind_some h
  have hns : (emitS (rew sa M) ⟨[], [], fin⟩).isSoft sa.g.bo =
      false := by
    show (HoonMap.get sa.soft sa.g.bo).isSome = false
    rw [hok.soft_none (Nat.le_refl _)]; rfl
  have hw2 : (if (emitS (rew sa M) ⟨[], [], fin⟩).isSoft sa.g.bo =
        true then softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 sa.g.bo⟩ : NextL LS) region
      else pure (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 sa.g.bo⟩ : NextL LS))
      (emitS (rew sa M) ⟨[], [], fin⟩) = some (nexArg, s3'') := hw
  rw [hns, ite_eq_right (by decide)] at hw2
  have hw' : some ((⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 sa.g.bo⟩ : NextL LS),
      emitS (rew sa M) ⟨[], [], fin⟩) = some (nexArg, s3'') := hw2
  cases hw'
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get (rew sa M).g.cond r = none := fun r hr' =>
    cond_none_of_ge hok (hreg r hr').1
  have hnl : ordNoLax (needToOrd subNed) = true := by rw [hord]; exact hcn.nolax
  have hlax : laxIn false subNed = true := by
    rw [laxIn_ord, hord]; exact laxInO_noLax bNed (hcn.nolax)
  have X := jump_ext hok hM _ b (flattenNeed subNed) (fun x hx => (hreg x hx).2) hfin region
  have hblk := tail_blk (s0 := rew sa M) b _ subNed hfin hsc
  obtain ⟨VT, hpb, PP, gb, RUN⟩ := direct_tail_core (gul := gul) env code PreOK.envIf hE rp rq p q hp hq region
    (s1 := sa) (fun o h => unpM_lt hok h) X (PreOK.envIf.same (s := sa) rfl hps) (thA := jmp0 sa.g.bo) rfl
    ⟨_, hblk, rfl⟩ (hok.soft_none (Nat.le_refl _)) (CelLab.emitS_new (rew sa M) opsCel_nil)
    (surP := ⟨subNed, HoonSet.empty⟩) (fun r hr' => hreg r hr') hnd (fun r hr' => hsc r hr')
    (fun r hr' => (NoDef.same (s := sa) (s' := rew sa M) (NoDef.of_ge hok (hreg r hr').1) rfl rfl rfl).emit _
      (by simp [Opt.blockDefs]))
    hnn hlax hnb h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)
    (fun h => absurd (show sa.g.bo < sa.g.bo from h) (Nat.lt_irrefl _))
    (fun _ _ => (Own.of_ge hok (Nat.le_refl _)).same rfl)
    (fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl) (fun hs => ChainN.ofSame hs rfl)
  refine ⟨hpb, PostN.toFlat CGoalL.done (PP Sure.bunt ⟨[], sa.g.bo⟩
    (Jmps.emitOf (sa := sa) (s := rew sa M) rfl rfl (Nat.le_refl _) _ (fun t ht => by
      simp [hfin.targets] at ht))
    (Defs.emitOf (sa := sa) (s := rew sa M) hok rfl rfl rfl _ (by simp [Opt.blockDefs]))
    (fun h => absurd (show sa.g.bo < sa.g.bo from h) (Nat.lt_irrefl _))
    (EJ.emitOf (sa := sa) (s := rew sa M) (StOK_rew hok hM) rfl rfl _ (fun t ht => by
      simp [hfin.targets] at ht))
    (fun _ => (NoJmp.of_ge hok (Nat.le_refl _)).emitOf (s := rew sa M) rfl rfl _ (fun ht => by
      simp [hfin.targets] at ht))
    (fun hs => BornP.same hs (by rfl) _)
    (FamX.ofEmit (sa := sa) (s := rew sa M) hok (StOK_rew hok hM) rfl (fun _ => rfl) rfl hM _
      (fun x hx => by
        have hx' : x ∈ flattenNeed subNed := by
          simpa [hfin.regs] using hx
        exact Or.inl (hreg x hx').1)
      (fun x hx => by cases hx) (fun x hx => Or.inl (hreg x hx).1))
    (Names.ofEmit (sa := sa) (s := rew sa M) hok (StOK_rew hok hM) rfl (fun _ => rfl) rfl
      (Nat.le_refl _) _
      (fun x hx => by
        have hx' : x ∈ flattenNeed subNed := by
          simpa [hfin.regs] using hx
        exact Or.inl (hreg x hx').1)) (fun _ hok' hG' => (GoalN.no_fake hok' hG' rfl).elim))
    -- the flat view: the block of the jump op alone, from no head (`VwF.finBlock`), then the view of the tail
    (fun hT => by
      have V3 := VT hT
      have L : Total.VwHG sa (emitS (rew sa M) ⟨[], [], fin⟩)
          (Total.flatHeads (CGoalL.done : CGoalL LS)) [] sa.g.bo (flattenNeed subNed) :=
        Total.VwF.toHG (Total.VwF.finBlock (s1 := sa) (s0 := rew sa M) (surN := ⟨subNed, HoonSet.empty⟩)
          rfl rfl rfl rfl rfl hok0
          (fun t ht => by simp [hfin.targets] at ht)
          (fun j hj => by simp [hfin.jmps] at hj)
          (fun x hx => by
            have hx' : x ∈ flattenNeed subNed := by
              simpa [hfin.regs] using hx
            rw [unproxy_fix (hsc x hx')]
            exact hx')
          (fun t ht => by simp [hfin.targets] at ht))
      exact Total.VwHG.toF (L.then V3 (Nat.le_succ _) hM (fun q hq => by cases hq)
        (fun r hr => (hreg r (Total.mem_sideRegs_nil.1 hr)).1))), ?_, gb⟩
  -- (RUN)
  intro σ w argD subj rs fuel f hW hN hRA hD hO hF hR hS
  have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := hD rfl
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  have hcape := hF.directStrict hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct (ka := ka) env.cod p q b none
  have hsofc := hcn.sof
  have hW0 : WOld w (rew sa M) (rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hM, fun e he =>
      ⟨(hW.frames e he).1, fun r hr' =>
        ⟨Nat.lt_of_lt_of_le ((hW.frames e he).2 r hr').1 hM, ((hW.frames e he).2 r hr').2⟩⟩, by wold_good⟩
  have hN0 : NeedsOK (rew sa M) (rs.map (·.1)) := fun l hl =>
    ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  have hRAj : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) :=
    (new_rider_old hM hreg w rs (A 0) whole hW hN hRA).2.2
  have hrq : ∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (ofSure ⟨subNed, HoonSet.empty⟩) vp = true := fun vp hpv => by
    rcases hsofc with hsd | ⟨_, _, hhq⟩
    · have h1 := hsd argD _ _ vp (nommA_prod hO hpv).choose_spec (hcape _ _ vp (nommA_prod hO hpv).choose_spec)
      rw [← hord, ← fits_ord] at h1
      exact ridesOn_parts env.cod q _ vp (hasParts_fits subNed vp h1)
    · simp [ridesOn, hhq]
  obtain ⟨fP, hE1⟩ := RUN w argD rs n f hW hN hRA hO.pred hFp hFq hfol
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr'))
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr'))
    hrq (tbind_isSome2 _ _ _ hS)
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) with
      | some (Tone.zero u) => KS (gul := gul) w sa CGoalL.done u whole rs
      | r => r)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | two x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
          some (Tone.two x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace vp b).isSome = true := hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hS2; cases hS2
      | some tq =>
        rw [hqv] at hE1 hS2
        cases tq with
        | one x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | two x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | zero g =>
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) = some r := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w (emitS (rew sa M) ⟨[], [], fin⟩)
                  (jmp0 sa.g.bo) (riders sa.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs))) := hE1
            rw [e2', hE1']
            have hbfit := hfit _ w.trace vp (nommA_prod hO hpv).choose_spec
            obtain ⟨hcr, hgo⟩ := jump_block (gul := gul) hok0 b _ subNed hfin hnl hnd hsc w vp fP rs hW0 hN0 hRAj hH
            cases hfx : fits subNed vp with
            | false =>
              have hcr' : RunS (gul := gul) w (emitS (rew sa M) ⟨[], [], fin⟩)
                  (jmp0 sa.g.bo) (riders sa.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)) =
                    some (Tone.two w.trace) := hcr hfx
              rw [hcr']
              rcases hsofc with hsd | ⟨hns', _, _⟩
              · have h1 := hsd argD _ _ vp (nommA_prod hO hpv).choose_spec (hcape _ _ vp (nommA_prod hO hpv).choose_spec)
                rw [← hord, ← fits_ord, hfx] at h1
                cases h1
              · have h1 : hasPartsOrd bNed vp = false := by rw [← hord, ← fits_ord]; exact hfx
                rw [hcn.sure hns' ⟨vp,h1⟩ w.O _ _ hO n nb hnb vp hbfit h1 w.trace r hcv]
            | true =>
              obtain ⟨m1, hm1⟩ : ∃ m1, fillNeed whole subNed vp HoonMap.empty = some m1 := by
                have := fillNeed_isSome whole subNed vp HoonMap.empty
                rw [hfx] at this
                cases hf : fillNeed whole subNed vp HoonMap.empty with
                | none => rw [hf] at this; cases this
                | some m1 => exact ⟨m1, rfl⟩
              obtain ⟨vals, hvals, _⟩ := fill_split whole subNed vp HoonMap.empty m1 hnl hnd hm1
              have hvals' : split bNed vp = some vals := by
                rw [← hord]; exact hvals
              obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
                (hcn.oracle w.O n hO w.st nb vp vals w.trace r hnb hbfit hvals' hcv (by wold_good))
              have hgo' : RunS (gul := gul) w (emitS (rew sa M) ⟨[], [], fin⟩)
                  (jmp0 sa.g.bo) (riders sa.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs)) = some ton :=
                hgo hfx ton (fun vals' hv' => by rw [hvals] at hv'; cases hv'; exact hcall)
              rw [hgo']
              rcases blur_cases hbl with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
              · rfl
              · rfl
              · exact hbl

theorem two_callS_done {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    (h : callLS env rp rq p q (some (b, none, ka)) CGoalL.done region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) :
    (EnvIf Ev env.need) sb ∧ Post sa sb CGoalL.done region nex ∧
      FlatEqOn project ans gul env code (Nomm.n2 p q (some (b, none, ka))) CGoalL.done sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hbn, hsof, Bool.false_eq_true, ite_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  obtain ⟨o', s3', he, hcb⟩ := bind_some hcb
  cases (emit_eq (rew sa M) _ hok.nodrop).symm.trans he
  have hcb' : some (sa.g.bo, emitS (rew sa M) ⟨[], [], jumpOpR b (env.ring b) none (flattenNeed subNed)⟩) =
      some (callBlock, s3) := hcb
  cases hcb'
  exact tail_done env snd code hc hen hE rp rq p q b hp hq (CallNeedOKA.ofNeed hen hbn hsof)
    hM hnd hreg hord hnn hnb (.parts (jumpOpR_cases b (env.ring b) _)) h hps hok

/-! ## 10. The law -/

/-- **The law of the direct call that is not soft, without a memo key, `mono` `|`** (`[%2 p q ~ b ~ a]` when
`sof` of the case `%2` is false), whatever soft calls are open, in every class of needs given entry by entry: from
the laws of `p` and `q`, `CodeOK` and `EnvOK`.  Toward a goal with a need the call is dropped when the callee
is pure and the need asks nothing (`two_dropS`), and made otherwise (`two_callS`); toward `%pick` it is made
(`two_callS_pick`); toward `%done` it is the tail call (`two_callS_done`). -/
theorem law_two_direct (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (p q : Nomm) (b : Bell)
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd p) env code p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd q) env code q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd (Nomm.n2 p q (some (b, none, ka)))) env code
      (Nomm.n2 p q (some (b, none, ka))) := by
  have e : (runLCS2 env snd (Nomm.n2 p q (some (b, none, ka))) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (runLCS2 env snd p) (runLCS2 env snd q) p q (some (b, none, ka)) := by
    funext goal region
    rw [runLCS2]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · cases goal with
    | next laz th => exact hflat.elim
    | done => exact two_callS_done (gul := gul) env snd code hc hen hE _ _ p q b hp.next hq.next hbn hsof hr hps hok
    | pick z o =>
      exact two_callS_pick (gul := gul) env snd code hc hen hE _ _ p q b hp.next hq.next hbn hsof hr hps hok hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b none hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_callS (gul := gul) env snd code hc hen hE _ _ p q b hp.next hq.next hbn hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

/-! ## 11. The call with a memo key that is an atom

The need of the call is the callee's need (`b-ned`, Hoon lines 4087 to 4091: only a cell key takes the subject
whole), the op is `%cam` on the registers of that need, and the call is never a tail call: toward `%done` the
block of the call hops to the block of `+simple-next`, which returns.  The run does with `%cam` what it does
with `%cal`: the memo cache is the oracle's. -/

/-- **The direct call with an atom memo key that is not soft, toward a goal with a need, `mono` `|`** (the
model `callLS`, when the call is not dropped and `sof` is false). -/
theorem two_camS {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (a : Nat)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    (hdrop : (env.pure b && noneEquivalentL laz) = false)
    (h : callLS env rp rq p q (some (b, some (Noun.atom a), ka)) (CGoalL.next laz th) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalN sa laz th) (hkeys : KeysOK laz) (hg : Ents E sa laz)
    (hnormA : NormA laz) (hnormB : NormB laz) :
    (EnvIf Ev env.need) sb ∧ PostN sa sb laz th region nex ∧
      NextEqOn project ans gul env code (Nomm.n2 p q (some (b, some (Noun.atom a), ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hdrop, hbn, memoNeed, hsof, Bool.false_eq_true, ite_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  unfold keyBlockS at hcb
  exact call_next (gul := gul) env snd code hc hen hE rp rq p q b _ hp hq (CallNeedOKA.ofNeed hen hbn hsof) hM hnd hreg hord
    hnn hnb
    (fun pro => Pole.cam b (flattenNeed subNed) pro (Noun.atom a)) (fun _ => Or.inr (Or.inr ⟨_, rfl⟩))
    hcb h hps hok hG hkeys hg hnormA hnormB

/-- **The direct call with an atom memo key that is not soft, toward a goal without a need, `mono` `|`.** -/
theorem two_camS_flat {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (a : Nat)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {goal : CGoalL LS} (hflat : Flat goal) {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    (h : callLS env rp rq p q (some (b, some (Noun.atom a), ka)) goal region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb goal region nex ∧
      FlatEqOn project ans gul env code (Nomm.n2 p q (some (b, some (Noun.atom a), ka))) goal sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  cases goal with
  | next laz th => exact hflat.elim
  | done =>
    simp only [hbn, memoNeed, hsof, Bool.false_eq_true, ite_false] at h
    obtain ⟨subNed, s0, ha, h⟩ := bind_some h
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
    obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
    unfold keyBlockS at hcb
    exact call_flat (gul := gul) env snd code hc hen hE rp rq p q b _ hp hq (goal := CGoalL.done) trivial
      (CallNeedOKA.ofNeed hen hbn hsof) hM hnd hreg hord hnn hnb (fun pro => Pole.cam b (flattenNeed subNed) pro (Noun.atom a))
      (fun _ => Or.inr (Or.inr ⟨_, rfl⟩)) hcb h hps hok hG hst
  | pick z o =>
    simp only [hbn, memoNeed, hsof, Bool.false_eq_true, ite_false] at h
    obtain ⟨subNed, s0, ha, h⟩ := bind_some h
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
    obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
    unfold keyBlockS at hcb
    exact call_flat (gul := gul) env snd code hc hen hE rp rq p q b _ hp hq (goal := CGoalL.pick z o) trivial
      (CallNeedOKA.ofNeed hen hbn hsof) hM hnd hreg hord hnn hnb (fun pro => Pole.cam b (flattenNeed subNed) pro (Noun.atom a))
      (fun _ => Or.inr (Or.inr ⟨_, rfl⟩)) hcb h hps hok hG hst

/-- **The law of the direct call `[%2 p q ~ b ~ k]` with a memo key `k` that is an atom, `mono` `|`, when the
call is not soft** (`sof` of Hoon line 4106 is false), whatever soft calls are open, in every class of needs
given entry by entry: from the laws of `p` and `q`, `CodeOK` and `EnvOK`.  Toward a goal with a need the call
is dropped when the callee is pure and the need asks nothing (`two_dropS`); otherwise it is made by `%cam`,
toward every goal.  What the memo cache does is the oracle's business: the run does with `%cam` what it does
with `%cal`. -/
theorem law_two_cam (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (p q : Nomm) (b : Bell) (a : Nat)
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = false)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd p) env code p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd q) env code q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd (Nomm.n2 p q (some (b, some (Noun.atom a), ka)))) env code
      (Nomm.n2 p q (some (b, some (Noun.atom a), ka))) := by
  have e : (runLCS2 env snd (Nomm.n2 p q (some (b, some (Noun.atom a), ka))) :
        CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (runLCS2 env snd p) (runLCS2 env snd q) p q (some (b, some (Noun.atom a), ka)) := by
    funext goal region
    rw [runLCS2]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · exact two_camS_flat (gul := gul) env snd code hc hen hE _ _ p q b a hp.next hq.next hflat hbn hsof hr hps hok hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b _ hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_camS (gul := gul) env snd code hc hen hE _ _ p q b a hp.next hq.next hbn hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

/-! ## 12. The call with a memo key that is a cell: persistent memoization

The need of the call is `this` (`b-ned`, Hoon lines 4088 to 4090: "persistent memoization: always %csm"): one
register holds the subject whole, the op is `%csm` on it, and it calls the SUBJECT VERSION of the callee.  What
that version answers is the clause (ORACLE-S) of the oracle (the field `subj`).  No noun lacks a part of `this`, so (SURE) is not
used, and the callee's need in `env` is not read at all. -/

/-- A need whose order is `this` is one register. -/
theorem need_of_ord_this {l : Need} (h : needToOrd l = NeedOrd.this) : ∃ r, l = Need.this r := by
  cases l with
  | this r => exact ⟨r, rfl⟩
  | none => cases h
  | pair a c => cases h
  | both r a c => cases h
  | lax g r a c => cases h

/-- **The direct call with a cell memo key that is not soft, toward a goal with a need, `mono` `|`** (the model
`callLS`, when the call is not dropped and `sof` is false of the need `this`). -/
theorem two_csmS {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (kh kt : Noun)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    (hsof : env.sof ka p q b NeedOrd.this = false)
    (hdrop : (env.pure b && noneEquivalentL laz) = false)
    (h : callLS env rp rq p q (some (b, some (Noun.cell kh kt), ka)) (CGoalL.next laz th) region sa =
      some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalN sa laz th) (hkeys : KeysOK laz) (hg : Ents E sa laz)
    (hnormA : NormA laz) (hnormB : NormB laz) :
    (EnvIf Ev env.need) sb ∧ PostN sa sb laz th region nex ∧
      NextEqOn project ans gul env code (Nomm.n2 p q (some (b, some (Noun.cell kh kt), ka))) laz th sa sb nex ∧
      Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hdrop, memoNeed, hsof, Bool.false_eq_true, ite_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨r, rfl⟩ := need_of_ord_this hord
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  unfold keyBlockS at hcb
  exact call_next (gul := gul) env snd code hc hen hE rp rq p q b _ hp hq (CallNeedOKA.whole hen hsof) hM hnd hreg hord
    hnn hnb (fun pro => Pole.csm b r pro (Noun.cell kh kt)) (fun _ => ⟨r, rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩)
    hcb h hps hok hG hkeys hg hnormA hnormB

/-- **The direct call with a cell memo key that is not soft, toward a goal without a need, `mono` `|`.** -/
theorem two_csmS_flat {Dom : Type} {project : Dom → Noun} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (kh kt : Noun)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rp env code p) (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) rq env code q)
    {goal : CGoalL LS} (hflat : Flat goal) {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    (hsof : env.sof ka p q b NeedOrd.this = false)
    (h : callLS env rp rq p q (some (b, some (Noun.cell kh kt), ka)) goal region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb goal region nex ∧
      FlatEqOn project ans gul env code (Nomm.n2 p q (some (b, some (Noun.cell kh kt), ka))) goal sa sb nex ∧
      Ents E sb nex.laz := by
  unfold callLS at h
  cases goal with
  | next laz th => exact hflat.elim
  | done =>
    simp only [memoNeed, hsof, Bool.false_eq_true, ite_false] at h
    obtain ⟨subNed, s0, ha, h⟩ := bind_some h
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
    obtain ⟨r, rfl⟩ := need_of_ord_this hord
    obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
    unfold keyBlockS at hcb
    exact call_flat (gul := gul) env snd code hc hen hE rp rq p q b _ hp hq (goal := CGoalL.done) trivial
      (CallNeedOKA.whole hen hsof) hM hnd hreg hord hnn hnb (fun pro => Pole.csm b r pro (Noun.cell kh kt))
      (fun _ => ⟨r, rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩) hcb h hps hok hG hst
  | pick z o =>
    simp only [memoNeed, hsof, Bool.false_eq_true, ite_false] at h
    obtain ⟨subNed, s0, ha, h⟩ := bind_some h
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
    obtain ⟨r, rfl⟩ := need_of_ord_this hord
    obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
    unfold keyBlockS at hcb
    exact call_flat (gul := gul) env snd code hc hen hE rp rq p q b _ hp hq (goal := CGoalL.pick z o) trivial
      (CallNeedOKA.whole hen hsof) hM hnd hreg hord hnn hnb (fun pro => Pole.csm b r pro (Noun.cell kh kt))
      (fun _ => ⟨r, rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩) hcb h hps hok hG hst

/-- **The law of the direct call `[%2 p q ~ b ~ k]` with a memo key `k` that is a cell, `mono` `|`, when the
call is not soft** (`sof` of Hoon line 4106 is false of the need `this`), whatever soft calls are open, in every
class of needs given entry by entry: from the laws of `p` and `q`, `CodeOK` and `EnvOK`.  The callee's need in
`env` is not read: the call hands the subject whole to the subject version of the callee, by `%csm`.  Dropped
as any other call when the callee is pure and the product is not used. -/
theorem law_two_csm (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (p q : Nomm) (b : Bell)
    (kh kt : Noun) (hsof : env.sof ka p q b NeedOrd.this = false)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd p) env code p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd q) env code q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd (Nomm.n2 p q (some (b, some (Noun.cell kh kt), ka)))) env code
      (Nomm.n2 p q (some (b, some (Noun.cell kh kt), ka))) := by
  have e : (runLCS2 env snd (Nomm.n2 p q (some (b, some (Noun.cell kh kt), ka))) :
        CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (runLCS2 env snd p) (runLCS2 env snd q) p q (some (b, some (Noun.cell kh kt), ka)) := by
    funext goal region
    rw [runLCS2]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · exact two_csmS_flat (gul := gul) env snd code hc hen hE _ _ p q b kh kt hp.next hq.next hflat hsof hr hps hok hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b _ hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_csmS (gul := gul) env snd code hc hen hE _ _ p q b kh kt hp.next hq.next hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

end Formalization.SkaModel.RunSpec
