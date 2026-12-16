import lemmas.RunS.RunPairN
import lemmas.RunS.RunInto
import lemmas.RunS.RunCons
import lemmas.RunS.RunSeven
import lemmas.RunS.RunHintCore
import lemmas.RunS.RunMeanSoft

/-! # (RUN) for the cons `[p q]` toward `[%next laz th]`, for a need with no entry at a soft label

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 7.4.  Hoon lines 3917 to 3929:

```
=^  [hed=lazy tel=lazy o=@uvar]  gen  (split nex)
=^  nex-h  gen  (past [hed ~ o] q.nomm region)
=^  nex-2  gen  $(nomm q.nomm, goal [%next tel then.nex-h])
=^  nex-2  gen  (past nex-2 p.nomm region)
=^  nex-1  gen  $(nomm p.nomm, goal [%next laz.nex-h then.nex-2])
(copy nex-1 laz.nex-2)
```

1. `spl_splits`, `SplitL.noPNN`, `split_tidy`: the halves that `+split` makes of a tidy need are tidy (no pair
   of two `%none`s, each block once, no pair in a `%lax` part).
2. `PostN.ofFront`: `+split` with one of its halves is what a call toward the goal hands back (`PostN`), so the
   steps after it compose by `PostN.then`.
3. `cons_next`: the law, from the laws of `p` and `q`, in a class of needs with no entry at a soft label.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The halves of a tidy need are tidy -/

theorem MustL.noPNN {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hn : NoPNN h) : NoPNN nh := by
  cases M with
  | both _ h t => exact hn
  | this _ => exact hn
  | pair p q _ hw => exact hn.2
  | none _ hw => trivial
  | lax g r h t _ hw => trivial

theorem SplitL.noPNN {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hn : NoPNN ned) : NoPNN nh ∧ NoPNN nt := by
  cases S with
  | pair _ _ => exact hn.2
  | none => exact ⟨trivial, trivial⟩
  | this r h t hh ht hne => exact ⟨trivial, trivial⟩
  | both r mh mt hne => exact ⟨mh.noPNN hn.1, mt.noPNN hn.2⟩
  | lax g r h t => exact hn

/-- Every split of a list of splits is a `SplitL`. -/
theorem spl_splits : ∀ (T : List Spt) {s : GenSf TM} {g' : Gen TM}, Spl s.g g' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Spt.regs).Nodup → (∀ x ∈ T.flatMap Spt.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Spt.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none) →
    ∀ t ∈ T, ∃ N K, SplitL N t.sur.ned t.sh.ned t.st.ned K
  | [], _, _, _, _, _, _, _, _, _ => fun t ht => by cases ht
  | t :: T, s, g', M, hok, hlax, hnd, hlt, hnc, hT => by
    cases M with
    | @cons _ gb _ _ _ step rest =>
    have hnd' : (t.regs ++ T.flatMap Spt.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Spt.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    obtain ⟨K, S, hl, P, hok1, hndn, hregn, hunp1, hrun1⟩ := split_step hok step (hlax t (by simp)) nd1 hlt1
      (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx))
      (hT t (by simp)).1 (hT t (by simp)).2
    have hre1 := P.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    have IH := spl_splits T (s := ⟨gb, s.soft, s.sofp⟩) rest hok1
      (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
      (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
      (fun x hx => by
        show HoonMap.get gb.cond x = none
        rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht'))
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact ⟨_, K, S⟩
    · exact IH t' ht'

/-- **The halves that `+split` makes of a tidy need are tidy**: no pair of two `%none`s, each block once, no
pair in a `%lax` part. -/
theorem split_tidy {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hN : NoSoftEnt s nex.laz) (hlax : laxOK nex.laz = true) (hnorm : NormA nex.laz) (hkeys : KeysOK nex.laz) :
    (NormA hed ∧ KeysOK hed ∧ laxOK hed = true) ∧ (NormA tel ∧ KeysOK tel ∧ laxOK tel = true) := by
  obtain ⟨rfl, i1, i2, T, M, k1, k2, k3⟩ := splitLS_spl h hok hN
  obtain ⟨g', so, sp⟩ := s'
  have i1' : so = s.soft := i1
  have i2' : sp = s.sofp := i2
  subst i1' i2'
  have M' : Spl (hopS s nex.th).g g' (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T) := M
  clear M h
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTr : (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap Spt.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTo : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt),
      HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, heo, _⟩ := hTk t ht
      have hno : HoonMap.get s.sofp t.o = none := by rw [← heo]; exact hN e he
      refine ⟨hno, ?_⟩
      rcases G.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) with ⟨_, hs⟩ | hs
      · rw [← heo]; exact hs
      · have hs' : (HoonMap.get s.sofp e.o).isSome = true := hs
        rw [heo, hno] at hs'; cases hs'
  have hlaxT : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt), laxIn false t.sur.ned = true := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact lx0
    · obtain ⟨e, he, _, hes⟩ := hTk t ht
      rw [← hes]; exact lxe e he
  have hndT : ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap Spt.regs).Nodup := by
    rw [hTr]; exact G.nodup
  have SS := spl_splits _ (s := hopS s nex.th) M' hok1 hlaxT hndT
    (fun x hx => G.regs x (by rw [← hTr]; exact hx)) (fun x hx => G.ncond x (by rw [← hTr]; exact hx)) hTo
  -- the facts of each split
  have hpn : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt),
      (NoPNN t.sh.ned ∧ NoPNN t.st.ned) ∧ laxIn false t.sh.ned = true ∧ laxIn false t.st.ned = true := by
    intro t ht
    obtain ⟨N, K, S⟩ := SS t ht
    refine ⟨S.noPNN ?_, S.laxH (hlaxT t ht)⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hnorm.1
    · obtain ⟨e, he, _, hes⟩ := hTk t ht
      rw [← hes]
      exact hnorm.2 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
  have hkT : (T.map (fun t => t.o)).Nodup := by
    have e : T.map (fun t => t.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    rw [e]; exact hkeys
  -- one half, given its keys
  have half : ∀ (X : Lazy LS) (pick : Spt → Sure LS),
      entKeys X.ents = (T.filter fun t => !sureEmpty (pick t)).map (fun t => (t.o, pick t)) →
      (∀ t ∈ T, NoPNN (pick t).ned ∧ laxIn false (pick t).ned = true) → NoPNN X.sure.ned →
      laxIn false X.sure.ned = true → NormA X ∧ KeysOK X ∧ laxOK X = true := by
    intro X pick hk hp h0 l0
    have hmem : ∀ e ∈ X.ents, ∃ t ∈ T, e.sure = pick t := fun e he => by
      have hm : (e.o, e.sure) ∈ entKeys X.ents := List.mem_map.2 ⟨e, he, rfl⟩
      rw [hk] at hm
      obtain ⟨t, ht, hte⟩ := List.mem_map.1 hm
      exact ⟨t, (List.mem_filter.1 ht).1, (congrArg Prod.snd hte).symm⟩
    refine ⟨⟨h0, fun q hq => ?_⟩, ?_, laxOK_iff.2 ⟨l0, fun e he => ?_⟩⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      obtain ⟨t, ht, hes⟩ := hmem e he
      show NoPNN e.sure.ned
      rw [hes]; exact (hp t ht).1
    · have e : (entries (A 0) X whole).map (·.o) = (T.filter fun t => !sureEmpty (pick t)).map (fun t => t.o) := by
        rw [entries_keys, hk, List.map_map, List.map_map]; rfl
      show ((entries (A 0) X whole).map (·.o)).Nodup
      rw [e]
      exact hkT.sublist (List.filter_sublist.map _)
    · obtain ⟨t, ht, hes⟩ := hmem e he
      rw [hes]; exact (hp t ht).2
  have h0 := hpn ⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ List.mem_cons_self
  exact ⟨half hed (fun t => t.sh) k2
      (fun t ht => ⟨(hpn t (List.mem_cons_of_mem _ ht)).1.1, (hpn t (List.mem_cons_of_mem _ ht)).2.1⟩) h0.1.1 h0.2.1,
    half tel (fun t => t.st) k3
      (fun t ht => ⟨(hpn t (List.mem_cons_of_mem _ ht)).1.2, (hpn t (List.mem_cons_of_mem _ ht)).2.2⟩) h0.1.2 h0.2.2⟩

/-! ## 2. `+split` with one of its halves, as what a call hands back -/

/-- An entry at a block that is no soft label is at that block after a call, and is no soft label there. -/
theorem EntAt.keepN {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (hok : StOK s) (P : PostN s s' laz th region nex) {o : Nat} (h : EntAt s o)
    (hn : HoonMap.get s.sofp o = none) : EntAt s' o ∧ HoonMap.get s'.sofp o = none := by
  have ho := h.lt hok
  rcases h with ⟨hb, hs⟩ | hl
  · cases hbb : HoonMap.get (unpM s.g) o with
    | none => rw [hbb] at hb; cases hb
    | some b =>
      obtain ⟨b', hb', _⟩ := P.keep o b hbb
      exact ⟨Or.inl ⟨by rw [hb']; rfl, P.soft_keys o ho hs⟩, P.ok.not_label (by rw [hb']; rfl)⟩
  · rw [hn] at hl; cases hl

/-- **A step that puts ops in front of the blocks of the entries of the goal's need and makes one new block `o`,
with a need `X` at the blocks of those entries on registers that are new or the goal's**, hands back `X` at `o`
as a call toward the goal does.  (`+split` and `+into` of a need with no entry at a soft label, with either of
the two needs they make.) -/
theorem PostN.ofFront {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (region : List Nat) {X : Lazy LS} {o : Nat}
    (hok : StOK s) (G : GoalN s laz th) (hN : NoSoftEnt s laz)
    (ok' : StOK s') (soft : s'.soft = s.soft) (sofp : s'.sofp = s.sofp) (o_eq : o = s.g.bo)
    (bo_eq : s'.g.bo = s.g.bo + 1) (re_le : s.g.re ≤ s'.g.re) (cond_eq : s'.g.cond = s.g.cond)
    (tags : s'.g.tags = s.g.tags)
    (frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par)
    (o_blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = [])
    (ent : ∀ q ∈ entries (A 0) X whole, ∃ e ∈ entries (A 0) laz whole, e.o = q.o)
    (regs : ∀ x ∈ lazyRegs X, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs laz))
    (nodup : (lazyRegs X).Nodup) (norm : NormA X) (keys : KeysOK X) (lax : laxOK X = true) :
    PostN s s' laz th region ⟨X, jmp0 o⟩ where
  ok := ok'
  bo_le := by omega
  re_le := re_le
  frame := fun x hx hne _ => frame x hx hne
  soft_keys := fun x _ h => by rw [soft]; exact h
  soft_old := fun x _ _ => by rw [soft]
  req_old := ReqOld.of_eq (fun x _ => by rw [soft])
  sofp_old := fun l _ _ => by rw [sofp]
  cond_old := fun k _ => by rw [cond_eq]
  keep := keep
  th_args := rfl
  th_new := Or.inl (by show s.g.bo ≤ o; omega)
  th_blk := o_blk
  ent := fun q hq => by
    obtain ⟨e, he, heo⟩ := ent q hq
    refine ⟨Or.inr ⟨e, he, heo⟩, ?_⟩
    have hn : HoonMap.get s.sofp e.o = none := hN.entries he
    rcases G.ent e he with ⟨hb, hs⟩ | hl
    · cases hbb : HoonMap.get (unpM s.g) e.o with
      | none => rw [hbb] at hb; cases hb
      | some b =>
        obtain ⟨b', hb', _⟩ := keep e.o b hbb
        exact Or.inl ⟨by rw [← heo, hb']; rfl, by rw [soft, ← heo]; exact hs⟩
    · rw [hn] at hl; cases hl
  th_soft := by
    show HoonMap.get s'.soft o = none
    rw [soft, o_eq]; exact hok.soft_none (Nat.le_refl _)
  regs := fun r hr => ⟨(regs r hr).2, (regs r hr).1⟩
  nodup := nodup
  ncond := fun r hr => by
    rw [cond_eq]
    rcases (regs r hr).2 with h | h
    · cases hc : HoonMap.get s.g.cond r with
      | none => rfl
      | some e => have := (hok.cond r e hc).1; omega
    · exact G.ncond r h
  cond := fun k e h => Or.inl (by rw [cond_eq] at h; exact h)
  tags := fun x _ => by rw [tags]
  ent_tag := fun q hq t ht => by
    obtain ⟨e, he, heo⟩ := ent q hq
    rw [tags, sofp, ← heo] at ht
    exact Or.inr ⟨e, he, ht⟩
  blk := fun x _ hb => by
    obtain ⟨q, hq, p, hp, _⟩ := hb
    obtain ⟨e, he, heo⟩ := ent q hq
    have hp' : HoonMap.get s'.sofp q.o = some p := hp
    rw [sofp, ← heo, hN.entries he] at hp'; cases hp'
  lax := lax
  norm := norm
  keys := keys
  lab_new := fun q hq p hp => by
    obtain ⟨e, he, heo⟩ := ent q hq
    rw [sofp, ← heo, hN.entries he] at hp; cases hp

/-! ## 3. The cons toward a goal with a need -/

set_option maxHeartbeats 3200000 in
/-- **The cons `[p q]` toward `[%next laz th]`** (Hoon lines 3917 to 3929), in a class of needs with no entry at
a soft label (`hNS`): `+split`, `+past`, `q` toward the tail, `+past`, `p` toward the head, `+copy`.  From the
laws of `p` and `q`. -/
theorem cons_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hNS : ∀ s q, pre s → StOK s → E s q → HoonMap.get s.sofp q.o = none)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (hq : RunLawNG (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s2 s3 s4 s5 s6 s7 : GenSf TM} (hok : StOK s1) (hp1 : pre s1)
    {laz : Lazy LS} {th : Jmp} (G : GoalN s1 laz th) (gE : Ents E s1 laz)
    (hst : StatPre s1 (CGoalL.next laz th) region)
    {hed tel : Lazy LS} {o : Nat} {nexh nexFol0 nexFol nexSub nex : NextL LS}
    (h1 : splitLS ⟨laz, th⟩ s1 = some ((hed, tel, o), s2))
    (h2 : liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region) s2 = some (nexh, s3))
    (h3 : rq (CGoalL.next tel nexh.th) region s3 = some (nexFol0, s4))
    (h4 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h5 : rp (CGoalL.next nexh.laz nexFol.th) region s5 = some (nexSub, s6))
    (h6 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7)) :
    pre s7 ∧ PostN s1 s7 laz th region nex ∧ RunEqN env code sup (Nomm.cons p q) laz th s1 s7 nex ∧
      Ents E s7 nex.laz := by
  have hN : NoSoftEnt s1 laz := fun e he =>
    hNS s1 ⟨e.o, e.sure, A 0, whole⟩ hp1 hok (gE _ (List.mem_map.2 ⟨e, he, rfl⟩))
  have hnorm : NormA laz := hst.norm laz (List.mem_singleton.2 rfl)
  have hkeys : KeysOK laz := hst.keys laz (List.mem_singleton.2 rfl)
  have hlax : laxOK laz = true := hst.lax laz (List.mem_singleton.2 rfl)
  have SP := split_law h1 hok G hN hlax
  obtain ⟨⟨nh, kh, lh⟩, ⟨nt, kt, lt⟩⟩ := split_tidy h1 hok G hN hlax hnorm hkeys
  obtain ⟨ndh, ndt, ndht⟩ := List.nodup_append.1 SP.nodup
  have eH : ∀ q ∈ entries (A 0) hed whole, ∃ e ∈ entries (A 0) laz whole, e.o = q.o :=
    fun q hq => SP.ent q (List.mem_append_left _ hq)
  have eT : ∀ q ∈ entries (A 0) tel whole, ∃ e ∈ entries (A 0) laz whole, e.o = q.o :=
    fun q hq => SP.ent q (List.mem_append_right _ hq)
  have Fh : PostN s1 s2 laz th region ⟨hed, jmp0 o⟩ :=
    PostN.ofFront region hok G hN SP.ok SP.soft SP.sofp SP.o_eq SP.bo_eq SP.re_le SP.cond_eq SP.tags SP.frame
      SP.keep SP.o_blk eH (fun x hx => SP.regs x (List.mem_append_left _ hx)) ndh nh kh lh
  have Ft : PostN s1 s2 laz th region ⟨tel, jmp0 o⟩ :=
    PostN.ofFront region hok G hN SP.ok SP.soft SP.sofp SP.o_eq SP.bo_eq SP.re_le SP.cond_eq SP.tags SP.frame
      SP.keep SP.o_blk eT (fun x hx => SP.regs x (List.mem_append_right _ hx)) ndt nt kt lt
  have hp2 : pre s2 := hpre.same SP.soft hp1
  have nsX : ∀ (X : Lazy LS), (∀ q ∈ entries (A 0) X whole, ∃ e ∈ entries (A 0) laz whole, e.o = q.o) →
      ∀ q ∈ entries (A 0) X whole, HoonMap.get s2.sofp q.o = none := fun X hX q hq => by
    obtain ⟨e, he, heo⟩ := hX q hq
    rw [SP.sofp, ← heo]; exact hN.entries he
  have gh2 : Ents E s2 hed := fun q hq => hE.blk _ _ (nsX hed eH q hq)
  -- the first `+past`
  have P0 : PostN s2 s2 hed (jmp0 o) region ⟨hed, jmp0 o⟩ :=
    PostN.same region SP.ok Fh.goalN
      ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact nh), fun l h => (by rw [List.mem_singleton.1 h]; exact kh),
        fun l h => (by rw [List.mem_singleton.1 h]; exact lh)⟩ rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨Pst, _, gh3, hrideh, e32, p32⟩ := past_thenN (env := env) (code := code) (sup := none)
    (nm := Nomm.n0 1) hE q SP.ok P0 (RunEqN.id env code s2 hed (jmp0 o)) gh2 h2
  have Fh3 : PostN s1 s3 laz th region nexh := Fh.then Pst
  have hp3 : pre s3 := hpre.same e32 hp2
  obtain ⟨Ft3, hrh⟩ : PostN s1 s3 laz th region ⟨tel, nexh.th⟩ ∧ lazyRegs nexh.laz = lazyRegs hed := by
    rcases pastL_cases _ _ _ _ _ _ _ SP.ok.nodrop h2 with ⟨rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩
    · exact ⟨Ft, rfl⟩
    · refine ⟨?_, lazyRegs_past s2 ⟨hed, jmp0 o⟩⟩
      have X : CallExt s2 (pastS s2 (jmp0 o) region) region :=
        { ok := Pst.ok
          bo_le := Pst.bo_le
          re_le := Pst.re_le
          frame := fun x hx => by rw [pastS_get, if_neg (by omega)]
          soft_old := fun _ _ => rfl
          sofp_old := fun _ _ => rfl
          cond_old := fun _ _ => rfl
          cond := fun _ _ h => Or.inl h
          tags := fun x hx => by rw [pastS_tags, if_neg (by omega)] }
      exact Ft.ext X (t := s2.g.bo) (Nat.le_refl _) Pst.th_blk Pst.th_soft
  have ns3 : ∀ (X : Lazy LS), (∀ q ∈ entries (A 0) X whole, ∃ e ∈ entries (A 0) laz whole, e.o = q.o) →
      ∀ q ∈ entries (A 0) X whole, HoonMap.get s3.sofp q.o = none := fun X hX q hq => by
    rw [p32]; exact nsX X hX q hq
  have gt3 : Ents E s3 tel := fun q hq => hE.blk _ _ (ns3 tel eT q hq)
  -- `q` toward the tail, and the second `+past`
  obtain ⟨hp4, Pq, EQ0, gQ0⟩ := hq tel nexh.th region s3 s4 nexFol0 h3 hp3 Fh3.ok Ft3.goalN gt3
    ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact nt), fun l h => (by rw [List.mem_singleton.1 h]; exact kt),
      fun l h => (by rw [List.mem_singleton.1 h]; exact lt)⟩
  obtain ⟨PQ3, EQ, gQ, hride, e54, _⟩ := past_thenN hE p Fh3.ok Pq EQ0 gQ0 h4
  have hp5 : pre s5 := hpre.same e54 hp4
  have PQ1 : PostN s1 s5 laz th region nexFol := Ft3.then PQ3
  have nh3 : ∀ q ∈ entries (A 0) nexh.laz whole, HoonMap.get s3.sofp q.o = none :=
    fun q hq => hNS s3 q hp3 Fh3.ok (gh3 q hq)
  have eh5 : ∀ q ∈ entries (A 0) nexh.laz whole, EntAt s5 q.o ∧ HoonMap.get s5.sofp q.o = none :=
    fun q hq => EntAt.keepN Fh3.ok PQ3 (Fh3.ent q hq).2 (nh3 q hq)
  have r35 := PQ3.re_le
  have dHT : ∀ x, x ∈ lazyRegs nexh.laz → x ∈ lazyRegs tel → False := fun x h1 h2 => by
    rw [hrh] at h1; exact ndht x h1 x h2 rfl
  -- `p` toward the head, and `+copy`
  obtain ⟨hp7, PP, gb, RUN⟩ := pair_tailN env code hpre hE hNS rp p hp region PQ1
    (fun r hr => ⟨(Fh3.regs r hr).1, by have := (Fh3.regs r hr).2; omega⟩)
    Fh3.nodup
    (fun r hr => by rw [PQ3.cond_old r (Fh3.regs r hr).2]; exact Fh3.ncond r hr)
    (fun r hr hr' => by
      rcases (PQ3.regs r hr').1 with h | h
      · have := (Fh3.regs r hr).2; omega
      · exact dHT r hr h)
    (fun x hx => ⟨(Fh3.ent x hx).1, (eh5 x hx).1⟩)
    (fun x hx t ht => Fh3.ent_tag x hx t
      (Or.inl (by rw [← PQ3.tags x.o ((Fh3.ent x hx).2.lt Fh3.ok)]; exact ht)))
    Fh3.norm Fh3.keys Fh3.lax (fun x hx => hE.blk _ _ (eh5 x hx).2) gQ hride hp5 h5 h6
  refine ⟨hp7, PP, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hNd hRA _ hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.cons
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
  have hn2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun a =>
        tbind (nommF libT (A 0) code n w.trace subj q) fun b => some (Tone.zero (C a b)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hNd hRA hO hFp
    (fun r hr => (ridesOn_cons env.cod p q r.1 r.2.1 (hR r hr)).1) hSp
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s1.g.re := fun l hl => (hNd l hl).1
  -- the world, the riders and the needs of the two halves, in a state after `s1`
  have wold : ∀ (s' : GenSf TM) (X Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      WOld w s' (X :: Y :: rs.map (·.1)) := fun s' X Y hb hr hX hY => by
    refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
    obtain ⟨hyo, hyr⟩ := hW.frames y hy
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨hx0, hxl⟩ := hyr x hx
    refine ⟨by omega, fun l hl => ?_⟩
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl | hl
    · rw [hl]; intro hm
      rcases hX x hm with h | h
      · omega
      · exact hxl laz List.mem_cons_self h
    · rw [hl]; intro hm
      rcases hY x hm with h | h
      · omega
      · exact hxl laz List.mem_cons_self h
    · exact hxl l (List.mem_cons_of_mem _ hl)
  have needs : ∀ (s' : GenSf TM) (Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs Y, x < s'.g.re) → (∀ y ∈ entries (A 0) Y whole, y.o < s'.g.bo) →
      NeedsOK s' (Y :: rs.map (·.1)) := fun s' Y hb hr hY hYe l hl => by
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl
    · rw [hl]; exact ⟨hY, hYe⟩
    · obtain ⟨hr', he⟩ := hNd l hl
      exact ⟨fun x hx => by have := hr' x hx; omega, fun y hy => by have := he y hy; omega⟩
  have apart : ∀ (X Y : Lazy LS) (vy : Noun) (fy : Form),
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      (∀ x ∈ lazyRegs X, x ∉ lazyRegs Y) → RidersApart ((X, A 0, whole) :: (Y, vy, fy) :: rs) :=
    fun X Y vy fy hX hY hXY =>
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact hXY x hx hx'
          · rcases hX x hx with h | h
            · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
            · exact (List.pairwise_cons.1 hRA).1 a ha x h hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases hY x hx with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.one x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) with
          | some (Tone.zero u) => KS w s1 (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | two x =>
      have e2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.two x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) with
          | some (Tone.zero u) => KS w s1 (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommF libT (A 0) code n w.trace subj q) fun b =>
          some (Tone.zero (C vp b))).isSome = true := hS
      have hSq := tbind_isSome _ _ hS2
      have hLA3 : LabApart s3 tel (ridersE ((nexh.laz, vp, fP) :: rs) ++ w.frames) := fun y hy hs => by
        rw [ns3 tel eT y hy] at hs; cases hs
      obtain ⟨fq, hE2⟩ := EQ w subj ((nexh.laz, vp, fP) :: rs) n fc
        (wold s3 tel nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1))
        (needs s3 nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Fh3.regs x hx).2)
          (fun y hy => (Fh3.ent y hy).2.lt Fh3.ok))
        (apart tel nexh.laz vp fP (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1)
          (fun x hx hx' => dHT x hx' hx))
        hLA3 hO hFq (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ridesOn_of_rides env.cod q nexh.laz vp hrideh
          · exact (ridesOn_cons env.cod p q r.1 r.2.1 (hR r hr)).2) hSq
      have hE2' : RunSpec.blur (RunNexS w s5 nexFol subj fc
            (riders nexFol.th.there ((nexh.laz, vp, fP) :: rs))) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
            | some (Tone.zero vq) => KS w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)
            | r => r) := hE2
      cases hqv : nommF libT (A 0) code n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE2'
        cases tq with
        | one x =>
          have e2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.one x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) with
              | some (Tone.zero u) => KS w s1 (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | two x =>
          have e2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.two x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) with
              | some (Tone.zero u) => KS w s1 (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | zero vq =>
          have e2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) =
              some (Tone.zero (C vp vq)) := by
            rw [hn2, hpv, hqv]; rfl
          -- the two halves at the block of `+split` are the need of the goal about the cell
          obtain ⟨bk, hbk, hpar⟩ := Fh3.th_blk
          have nlt : HoonMap.get s3.sofp nexh.th.there = none := Fh3.ok.not_label (by rw [hbk]; rfl)
          have z1 : labs s3 (about vq nexh.th.there tel fq) = [] :=
            labs_nil_of (fun y hy => by
              rcases List.mem_cons.1 hy with hy' | hy'
              · rw [hy']; exact nlt
              · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy'
                exact ns3 tel eT ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
          have z2 : labs s3 (about vp nexh.th.there nexh.laz fP) = [] :=
            labs_nil_of (fun y hy => by
              rcases List.mem_cons.1 hy with hy' | hy'
              · rw [hy']; exact nlt
              · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy'
                exact nh3 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
          have st1 : KS w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs) =
              RunNexS w s3 nexh vp fP (riders nexh.th.there ((tel, vq, fq) :: rs)) := by
            show RunS w s3 nexh.th (about vq nexh.th.there tel fq ++
                riders nexh.th.there ((nexh.laz, vp, fP) :: rs)) =
              RunS w s3 nexh.th (about vp nexh.th.there nexh.laz fP ++
                riders nexh.th.there ((tel, vq, fq) :: rs))
            rw [← riders_cons, ← riders_cons]
            refine RunS_reqEq w _ (riders_swap nexh.th.there tel vq fq nexh.laz vp fP rs
              (fun x hx hx' => dHT x hx' hx)) ?_
            simp only [riders_cons, labs_append, z1, z2, List.nil_append]
          have st2 := past_run (cod := env.cod) q SP.ok P0 h2 w vp fP ((tel, vq, fq) :: rs)
            (wold s2 hed tel Fh.bo_le Fh.re_le (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1))
            (needs s2 tel Fh.bo_le Fh.re_le (fun x hx => (Ft.regs x hx).2)
              (fun y hy => (Ft.ent y hy).2.lt SP.ok))
            (apart hed tel vq fq (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1)
              (fun x hx hx' => ndht x hx x hx' rfl))
          obtain ⟨f', st3⟩ := SP.run w vp vq fP fq rs hW hNd hRA
          have hfr : KS w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs) =
              KS w s1 (CGoalL.next laz th) (C vp vq) f' rs := by
            rw [st1, st2]
            show RunS w s2 (jmp0 o) (about vp o hed fP ++ riders o ((tel, vq, fq) :: rs)) =
              RunS w s1 th (about (C vp vq) th.there laz f' ++ riders th.there rs)
            rw [← riders_cons, ← riders_cons]
            exact st3
          refine ⟨f', ?_⟩
          show RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.cons p q) with
              | some (Tone.zero u) => KS w s1 (CGoalL.next laz th) u f' rs
              | r => r)
          rw [e2]
          refine (hE1.trans hE2').trans ?_
          show RunSpec.blur (KS w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)) =
            RunSpec.blur (KS w s1 (CGoalL.next laz th) (C vp vq) f' rs)
          rw [hfr]

end Formalization.SkaModel.RunSpec
