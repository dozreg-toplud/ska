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

end Formalization.SkaModel.RunSpec
