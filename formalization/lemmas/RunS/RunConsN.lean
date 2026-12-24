import lemmas.RunS.RunPairN
import lemmas.RunS.RunSplitSoft
import lemmas.RunS.RunIntoSoft
import lemmas.RunS.RunInto
import lemmas.RunS.RunCons
import lemmas.RunS.RunSeven
import lemmas.RunS.RunHintCore
import lemmas.RunS.RunMeanSoft
import lemmas.RunS.RunBondEnt
import lemmas.RunS.RunRecSplit
import lemmas.RunS.RunFamSplit
import lemmas.RunS.RunNamesSplit
import lemmas.RunS.RunOnceFront
import lemmas.RunS.RunVwSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for the cons `[p q]` toward `[%next laz th]`, for a need of the class (PIECE)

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
3. `PostN.ofFrontS`: the same for `split_runS` and `into_runS`, with entries at soft labels.
4. `cons_next`: the law, from the laws of `p` and `q`, in a class of needs with (PIECE) (`hEP`).  Since
   2026-12-16 (it was stated with no entry at a soft label, `hNS`): `+split` is `split_runS`, a piece of an
   entry at a soft label is in the class by `EntClass.part`, the head need after the run of `q` by
   `EntClass.grow` with `PostN.req_old`, and the two halves change places by `RunS_swapN`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. The halves of a tidy need are tidy -/

/-- Every split of a list of splits is a `SplitL`. -/
theorem spl_splits : ∀ (T : List Spt) {s : GenSf TM} {g' : Gen TM}, Spl s.g g' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Spt.regs).Nodup → (∀ x ∈ T.flatMap Spt.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Spt.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    ∀ t ∈ T, ∃ N K, SplitL N t.sur.ned t.sh.ned t.st.ned K
  | [], _, _, _, _, _, _, _, _, _, _ => fun t ht => by cases ht
  | t :: T, s, g', M, hok, hlax, hnd, hlt, hnc, hT, hPl => by
    cases M with
    | @cons _ gb _ _ _ step rest =>
    have hnd' : (t.regs ++ T.flatMap Spt.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Spt.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨K, S, hl, P, hok1, hndn, hregn, hunp1, hrun1⟩ := split_step (gul := A 0) hok step (hlax t (by simp)) nd1 hlt1
      (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx))
      (hT t (by simp)).1 (hT t (by simp)).2 (hPl t (by simp))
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
      (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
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
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · obtain ⟨e, he, heo, _⟩ := hTk t ht
        rw [← heo]
        exact ⟨(G.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o' c hc).2.1.symm, (G.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o' c hc).1.symm⟩)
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
    (nodup : (lazyRegs X).Nodup) (norm : NormA X) (normB : NormB X) (keys : KeysOK X) (lax : laxOK X = true)
    (hJ : Jmps s s' (fun t => t = th.there)) (hD : Defs s s' (fun x => x ∈ lazyRegs laz)) (hO : Once s' X)
    (hNJ : NoJmp s' o) (hEJ : EJ s.g.bo s s' (fun t => t = th.there))
    (hF : FamP s s' laz X)
    (hNm : Names s s' (fun x => x ∈ lazyRegs laz) (fun _ => False)) (hSh : BlkShape s → BlkShape s')
    (hK : CelKeep s s') (hPK : ParKeep s s') (hCG : CelG s' X (jmp0 o)) (hER : EntReg s laz X) :
    PostNH s s' laz th region ⟨X, jmp0 o⟩ where
  entReg := hER
  shape := hSh
  celKeep := hK
  parKeep := hPK
  celG := hCG
  names := hNm.wide (fun _ _ h => h) (fun _ _ h => h.elim)
  fam := hF
  edges := fun _ => hEJ
  born := fun hs => BornP.same hs soft _
  chain := fun hs => ChainN.ofSame hs soft
  defs := hD
  once := hO
  ok := ok'
  bo_le := by omega
  re_le := re_le
  frame := fun x hx _ hne _ => frame x hx hne
  th_lax := fun h _ => absurd h (by show ¬ o < s.g.bo; omega)
  jumps := hJ
  th_nojmp := fun _ => hNJ
  own := G.ownP hok (OwnAll.sameF soft (fun x c hc => frame x (hok.key_lt hc) (fun q hq e => by
      have := (G.ent q hq).soft_none hok
      rw [e, hc] at this; cases this)) sofp) (Or.inl (by show s.g.bo ≤ o; omega))
    (fun h => absurd h (by show ¬ o < s.g.bo; omega)) (fun q hq => Or.inr (ent q hq))
  soft_keys := fun x _ h => by rw [soft]; exact h
  soft_old := fun x _ _ => by rw [soft]
  req_old := ReqOld.of_eq (fun x _ => by rw [soft])
  sofp_old := fun l _ _ => by rw [sofp]
  cond_old := fun k _ => by rw [cond_eq]
  keep := keep
  vw := fun w => w.elim
  front := fun x b hx hb hne => front_of_eq (frame x hx hne) hb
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
  normB := normB
  keys := keys
  lab_new := fun q hq p hp => by
    obtain ⟨e, he, heo⟩ := ent q hq
    rw [sofp, ← heo, hN.entries he] at hp; cases hp

/-- **`PostN.ofFront` for a need with entries at soft labels**: the step puts ops in front of the blocks of the
entries of the goal's need and of the blocks of the bonds of their calls, and makes one new block `o`; an entry
of the need `X` is at the block of an entry of the goal's need that is no soft label, or at a new label of the
call of an entry at a soft label.  (`+split` and `+into` of a need of the class (PIECE), `split_runS` and
`into_runS`, with either of the two needs they make.) -/
theorem PostN.ofFrontS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (region : List Nat) {X : Lazy LS} {o : Nat}
    (hok : StOK s) (G : GoalN s laz th) (hLS : LabSub s s') (hbk : BK s s')
    (ok' : StOK s') (soft : s'.soft = s.soft) (o_eq : o = s.g.bo)
    (bo_lt : s.g.bo < s'.g.bo) (re_le : s.g.re ≤ s'.g.re) (cond_eq : s'.g.cond = s.g.cond)
    (tags : s'.g.tags = s.g.tags)
    (sofp_old : ∀ l, l < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ l) →
      HoonMap.get s'.sofp l = HoonMap.get s.sofp l)
    (frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → ¬ SoftBlk s laz x →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par)
    (front : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩)
    (o_blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = [])
    (ent : ∀ q ∈ entries (A 0) X whole, ∃ e ∈ entries (A 0) laz whole,
      (HoonMap.get s.sofp e.o = none ∧ q.o = e.o ∧ HoonMap.get s'.sofp q.o = none) ∨
      ∃ p p', HoonMap.get s.sofp e.o = some p ∧ s.g.bo < q.o ∧ q.o < s'.g.bo ∧
        HoonMap.get s'.sofp q.o = some p' ∧ p'.o = p.o)
    (regs : ∀ x ∈ lazyRegs X, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs laz))
    (nodup : (lazyRegs X).Nodup) (norm : NormA X) (normB : NormB X) (keys : KeysOK X) (lax : laxOK X = true)
    (hJ : Jmps s s' (fun t => t = th.there)) (hD : Defs s s' (fun x => x ∈ lazyRegs laz)) (hO : Once s' X)
    (hNJ : NoJmp s' o) (hEJ : EJ s.g.bo s s' (fun t => t = th.there))
    (hF : FamP s s' laz X)
    (hNm : Names s s' (fun x => x ∈ lazyRegs laz) (fun _ => False)) (hSh : BlkShape s → BlkShape s')
    (hK : CelKeep s s') (hPK : ParKeep s s') (hCG : CelG s' X (jmp0 o)) (hER : EntReg s laz X) :
    PostNH s s' laz th region ⟨X, jmp0 o⟩ where
  entReg := hER
  shape := hSh
  celKeep := hK
  parKeep := hPK
  celG := hCG
  names := hNm.wide (fun _ _ h => h) (fun _ _ h => h.elim)
  fam := hF
  edges := fun _ => hEJ
  born := fun hs => BornP.same hs soft _
  chain := fun hs => ChainN.ofSame hs soft
  defs := hD
  once := hO
  ok := ok'
  bo_le := by omega
  re_le := re_le
  frame := fun x hx _ => frame x hx
  th_lax := fun h _ => absurd h (by show ¬ o < s.g.bo; omega)
  jumps := hJ
  th_nojmp := fun _ => hNJ
  own := G.ownP hok (OwnAll.same soft hbk hLS) (Or.inl (by show s.g.bo ≤ o; omega))
    (fun h => absurd h (by show ¬ o < s.g.bo; omega)) (fun q hq => (by
      obtain ⟨e, he, h⟩ := ent q hq
      rcases h with ⟨_, h, _⟩ | ⟨p, p', _, h, _⟩
      · exact Or.inr ⟨e, he, h.symm⟩
      · exact Or.inl (Nat.le_of_lt h)))
  soft_keys := fun x _ h => by rw [soft]; exact h
  soft_old := fun x _ _ => by rw [soft]
  req_old := ReqOld.of_eq (fun x _ => by rw [soft])
  sofp_old := sofp_old
  cond_old := fun k _ => by rw [cond_eq]
  keep := keep
  vw := fun w => w.elim
  front := fun x b _ hb _ => front x b hb
  th_args := rfl
  th_new := Or.inl (by show s.g.bo ≤ o; omega)
  th_blk := o_blk
  ent := fun q hq => by
    obtain ⟨e, he, h | ⟨p, p', hp, h1, h2, hp', hpo⟩⟩ := ent q hq
    · obtain ⟨hn, heo, hn'⟩ := h
      refine ⟨Or.inr ⟨e, he, heo.symm⟩, ?_⟩
      rcases G.ent e he with ⟨hb, hs⟩ | hl
      · cases hbb : HoonMap.get (unpM s.g) e.o with
        | none => rw [hbb] at hb; cases hb
        | some b =>
          obtain ⟨b', hb', _⟩ := keep e.o b hbb
          exact Or.inl ⟨by rw [heo, hb']; rfl, by rw [soft, heo]; exact hs⟩
      · rw [hn] at hl; cases hl
    · exact ⟨Or.inl (by omega), Or.inr (by rw [hp']; rfl)⟩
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
    rw [tags] at ht
    obtain ⟨e, he, h | ⟨p, p', hp, h1, h2, hp', hpo⟩⟩ := ent q hq
    · obtain ⟨hn, heo, hn'⟩ := h
      rcases ht with ht | ⟨p2, hp2, _⟩
      · exact Or.inr ⟨e, he, Or.inl (by rw [← heo]; exact ht)⟩
      · rw [hn'] at hp2; cases hp2
    · rcases ht with ht | ⟨p2, hp2, ht⟩
      · have := hok.tagl q.o t ht; omega
      · rw [hp'] at hp2; cases hp2
        exact Or.inr ⟨e, he, Or.inr ⟨p, hp, by rw [← hpo]; exact ht⟩⟩
  blk := fun x _ hb => by
    obtain ⟨q, hq, p2, hp2, hb⟩ := hb
    obtain ⟨e, he, h | ⟨p, p', hp, h1, h2, hp', hpo⟩⟩ := ent q hq
    · rw [h.2.2] at hp2; cases hp2
    · rw [hp'] at hp2; cases hp2
      rw [soft, hpo] at hb
      exact ⟨e, he, p, hp, hb⟩
  lax := lax
  norm := norm
  normB := normB
  keys := keys
  lab_new := fun q hq p2 hp2 => by
    obtain ⟨e, he, h | ⟨p, p', hp, h1, h2, hp', hpo⟩⟩ := ent q hq
    · rw [h.2.2] at hp2; cases hp2
    · rw [hp'] at hp2; cases hp2
      exact Or.inr ⟨e, he, p, hp, hpo.symm⟩

/-! ## 3. The cons toward a goal with a need -/

set_option maxHeartbeats 3200000 in
/-- **The cons `[p q]` toward `[%next laz th]`** (Hoon lines 3917 to 3929), in a class of needs with (PIECE) at the states
of the run (`hEP`), entries at blocks and at soft labels: `+split`, `+past`, `q` toward the tail, `+past`, `p` toward the head, `+copy`.  From the
laws of `p` and `q`. -/
theorem cons_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEP : ∀ s q, pre s → StOK s → E s q → PieceQ s q)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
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
    pre s7 ∧ PostN s1 s7 laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.cons p q) laz th s1 s7 nex ∧
      Ents E s7 nex.laz := by
  have hnorm : NormA laz := hst.norm laz (List.mem_singleton.2 rfl)
  have hkeys : KeysOK laz := hst.keys laz (List.mem_singleton.2 rfl)
  have hlax : laxOK laz = true := hst.lax laz (List.mem_singleton.2 rfl)
  have hSP1 : SoftPiece s1 laz := fun q hq => hEP _ _ hp1 hok (gE q hq)
  obtain ⟨hLS, ok2, so2, o_eq, bo_lt, re2, cd2, regs2, nd2, sofpF, entC, keep2, oblk, frame2, tags2, kh, kt, aHT, lh, lt,
    hNrm, run2⟩ := split_runS (gul := gul) h1 hok G hlax hkeys hSP1
  obtain ⟨⟨nh, nt⟩, hNB⟩ := hNrm hnorm
  obtain ⟨bh, bt⟩ := hNB (hst.normB laz (List.mem_singleton.2 rfl))
  obtain ⟨ndh, ndt, ndht⟩ := List.nodup_append.1 nd2
  have entW : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, ∃ e ∈ entries (A 0) laz whole,
      (HoonMap.get s1.sofp e.o = none ∧ q.o = e.o ∧ HoonMap.get s2.sofp q.o = none) ∨
      ∃ p p', HoonMap.get s1.sofp e.o = some p ∧ s1.g.bo < q.o ∧ q.o < s2.g.bo ∧
        HoonMap.get s2.sofp q.o = some p' ∧ p'.o = p.o := fun q hq => by
    obtain ⟨e, he, h⟩ := entC q hq
    exact ⟨e, he, h.imp (fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩) (fun ⟨p, p', a, b, c, d, f, _⟩ => ⟨p, p', a, b, c, d, f⟩)⟩
  obtain ⟨hD1, hO2⟩ := split_defs h1 hok G hlax hkeys hSP1
  have hNJo : NoJmp s2 o := by
    obtain ⟨b, hb, _⟩ := G.th_blk
    have h3 : th.there < s1.g.bo := unpM_lt hok (by rw [hb]; rfl)
    exact split_noJmp h1 hok so2 (NoJmp.of_ge hok (by omega)) (by show o ≠ th.there; omega)
  have hEJ : EJ s1.g.bo s1 s2 (fun t => t = th.there) :=
    split_ej h1 hok so2 (by obtain ⟨b, hb, _⟩ := G.th_blk; exact unpM_lt hok (by rw [hb]; rfl)) keep2
      (by rw [← o_eq]; exact oblk)
  -- the pass of (HOME): `+split` as a step of the families (`split_fam`, a leaf until the thirty-eighth run)
  have hFS : FamG s1 laz → FamG s2 hed ∧ FamG s2 tel ∧ FamFr s1 s2 := fun hG =>
    split_fam (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hG
  have hSh12 : BlkShape s1 → BlkShape s2 := fun hS =>
    split_shape (nex := ⟨laz, th⟩) h1 hok (by obtain ⟨b, hb, _⟩ := G.th_blk; exact unpM_lt hok (by rw [hb]; rfl))
      G.th_args (par_nil_of_unp G.th_blk) hS G.ncond so2 G.cel frame2
      (split_rawOnce (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hS.once)
  have KCS := split_celKeep h1 hok
  have PKS := split_parKeep h1 hok
  -- (ENT-REG-OLD) of a half: an entry of a half at an old block is at the block of an entry of the need, with
  -- registers of that entry or new ones (the first branch of `entC`)
  have hERX : ∀ X : Lazy LS,
      (∀ q ∈ entries (A 0) X whole, q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole) → EntReg s1 laz X :=
    fun X hX q hq hlt r hr => by
      obtain ⟨e, he, h | ⟨p, p', _, h1', _⟩⟩ := entC ⟨q.o, q.sure, A 0, whole⟩ (hX _ (List.mem_map.2 ⟨q, hq, rfl⟩))
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact (h.2.2.2 r hr).imp_right fun h' => ⟨e0, he0, h.2.1.symm, h'⟩
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_of_lt h1'))
  have Fh : PostNH s1 s2 laz th region ⟨hed, jmp0 o⟩ :=
    PostN.ofFrontS region hok G hLS (split_bk h1 hok G hlax hkeys (fun q hq => hE.sh _ _ (gE q hq))) ok2 so2 o_eq bo_lt re2 cd2 tags2 sofpF frame2 keep2 (split_front (nex := ⟨laz, th⟩) h1 hok cd2) oblk
      (fun q hq => entW q (List.mem_append_left _ hq))
      (fun x hx => regs2 x (List.mem_append_left _ hx)) ndh nh bh kh lh (split_jmps h1 hok so2) hD1
      (fun x hx => hO2 x (List.mem_append_left _ hx)) hNJo hEJ (fun hG => ⟨(hFS hG).1, (hFS hG).2.2⟩)
      (split_names (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1) hSh12 KCS.1 PKS
      (by rw [o_eq]; exact celG_ofFront hok ok2 G KCS.1 PKS KCS.2 (fun q hq => entW q (List.mem_append_left _ hq)))
      (hERX _ (fun q hq => List.mem_append_left _ hq))
  have Ft : PostNH s1 s2 laz th region ⟨tel, jmp0 o⟩ :=
    PostN.ofFrontS region hok G hLS (split_bk h1 hok G hlax hkeys (fun q hq => hE.sh _ _ (gE q hq))) ok2 so2 o_eq bo_lt re2 cd2 tags2 sofpF frame2 keep2 (split_front (nex := ⟨laz, th⟩) h1 hok cd2) oblk
      (fun q hq => entW q (List.mem_append_right _ hq))
      (fun x hx => regs2 x (List.mem_append_right _ hx)) ndt nt bt kt lt (split_jmps h1 hok so2) hD1
      (fun x hx => hO2 x (List.mem_append_right _ hx)) hNJo hEJ (fun hG => ⟨(hFS hG).2.1, (hFS hG).2.2⟩)
      (split_names (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1) hSh12 KCS.1 PKS
      (by rw [o_eq]; exact celG_ofFront hok ok2 G KCS.1 PKS KCS.2 (fun q hq => entW q (List.mem_append_right _ hq)))
      (hERX _ (fun q hq => List.mem_append_right _ hq))
  have hp2 : pre s2 := hpre.same so2 hp1
  -- the class of the halves: a piece of an entry at a soft label is at a new label of the same call
  have gX : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, E s2 q := fun q hq => by
    obtain ⟨e, he, h | ⟨p, p', hp', _, _, hq', hpo, hnl, hrg, hTr⟩⟩ := entC q hq
    · exact hE.blk _ _ h.2.2.1
    · refine hE.part s1 s2 e q p p' (gE e he) hp' hq' hpo (by rw [so2]) hnl (fun c hc x hx r hr hrx => ?_)
        (fun c hc => hTr c.ned (hok.soft.regs p.o c hc).1)
      rcases hrg r hr with h | h
      · have := (hok.soft.req p.o c hc x hx).2 r hrx; omega
      · exact h
  have gh2 : Ents E s2 hed := fun q hq => gX q (List.mem_append_left _ hq)
  have gt2 : Ents E s2 tel := fun q hq => gX q (List.mem_append_right _ hq)
  -- an entry of a half below `bo-gen` of `s1` is at a block
  have oldX : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, q.o < s1.g.bo →
      HoonMap.get s2.sofp q.o = none := fun q hq hlt => by
    obtain ⟨e, he, h | ⟨p, p', _, h1, _⟩⟩ := entW q hq
    · exact h.2.2
    · omega
  -- the first `+past`
  have P0 : PostN s2 s2 hed (jmp0 o) region ⟨hed, jmp0 o⟩ :=
    PostN.same region ok2 Fh.goalN
      ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact nh), fun l h => (by rw [List.mem_singleton.1 h]; exact kh),
        fun l h => (by rw [List.mem_singleton.1 h]; exact ⟨lh, bh⟩)⟩ rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨Pst, _, gh3, hrideh, e32, p32⟩ := past_thenN (gul := gul) (env := env) (code := code) (sup := none)
    (nm := Nomm.n0 1) hE q ok2 P0 (RunEqNA.id (ans := default) env code s2 hed (jmp0 o)) gh2 h2
  have Fh3 : PostNH s1 s3 laz th region nexh := Fh.then Pst.toH
  have hp3 : pre s3 := hpre.same e32 hp2
  have hFt3 : FamP s1 s3 laz tel := fun hG => by
    obtain ⟨gh, f12⟩ := Fh.fam hG
    obtain ⟨gt, _⟩ := Ft.fam hG
    obtain ⟨g3, f23⟩ := Pst.fam gh
    exact ⟨FamG.fly f23 g3.1 ⟨gt.2.1, gt.2.2⟩ Ft.goalN.regs (fun e he => by rw [p32]), f12.trans f23 Fh.re_le⟩
  obtain ⟨Ft3, hrh⟩ : PostNH s1 s3 laz th region ⟨tel, nexh.th⟩ ∧ lazyRegs nexh.laz = lazyRegs hed := by
    rcases pastL_cases _ _ _ _ _ _ _ ok2.nodrop h2 with ⟨rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩
    · exact ⟨Ft, rfl⟩
    · refine ⟨?_, lazyRegs_past s2 ⟨hed, jmp0 o⟩⟩
      have X : CallExt s2 (pastS s2 (jmp0 o) region) region :=
        { ok := Pst.ok
          shape := Pst.shape
          celKeep := Pst.celKeep
          parKeep := Pst.parKeep
          bo_le := Pst.bo_le
          re_le := Pst.re_le
          frame := fun x hx => by rw [pastS_get, if_neg (by omega)]
          soft_old := fun _ _ => rfl
          sofp_old := fun _ _ => rfl
          cond_old := fun _ _ => rfl
          cond := fun _ _ h => Or.inl h
          tags := fun x hx => by rw [pastS_tags, if_neg (by omega)]
          owns := Owns.sameF rfl (BFr.of_lt ok2 (fun x hx => by rw [pastS_get, if_neg (Nat.ne_of_lt hx)])) }
      exact Ft.ext X (t := s2.g.bo) (Nat.le_refl _) Pst.th_blk Pst.th_soft
        ((CelLab.emitS_new s2 (b := ⟨[], [], Termin.hop (jmp0 o)⟩) opsCel_nil).same rfl) (fun t ht hn hj =>
        (hj.emit ⟨[], [], Termin.hop (jmp0 o)⟩ (by simp [finTargets, jmp0]; exact hn)).same rfl rfl)
        (fun x _ _ hN => NoDef.same (s := emitS s2 ⟨[], [], Termin.hop (jmp0 o)⟩)
          (hN.emit _ (by simp [Opt.blockDefs])) rfl rfl rfl)
        (NoJmp.same (s := emitS s2 ⟨[], [], Termin.hop (jmp0 o)⟩)
          ((NoJmp.of_ge ok2 (Nat.le_refl _)).emit _ (fun hm => by
            obtain ⟨b, hb, _⟩ := Fh.goalN.th_blk
            have h2 : (HoonMap.get (unpM s2.g) (jmp0 o).there).isSome = true := by rw [hb]; rfl
            have h3 : o < s2.g.bo := unpM_lt ok2 h2
            have e : s2.g.bo = o := List.mem_singleton.1 hm
            omega)) rfl rfl)
        ((Own.of_ge ok2 (Nat.le_refl _)).same rfl)
        (EJ.tail (sb := emitS s2 ⟨[], [], Termin.hop (jmp0 o)⟩)
          (EJ.emit ok2 _ (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr ht)) rfl rfl)
        (fun h => (BornP.emit ok2 h ⟨[], [], Termin.hop (jmp0 o)⟩ (fun t ht => by
          simp [finTargets, jmp0] at ht
          obtain ⟨b, hb, _⟩ := Fh.goalN.th_blk
          have h2 : (HoonMap.get (unpM s2.g) (jmp0 o).there).isSome = true := by rw [hb]; rfl
          rw [ht]; exact ⟨unpM_lt ok2 h2, h⟩)).tail (s' := pastS s2 (jmp0 o) region) rfl rfl)
        (ChainN.ofSame ok2.softTop rfl) hFt3
        (Names.past (Ft.names) ok2 Ft.re_le Ft.bo_le (jmp0 o) rfl region)
  have gt3 : Ents E s3 tel := fun q hq => hE.mono s2 s3 q (gt2 q hq) (by rw [p32]) (fun p _ => by rw [e32])
  -- an entry of the head need and an entry of the tail half at one block: the block is no soft label
  have hsh : ∀ q ∈ entries (A 0) nexh.laz whole, ∀ e ∈ entries (A 0) tel whole, q.o = e.o →
      HoonMap.get s3.sofp q.o = none := fun q hq e he heq => by
    have elt : e.o < s2.g.bo := (Ft.ent e he).2.lt ok2
    rcases (Pst.ent q hq).1 with h | ⟨e', he', h'⟩
    · omega
    · rw [p32, ← h']; exact aHT e' he' e he (h'.trans heq)
  -- `q` toward the tail, and the second `+past`
  obtain ⟨hp4, Pq, EQ0, gQ0⟩ := hq tel nexh.th region s3 s4 nexFol0 h3 hp3 Fh3.ok Ft3.goalN gt3
    ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact nt), fun l h => (by rw [List.mem_singleton.1 h]; exact kt),
      fun l h => (by rw [List.mem_singleton.1 h]; exact ⟨lt, bt⟩)⟩
  obtain ⟨PQ3, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE p Fh3.ok Pq EQ0 gQ0 h4
  have hp5 : pre s5 := hpre.same e54 hp4
  have PQ1 : PostNH s1 s5 laz th region nexFol := Ft3.then PQ3.toH
  have r35 := PQ3.re_le
  have dHT : ∀ x, x ∈ lazyRegs nexh.laz → x ∈ lazyRegs tel → False := fun x h1 h2 => by
    rw [hrh] at h1; exact ndht x h1 x h2 rfl
  have hlt3 : ∀ q ∈ entries (A 0) nexh.laz whole, q.o < s3.g.bo := fun q hq => (Fh3.ent q hq).2.lt Fh3.ok
  -- the labels of the head need after the run of `q`
  have tr35 : ∀ q ∈ entries (A 0) nexh.laz whole, HoonMap.get s5.sofp q.o = HoonMap.get s3.sofp q.o :=
    fun q hq => by
      by_cases hex : ∃ e ∈ entries (A 0) tel whole, e.o = q.o
      · obtain ⟨e, he, heq⟩ := hex
        have h3 := hsh q hq e he heq.symm
        rw [h3]; exact (EntAt.keepN Fh3.ok PQ3 (Fh3.ent q hq).2 h3).2
      · exact PQ3.sofp_old q.o (hlt3 q hq) (fun e he h => hex ⟨e, he, h⟩)
  have eh5 : ∀ q ∈ entries (A 0) nexh.laz whole, EntAt s5 q.o := fun q hq => by
    cases h3 : HoonMap.get s3.sofp q.o with
    | none => exact (EntAt.keepN Fh3.ok PQ3 (Fh3.ent q hq).2 h3).1
    | some p0 => exact Or.inr (by rw [tr35 q hq, h3]; rfl)
  -- the class of the head need after the run of `q`: the clause of SPEC-CASES 7.4 (b)
  have gPE : Ents E s5 nexh.laz := fun q hq => by
    refine hE.grow s3 s5 q (gh3 q hq) (tr35 q hq) (fun p hp c' hc' => ?_)
    obtain ⟨c, hc, hb, hn, hk, _, _, _, hr⟩ := PQ3.req_old p.o (Fh3.ok.lab_lt hp) c' hc'
    refine ⟨c, hc, hb, hn, hk, fun y hy => (hr y hy).imp id (fun h r hr1 hr2 => ?_)⟩
    have hrH : r ∈ lazyRegs nexh.laz := entries_regs hq r hr2
    rcases h r hr1 with h | h
    · have := (Fh3.regs r hrH).2; omega
    · exact dHT r hrH h
  -- `p` toward the head, and `+copy`
  -- the rider form of `PQ1` (the tail half and `q`, the need of the head half riding): the form of `+split`
  -- (`VwG.splitS`), the first `+past` with the tail half riding, `q` and the second `+past` with the need of the
  -- head half riding (`VwG.rideThen` twice).  Nothing jumps to the block of `+split`, so nothing jumps to the
  -- two targets handed back (`th_nojmp`), and (ENT-FAR) of the riders is free there (`EntFar.of_noJmp`).
  have hNJ3 : NoJmp s3 nexh.th.there := by
    rcases Pst.th_new with h | h
    · exact Pst.th_nojmp (NoJmp.of_ge ok2 h)
    · exact Pst.th_nojmp (by rw [h]; exact hNJo)
  have hNJ5 : NoJmp s5 nexFol.th.there := by
    rcases PQ3.th_new with h | h
    · exact PQ3.th_nojmp (NoJmp.of_ge Fh3.ok h)
    · exact PQ3.th_nojmp (by rw [h]; exact hNJ3)
  have hQv : Total.VwTodo → StOK s1 → GoalN s1 laz th →
      Total.VwG s1 s5 laz.ents th.there (flattenNeed laz.sure.ned) (nexFol.laz.ents ++ nexh.laz.ents)
        nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed nexh.laz.sure.ned) := fun hT _ _ => by
    have S12 := Total.VwG.splitS hok G hlax hkeys hSP1 h1
    have V23 := Pst.vw trivial hT ok2 Fh.goalN
    have A13 := Total.VwG.rideThen (nq := ⟨hed, jmp0 o⟩) (R := tel.ents) (Xr := flattenNeed tel.sure.ned) S12 V23
      Fh.bo_le Fh.re_le Fh.entL Ft.entL (Fh.softWas G) (fun r hr => (Fh.regs r hr).1)
      (fun r hr => (Ft.regs r (Total.mem_sideRegs_lazy.1 hr)).1)
      (fun e he => (Ft.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2.lt ok2)
      (fun q hq hs e he heq => by
        have h0 := aHT ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)
          ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) heq.symm
        have h0' : HoonMap.get s2.sofp q.o = none := h0
        rw [h0'] at hs; cases hs)
      (fun r hr => ⟨(Ft.regs r (Total.mem_sideRegs_lazy.1 hr)).2,
        fun hm => ndht r hm r (Total.mem_sideRegs_lazy.1 hr) rfl⟩)
      (fun F _ => Total.EntFar.of_noJmp Pst.ok.sofp hNJ3.blk Pst.th_soft _)
    have A13' := A13.congrB (Eb' := tel.ents ++ nexh.laz.ents)
      (gb' := flattenNeed tel.sure.ned ++ flattenNeed nexh.laz.sure.ned)
      (fun e => by simp only [List.mem_append]; exact Or.comm) (fun r => by simp only [List.mem_append]; exact Or.comm)
    have V35 := PQ3.vw trivial hT Fh3.ok Ft3.goalN
    exact Total.VwG.rideThen (nq := ⟨tel, nexh.th⟩) (R := nexh.laz.ents)
      (Xr := flattenNeed nexh.laz.sure.ned) A13' V35
      Ft3.bo_le Ft3.re_le Ft3.entL Fh3.entL (Ft3.softWas G) (fun r hr => (Ft3.regs r hr).1)
      (fun r hr => (Fh3.regs r (Total.mem_sideRegs_lazy.1 hr)).1)
      (fun e he => hlt3 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
      (fun q hq hs e he heq => by
        have h0 := hsh ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
          ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩) heq
        have h0' : HoonMap.get s3.sofp e.o = none := h0
        rw [← heq, h0'] at hs; cases hs)
      (fun r hr => ⟨(Fh3.regs r (Total.mem_sideRegs_lazy.1 hr)).2,
        fun hm => dHT r (Total.mem_sideRegs_lazy.1 hr) hm⟩)
      (fun F _ => Total.EntFar.of_noJmp PQ3.ok.sofp hNJ5.blk PQ3.th_soft _)
  obtain ⟨hp7, PP, gb, RUN⟩ := pair_tailN (gul := gul) env code hpre hE hEP rp p hp region PQ1
    hQv hNJ5
    (fun r hr => ⟨(Fh3.regs r hr).1, by have := (Fh3.regs r hr).2; omega⟩)
    Fh3.nodup
    (fun r hr => by rw [PQ3.cond_old r (Fh3.regs r hr).2]; exact Fh3.ncond r hr)
    (fun r hr => PQ3.defs r (Fh3.regs r hr).2 (fun h => dHT r hr h) (Fh3.once r hr))
    (fun r hr hr' => by
      rcases (PQ3.regs r hr').1 with h | h
      · have := (Fh3.regs r hr).2; omega
      · exact dHT r hr h)
    (fun x hx => ⟨(Fh3.ent x hx).1, eh5 x hx⟩)
    (fun x hx t ht => Fh3.ent_tag x hx t (by
      rcases ht with ht | ⟨p0, hp0, ht⟩
      · exact Or.inl (by rw [← PQ3.tags x.o (hlt3 x hx)]; exact ht)
      · rw [tr35 x hx] at hp0
        exact Or.inr ⟨p0, hp0, by rw [← PQ3.tags p0.o (Fh3.ok.lab_lt hp0)]; exact ht⟩))
    (fun o' ho' ⟨x, hx, p0, hp0, hb⟩ => by
      rw [tr35 x hx] at hp0
      refine Fh3.blk o' ho' ⟨x, hx, p0, hp0, ?_⟩
      rcases hb with hb | ⟨c', hc', hd⟩
      · exact Or.inl hb
      · obtain ⟨c, hc, _, _, _, hh, _⟩ := PQ3.req_old p0.o (Fh3.ok.lab_lt hp0) c' hc'
        exact Or.inr ⟨c, hc, by rw [← hh]; exact hd⟩)
    (fun x hx p0 hp0 => Fh3.lab_new x hx p0 (by rw [← tr35 x hx]; exact hp0))
    (fun x hx hlt hs => by
      exfalso
      rw [tr35 x hx, p32] at hs
      rcases (Pst.ent x hx).1 with h | ⟨e', he', h'⟩
      · have := Fh.bo_le; omega
      · rw [← h', oldX e' (List.mem_append_left _ he') (by omega)] at hs; cases hs)
    (fun x hx e he heq => by
      have h3 : HoonMap.get s3.sofp x.o = none := by
        rcases (PQ3.ent e he).1 with h | ⟨e2, he2, h2⟩
        · have := hlt3 x hx; omega
        · exact hsh x hx e2 he2 (heq.trans h2.symm)
      rw [tr35 x hx]; exact h3)
    Fh3.norm Fh3.keys Fh3.lax Fh3.normB gPE gQ hride hp5 h5 h6
    (fun h => absurd h (by
      have h1 := PQ3.th_new
      have h2 : s2.g.bo ≤ nexh.th.there ∨ nexh.th.there = o := Pst.th_new
      have b12 := bo_lt
      have b23 := Pst.bo_le
      omega))
    (fun q hq => PQ3.own.old.1 _ (hlt3 q hq) (Fh3.own.g.ent q hq))
    (fun q hq => PQ3.celKeep _ (hlt3 q hq) (Fh3.celG.entC q hq))
    (fun q hq => PQ3.parKeep _ (hlt3 q hq) (Fh3.celG.entP q hq)) Fh3.entReg
    (fun h => absurd h (by
      have h1 := PQ3.th_new
      have h2 : s2.g.bo ≤ nexh.th.there ∨ nexh.th.there = o := Pst.th_new
      have b12 := bo_lt
      have b23 := Pst.bo_le
      omega))
    (fun hG => by
      obtain ⟨g3h, _⟩ := Fh3.fam hG
      obtain ⟨g3t, _⟩ := Ft3.fam hG
      obtain ⟨g5, f35⟩ := PQ3.fam g3t
      have g := FamG.fly f35 g5.1 ⟨g3h.2.1, g3h.2.2⟩ (fun r hr => (Fh3.regs r hr).2)
        (fun e he => tr35 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
      exact ⟨g.2.1, g.2.2⟩)
  refine ⟨hp7, PP, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hNd hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.cons
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun a =>
        tbind (nommA libT gul ans n w.trace subj q) fun b => some (Tone.zero (C a b)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hNd hRA hLA hO.pred hFp
    (fun r hr => (ridesOn_cons env.cod p q r.1 r.2.1 (hR r hr)).1) hSp
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s1.g.re := fun l hl => (hNd l hl).1
  -- the world, the riders and the needs of the two halves, in a state after `s1`
  have wold : ∀ (s' : GenSf TM) (X Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      WOld w s' (X :: Y :: rs.map (·.1)) := fun s' X Y hb hr hX hY => by
    refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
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
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.one x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) with
          | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | two x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.two x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) with
          | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun b =>
          some (Tone.zero (C vp b))).isSome = true := hS
      have hSq := tbind_isSome _ _ hS2
      have hLA3 : LabApart s3 tel (ridersE ((nexh.laz, vp, fP) :: rs) ++ w.frames) := by
        intro y hy hs e he heq
        have he' : e ∈ entries vp nexh.laz fP ++ (ridersE rs ++ w.frames) := by
          have h0 : ridersE ((nexh.laz, vp, fP) :: rs) = entries vp nexh.laz fP ++ ridersE rs := by
            simp [ridersE]
          rw [h0, List.append_assoc] at he; exact he
        rcases List.mem_append.1 he' with he1 | he1
        · obtain ⟨q', hq', ho', _⟩ := entries_o he1
          have h3 := hsh q' hq' y hy (ho'.trans heq)
          rw [ho', heq] at h3
          rw [h3] at hs; cases hs
        · have hlt : e.o < s1.g.bo := by
            rcases List.mem_append.1 he1 with he2 | he2
            · obtain ⟨r, hr, hre⟩ := List.mem_flatMap.1 he2
              obtain ⟨q', hq', ho', _⟩ := entries_o hre
              have := (hNd r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
              omega
            · exact (hW.frames e he2).1
          rw [p32, oldX y (List.mem_append_right _ hy) (by omega)] at hs; cases hs
      obtain ⟨fq, hE2⟩ := EQ w subj ((nexh.laz, vp, fP) :: rs) n fc
        (wold s3 tel nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1))
        (needs s3 nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Fh3.regs x hx).2)
          (fun y hy => (Fh3.ent y hy).2.lt Fh3.ok))
        (apart tel nexh.laz vp fP (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1)
          (fun x hx hx' => dHT x hx' hx))
        hLA3 hO.pred hFq (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ridesOn_of_rides env.cod q nexh.laz vp hrideh
          · exact (ridesOn_cons env.cod p q r.1 r.2.1 (hR r hr)).2) hSq
      have hE2' : RunSpec.blur (RunNexS (gul := gul) w s5 nexFol subj fc
            (riders nexFol.th.there ((nexh.laz, vp, fP) :: rs))) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero vq) => KS (gul := gul) w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)
            | r => r) := hE2
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE2'
        cases tq with
        | one x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.one x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) with
              | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | two x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.two x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) with
              | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | zero vq =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) =
              some (Tone.zero (C vp vq)) := by
            rw [hn2, hpv, hqv]; rfl
          -- the two halves at the block of `+split` are the need of the goal about the cell
          obtain ⟨bk, hbk, hpar⟩ := Fh3.th_blk
          have nlt : HoonMap.get s3.sofp nexh.th.there = none := Fh3.ok.not_label (by rw [hbk]; rfl)
          have st1 : KS (gul := gul) w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs) =
              RunNexS (gul := gul) w s3 nexh vp fP (riders nexh.th.there ((tel, vq, fq) :: rs)) :=
            RunS_swapN (gul := gul) w Fh3.ok Fh3.th_args nlt (unpM_lt Fh3.ok (by rw [hbk]; rfl)) Fh3.th_soft
              Ft3.keys Fh3.keys Ft3.nodup Fh3.nodup (fun r hr => (Ft3.regs r hr).2) (fun r hr => (Fh3.regs r hr).2)
              (fun q hq => hEP _ _ hp3 Fh3.ok (gt3 q hq)) (fun q hq => hEP _ _ hp3 Fh3.ok (gh3 q hq))
              (fun a ha b hb heq => by have := hsh b hb a ha heq.symm; rw [heq]; exact this)
              rs
              (wold s3 tel nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Ft3.regs x hx).1)
                (fun x hx => (Fh3.regs x hx).1))
              (fun l hl => needs s3 nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Fh3.regs x hx).2)
                (fun y hy => (Fh3.ent y hy).2.lt Fh3.ok) l (List.mem_cons_of_mem _ hl))
              (apart tel nexh.laz vp fP (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1)
                (fun x hx hx' => dHT x hx' hx)) vq fq vp fP
          have st2 := past_run (gul := gul) (cod := env.cod) q ok2 P0 h2 w vp fP ((tel, vq, fq) :: rs)
            (wold s2 hed tel Fh.bo_le Fh.re_le (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1))
            (needs s2 tel Fh.bo_le Fh.re_le (fun x hx => (Ft.regs x hx).2)
              (fun y hy => (Ft.ent y hy).2.lt ok2))
            (apart hed tel vq fq (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1)
              (fun x hx hx' => ndht x hx x hx' rfl))
          obtain ⟨f', st3⟩ := run2 w vp vq fP fq rs hW hNd hRA hLA
          have hfr : KS (gul := gul) w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs) =
              KS (gul := gul) w s1 (CGoalL.next laz th) (C vp vq) f' rs := by
            rw [st1, st2]
            show RunS (gul := gul) w s2 (jmp0 o) (about vp o hed fP ++ riders o ((tel, vq, fq) :: rs)) =
              RunS (gul := gul) w s1 th (about (C vp vq) th.there laz f' ++ riders th.there rs)
            rw [← riders_cons, ← riders_cons]
            exact st3
          refine ⟨f', ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) with
              | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f' rs
              | r => r)
          rw [e2]
          refine (hE1.trans hE2').trans ?_
          show RunSpec.blur (KS (gul := gul) w s3 (CGoalL.next tel nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)) =
            RunSpec.blur (KS (gul := gul) w s1 (CGoalL.next laz th) (C vp vq) f' rs)
          rw [hfr]

end Formalization.SkaModel.RunSpec
