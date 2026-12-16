import lemmas.RunS.RunPairGoal

/-! # The ending of a pair for a part toward a need with entries

Track RN1, round of 2026-12-16 (Fable).  The cons `[p q]` toward `[%next laz th]` (Hoon lines 3917 to 3929) and
the edit `[%10 [a v] q]` (lines 4254 to 4266) end as a call ends,

```
=^  nex-sub  gen  $(nomm p, goal [%next laz.nex-h then.nex-2])
(copy nex-sub laz.nex-2)
```

but the part that runs first is compiled toward one of the two needs that `+split` or `+into` made of the need
of the goal, and that need may hold entries.  `pair_tail` of `RunPair.lean` and `pair_tailGoal` of
`RunPairGoal.lean` are stated for a part toward a sure need.

`pair_tailN` is `pair_tailGoal` for a part toward a need `lazP` with entries, in a class of needs with no entry
at a soft label (`hNS`): the entries of `lazP` are at new blocks or at blocks of entries of the goal's need
(`hPe`), its registers are new or the goal's (`hPr`), and the tag at an entry of it is one that the goal allows
(`hPt`).  The need that rides and `lazP` may hold entries AT THE SAME BLOCKS (the two halves of one entry of the
goal, SPEC-CASES section 7.4 (a)): `+copy` merges them (`mergeOK_of_tidy`), and a block that holds an entry of
both is no soft label.  The proof is that of `pair_tailGoal`; where that one read "the sure need has no entry",
this one reads the frame of the run of `p` at the entries of `lazP`.

With entries at soft labels the same composition needs the clause of SPEC-CASES section 7.4 (b) in `PostN`,
which is not there: `pair_tailN` does not cover that.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

set_option maxHeartbeats 1600000 in
/-- **The run of a part `p` toward a need `lazP` with entries, with the need `nexFol` of what came before
riding, and `+copy`**, in a class of needs with no entry at a soft label, when what came before was a call
toward a goal `[%next lazG thG]` from the state `s1` (`PQ`). -/
theorem pair_tailN (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hNS : ∀ s q, pre s → StOK s → E s q → HoonMap.get s.sofp q.o = none)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {lazP : Lazy LS}
    {nexFol : NextL LS} (PQ : PostN s1 s5 lazG thG region nexFol)
    (hPr : ∀ r ∈ lazyRegs lazP, (s1.g.re ≤ r ∨ r ∈ lazyRegs lazG) ∧ r < s5.g.re)
    (hPn : (lazyRegs lazP).Nodup)
    (hPc : ∀ r ∈ lazyRegs lazP, HoonMap.get s5.g.cond r = none)
    (hPF : ∀ r ∈ lazyRegs lazP, r ∉ lazyRegs nexFol.laz)
    (hPe : ∀ q ∈ entries (A 0) lazP whole,
      (s1.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) lazG whole, e.o = q.o) ∧ EntAt s5 q.o)
    (hPt : ∀ q ∈ entries (A 0) lazP whole, ∀ t, HoonMap.get s5.g.tags q.o = some t →
      region <:+ t ∨ ∃ q' ∈ entries (A 0) lazG whole, HoonMap.get s1.g.tags q'.o = some t ∨
        ∃ p', HoonMap.get s1.sofp q'.o = some p' ∧ HoonMap.get s1.g.tags p'.o = some t)
    (hPnorm : NormA lazP) (hPk : KeysOK lazP) (hPlax : laxOK lazP = true)
    (gPE : Ents E s5 lazP) (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7)) :
    pre s7 ∧ PostN s1 s7 lazG thG region nex ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (lazG :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart ((lazG, A 0, whole) :: rs) →
      OracleOK w.O code env.need → FitsS code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommF libT (A 0) code fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj p with
          | some (Tone.zero vp) =>
              RunNexS w s5 nexFol subj fc (riders nexFol.th.there ((lazP, vp, fP) :: rs))
          | x => x)) := by
  have nS5 : ∀ q ∈ entries (A 0) lazP whole, HoonMap.get s5.sofp q.o = none := fun q hq => hNS s5 q hp5 PQ.ok (gPE q hq)
  have nSF5 : ∀ q ∈ entries (A 0) nexFol.laz whole, HoonMap.get s5.sofp q.o = none :=
    fun q hq => hNS s5 q hp5 PQ.ok (gQ q hq)
  have noB : ∀ {o : Nat}, SoftBlk s5 lazP o → False := fun ⟨x, hx, p, hp, _⟩ => by
    rw [nS5 x hx] at hp; cases hp
  have b35 := PQ.bo_le
  have r35 := PQ.re_le
  -- the run of `p`
  have hG5 : GoalN s5 lazP nexFol.th :=
    ⟨PQ.th_args, PQ.th_blk, PQ.th_soft, fun q hq => (hPe q hq).2, fun r hr => (hPr r hr).2, hPn, hPc⟩
  obtain ⟨hp6, PP, EP, gP⟩ := hp lazP nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5 gPE
    ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact hPnorm),
      fun l h => (by rw [List.mem_singleton.1 h]; exact hPk),
      fun l h => (by rw [List.mem_singleton.1 h]; exact hPlax)⟩
  have nS6 : ∀ q ∈ entries (A 0) nexSub.laz whole, HoonMap.get s6.sofp q.o = none :=
    fun q hq => hNS s6 q hp6 PP.ok (gP q hq)
  have b56 := PP.bo_le
  have r56 := PP.re_le
  -- where the entries and the registers are
  have eF : ∀ q ∈ entries (A 0) nexFol.laz whole, True ∧ q.o < s5.g.bo :=
    fun q hq => ⟨trivial, EntAt.lt PQ.ok (PQ.ent q hq).2⟩
  have rFol : ∀ x ∈ lazyRegs nexFol.laz, (s1.g.re ≤ x ∨ x ∈ lazyRegs lazG) ∧ x < s5.g.re :=
    fun x hx => PQ.regs x hx
  have rSub : ∀ x ∈ lazyRegs nexSub.laz, (s1.g.re ≤ x ∨ x ∈ lazyRegs lazG) ∧ x < s6.g.re := fun x hx => by
    refine ⟨?_, (PP.regs x hx).2⟩
    rcases (PP.regs x hx).1 with h | h
    · exact Or.inl (by omega)
    · exact (hPr x h).1
  have dPF : ∀ x, x ∈ lazyRegs lazP → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => hPF x h1 h2
  have dSF : ∀ x, x ∈ lazyRegs nexSub.laz → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PP.regs x h1).1 with h | h
    · have := (PQ.regs x h2).2; omega
    · exact dPF x h h2
  -- the frames of the two runs
  have T35 := PQ.tags
  have T56 := PP.tags
  have up56 : ∀ o, EntAt s5 o → HoonMap.get s5.sofp o = none →
      EntAt s6 o ∧ HoonMap.get s6.sofp o = none := fun o h hn => by
    have ho := h.lt PQ.ok
    rcases h with ⟨hb, hs⟩ | hl
    · cases hbb : HoonMap.get (unpM s5.g) o with
      | none => rw [hbb] at hb; cases hb
      | some b =>
        obtain ⟨b', hb', _⟩ := PP.keep o b hbb
        exact ⟨Or.inl ⟨by rw [hb']; rfl, PP.soft_keys o ho hs⟩, PP.ok.not_label (by rw [hb']; rfl)⟩
    · rw [hn] at hl; cases hl
  -- the last step
  have CP : CopyPre s6 nexSub nexFol.laz :=
    { goal := PP.goalN
      ent := fun q hq => (up56 _ (PQ.ent q hq).2 (nSF5 q hq)).1
      apart := fun e he m hm hem => nS6 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
      regs := fun x hx => by have := (rFol x hx).2; omega
      nodup := List.nodup_append.2 ⟨PP.nodup, PQ.nodup, fun a ha b hb e => dSF a ha (by rw [e]; exact hb)⟩
      ncond := fun x hx => by rw [PP.cond_old x (rFol x hx).2]; exact PQ.ncond x hx
      merge := mergeOK_of_tidy PP.keys PQ.keys PQ.norm PP.lax PQ.lax }
  have L := copy_law h7 PP.ok CP
  have TY := copyPost_tidy h7 ⟨PP.keys, PP.norm⟩ ⟨PQ.keys, PQ.norm⟩ PP.lax PQ.lax
  have b67 := L.bo_le
  have r67 := L.re_le
  have hth7 := L.th_new
  have nS7 : ∀ x ∈ entries (A 0) nex.laz whole, HoonMap.get s7.sofp x.o = none := fun x hx => by
    obtain ⟨_, e, he, heo⟩ := L.ent x hx
    rw [L.sofp, ← heo]
    rcases he with he | he
    · exact nS6 e he
    · exact (up56 _ (PQ.ent e he).2 (nSF5 e he)).2
  have oldP : ∀ q ∈ entries (A 0) lazP whole, ∀ o, o < s1.g.bo →
      (∀ e ∈ entries (A 0) lazG whole, e.o ≠ o) → q.o ≠ o := fun q hq o ho hne => by
    rcases (hPe q hq).1 with h | ⟨e, he, heq⟩
    · omega
    · exact fun e' => hne e he (heq.trans e')
  refine ⟨hpre.same L.soft hp6, ?_, ?_, ?_⟩
  · exact
      { ok := L.ok
        bo_le := by omega
        re_le := by omega
        frame := fun o ho hne hnb => by
          rw [L.frame o (by omega) (fun q hq => by
              rcases (PQ.ent q hq).1 with h | ⟨e, he, heq⟩
              · omega
              · exact fun e' => hne e he (heq.trans e')),
            PP.frame o (by omega) (fun q hq => oldP q hq o ho hne) (fun hb => noB hb), PQ.frame o ho hne hnb]
        soft_keys := fun o ho h => by
          rw [L.soft]
          exact PP.soft_keys o (by omega) (PQ.soft_keys o ho h)
        soft_old := fun o ho hc => by
          rw [L.soft, PP.soft_old o (by omega) (fun q hq p hp => by rw [nS5 q hq] at hp; cases hp),
            PQ.soft_old o ho hc]
        req_old := PQ.req_old.trans (R2 := []) (ReqOld.of_eq (fun o ho => by
            rw [L.soft, PP.soft_old o ho (fun q hq p hp => by rw [nS5 q hq] at hp; cases hp)])) PQ.bo_le
          PQ.re_le (fun r hr => Or.inr hr) (fun r hr => by cases hr)
        sofp_old := fun l hl hc => by
          rw [L.sofp, PP.sofp_old l (by omega) (fun q hq => oldP q hq l hl hc), PQ.sofp_old l hl hc]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k hk]
        keep := fun o b hb => by
          obtain ⟨b5, hb5, hpar5⟩ := PQ.keep o b hb
          obtain ⟨b6, hb6, hpar6⟩ := PP.keep o b5 hb5
          obtain ⟨b7, hb7, hpar7⟩ := L.keep o b6 hb6
          exact ⟨b7, hb7, hpar7.trans (hpar6.trans hpar5)⟩
        th_args := L.th_args
        th_new := Or.inl (by omega)
        th_blk := L.th_blk
        ent := fun x hx => by
          obtain ⟨hex, e, he, heo⟩ := L.ent x hx
          refine ⟨?_, hex⟩
          rcases he with he | he
          · rcases (PP.ent e he).1 with h | ⟨e1, he1, h1⟩
            · exact Or.inl (by omega)
            · rcases (hPe e1 he1).1 with h | ⟨e0, he0, h0⟩
              · exact Or.inl (by omega)
              · exact Or.inr ⟨e0, he0, h0.trans (h1.trans heo)⟩
          · rcases (PQ.ent e he).1 with h | ⟨e0, he0, h0⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨e0, he0, h0.trans heo⟩
        th_soft := by rw [L.soft]; exact PP.ok.soft_none hth7
        regs := fun r hr => by
          obtain ⟨hlt, h⟩ := L.regs r hr
          refine ⟨?_, hlt⟩
          rcases h with h | h | h
          · exact Or.inl (by omega)
          · exact (rSub r h).1
          · exact (rFol r h).1
        nodup := L.nodup
        ncond := L.ncond
        cond := fun k e h => by
          rcases L.cond k e h with h | ⟨hk, q, hq, htag⟩
          · rcases PP.cond k e h with h | ⟨hk, h⟩
            · exact PQ.cond k e h
            · rcases h with h | ⟨q, hq, h⟩
              · exact Or.inr ⟨by omega, Or.inl h⟩
              · rcases h with h | ⟨p, hp, _⟩
                · rcases hPt q hq e.2 h with h | h
                  · exact Or.inr ⟨by omega, Or.inl h⟩
                  · exact Or.inr ⟨by omega, Or.inr h⟩
                · rw [nS5 q hq] at hp; cases hp
          · rw [T56 q.o (eF q hq).2] at htag
            rcases PQ.ent_tag q hq e.2 (Or.inl htag) with h | h
            · exact Or.inr ⟨by omega, Or.inl h⟩
            · exact Or.inr ⟨by omega, Or.inr h⟩
        tags := fun o ho => by rw [L.tags, T56 o (by omega), T35 o ho]
        ent_tag := fun x hx t ht => by
          obtain ⟨_, e, he, heo⟩ := L.ent x hx
          rw [← heo, L.tags, L.sofp] at ht
          rcases he with he | he
          · rcases PP.ent_tag e he t ht with h | ⟨q', hq', h⟩
            · exact Or.inl h
            · rcases h with h | ⟨p, hp, _⟩
              · exact hPt q' hq' t h
              · rw [nS5 q' hq'] at hp; cases hp
          · have hlt := (eF e he).2
            rcases ht with ht | ⟨p, hp, _⟩
            · exact PQ.ent_tag e he t (Or.inl (by rw [← T56 _ hlt]; exact ht))
            · rw [(up56 _ (PQ.ent e he).2 (nSF5 e he)).2] at hp; cases hp
        blk := fun o ho hb => by
          obtain ⟨x, hx, p, hp, hb⟩ := hb
          rw [nS7 x hx] at hp; cases hp
        lax := TY.2
        norm := TY.1.2
        keys := TY.1.1
        lab_new := fun x hx p hp => by rw [nS7 x hx] at hp; cases hp }
  · -- the class of the need handed back
    intro x hx
    exact hE.blk _ _ (nS7 x hx)
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hO hF hR hS
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s1.g.re := fun l hl => (hN l hl).1
    -- the last step
    have hW6 : WOld w s6 (nexSub.laz :: nexFol.laz :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        rcases (rSub x hm).1 with h | h
        · omega
        · exact hxl lazG List.mem_cons_self h
      · rw [hl]; intro hm
        rcases (rFol x hm).1 with h | h
        · omega
        · exact hxl lazG List.mem_cons_self h
      · exact hxl l (List.mem_cons_of_mem _ hl)
    have hN6 : NeedsOK s6 (rs.map (·.1)) := fun l hl =>
      ⟨fun x hx => by have := rlt l hl x hx; omega, fun y hy => by have := (hN l hl).2 y hy; omega⟩
    have hRA6 : RidersApart ((nexSub.laz, A 0, whole) :: (nexFol.laz, A 0, whole) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact dSF x hx hx'
          · rcases (rSub x hx).1 with h | h
            · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
            · exact (List.pairwise_cons.1 hRA).1 a ha x h hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases (rFol x hx).1 with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
    obtain ⟨fc, stepA⟩ := L.run w subj f rs hW6 hN6 hRA6
    -- the premises of the run of `p`, the need of `q` riding
    have hRp : ∀ x ∈ (nexFol.laz, subj, fc) :: rs, ridesOn env.cod p x.1 x.2.1 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact ridesOn_of_rides env.cod p nexFol.laz subj hride
      · exact hR x hx
    have hW5 : WOld w s5 (lazP :: ((nexFol.laz, subj, fc) :: rs).map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        rcases (hPr x hm).1 with h | h
        · omega
        · exact hxl lazG List.mem_cons_self h
      · rw [hl]; intro hm
        rcases (rFol x hm).1 with h | h
        · omega
        · exact hxl lazG List.mem_cons_self h
      · exact hxl l (List.mem_cons_of_mem _ hl)
    have hN5 : NeedsOK s5 (((nexFol.laz, subj, fc) :: rs).map (·.1)) := by
      intro l hl
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]
        exact ⟨fun x hx => (rFol x hx).2, fun y hy => (eF y hy).2⟩
      · obtain ⟨hr', he⟩ := hN l hl
        exact ⟨fun x hx => by have := hr' x hx; omega, fun y hy => by have := he y hy; omega⟩
    have hA5 : RidersApart ((lazP, A 0, whole) :: (nexFol.laz, subj, fc) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact dPF x hx hx'
          · rcases (hPr x hx).1 with h | h
            · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
            · exact (List.pairwise_cons.1 hRA).1 a ha x h hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases (rFol x hx).1 with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS w s6 nexSub subj fc
          (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj p with
          | some (Tone.zero v) => KS w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) :=
      EP w subj ((nexFol.laz, subj, fc) :: rs) fuel fc hW5 hN5 hA5
        (fun q hq hs => by rw [nS5 q hq] at hs; cases hs) hO hF hRp hS
    refine ⟨fc, fp, ?_⟩
    have lhsE : RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj p with
          | some (Tone.zero v) => KS w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) := by
      rw [← hpE]
      congr 1
    rw [lhsE]
    obtain ⟨bk, hbk, hpar⟩ := PQ.th_blk
    cases hpv : nommF libT (A 0) code fuel w.trace subj p with
    | none => rfl
    | some tp =>
      cases tp with
      | zero vp =>
        show RunSpec.blur (RunS w s5 nexFol.th (about vp nexFol.th.there lazP fp ++
            riders nexFol.th.there ((nexFol.laz, subj, fc) :: rs))) =
          RunSpec.blur (RunS w s5 nexFol.th (about subj nexFol.th.there nexFol.laz fc ++
            riders nexFol.th.there ((lazP, vp, fp) :: rs)))
        congr 1
        rw [← riders_cons, ← riders_cons]
        refine RunS_reqEq w _ (riders_swap nexFol.th.there lazP vp fp nexFol.laz subj fc rs
          (fun x hx hx' => dPF x hx hx')) ?_
        have z : labs s5 (about vp nexFol.th.there lazP fp) = [] :=
          labs_nil_of (fun q hq => by
            rcases List.mem_cons.1 hq with hq' | hq'
            · rw [hq']
              exact PQ.ok.not_label (by rw [hbk]; rfl)
            · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq'
              exact nS5 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
        simp only [riders_cons, labs_append, z, List.nil_append]
      | _ => rfl

end Formalization.SkaModel.RunSpec
