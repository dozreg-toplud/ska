import lemmas.RunS.RunPairGoal
import lemmas.RunS.RunBornTail

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The ending of a pair toward a goal with entries, the first run toward a born need

Track RN1, round of 2026-12-16 (Fable).  `pair_tailGoal` (`RunPairGoal.lean`) is the ending of a hint with a
frame: the run of the hint formula toward a SURE need, with the need that the bracket handed back toward the
goal of the hint riding, then `+copy`.  `pair_tailG` (`RunBornTail.lean`) is the ending of a soft call: the run
of the subject part toward a need with entries (`NewNeed`: the entry that `+soft-bond` hands back), where the
need that rides was made AFTER the blocks of the call and toward a sure goal.

The deferred `%mean` with a soft call (Hoon lines 4329 to 4343) needs both at once, in the other order:

```
=^  nex-arg  gen  ... (soft-new prol %mean ..) (soft-bond nex-arg region)
=^  nex-trap  gen  $(nomm p.nomm, goal [%next nex-arg])
(copy nex-trap laz.nex-fol2)
```

the need `laz.nex-fol2` that rides was handed back toward the goal of the `%mean`, whose need may have entries,
BEFORE the blocks of the soft call were made; the trap formula runs toward the born need.  `pair_tailB` is that
ending.  The pivot is `bo-gen` of the state `sK` before the born blocks: the entries of the need that rides, and
the soft calls that their labels name, are below it; the entries of the born need, the blocks of their bonds
and their heads are at or above it (`NewNeed E sK s5`).  So the two needs share no block and no soft call, and
the frame facts of the run toward the born need leave the riding need as it is.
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

set_option maxHeartbeats 3200000 in
/-- **The run of `p` toward a born need `lazP`, with the need `nexFol` of what came before riding, and
`+copy`**, when what came before was a run toward a goal `[%next lazG thG]` from the state `s1` (`PQ`), and
`lazP` is new since the state `sK` between `s1` and `s5` (`NP`).  The entries of the need that rides and the
soft calls of their labels are below `bo-gen` of `sK`; the registers of `lazP` are not in the need that
rides.  The equation ends at the target of the born need with the product `vp` of `p` requested there and the
need of what came before riding FIRST among the riders (the order in which the law of the born blocks,
`born_law2`, takes them): `pair_tailGoal` and `pair_tailG` go on to swap the two. -/
theorem pair_tailB_core (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 sK s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {lazP : Lazy LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned)
      (nexFol.laz.ents ++ lazP.ents) nexFol.th.there
      (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned))
    (hNJf : NoJmp s5 nexFol.th.there)
    (hK1 : s1.g.bo ≤ sK.g.bo) (hK5 : sK.g.bo ≤ s5.g.bo) (hKr : s1.g.re ≤ sK.g.re)
    (hFe : ∀ q ∈ entries (A 0) nexFol.laz whole, q.o < sK.g.bo)
    (hFp : ∀ q ∈ entries (A 0) nexFol.laz whole, ∀ p, HoonMap.get s5.sofp q.o = some p → p.o < sK.g.bo)
    (NP : NewNeed E sK s5 region lazP)
    (hPF : ∀ r ∈ lazyRegs lazP, r ∉ lazyRegs nexFol.laz)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPl : nexFol.th.there < s1.g.bo → noLax lazP.sure.ned = true)
    (hPN : FamG s1 lazG → GFree s5 lazP ∧ PendFam s5 lazP) :
    ((∀ l, l < s1.g.bo → (HoonMap.get s5.sofp l).isSome = true → (HoonMap.get s1.sofp l).isSome = true) →
      Total.VwTodo → Total.VwN s1 s7 lazG thG nex) ∧
    pre s7 ∧ PostN s1 s7 lazG thG region nex ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (lazG :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart ((lazG, A 0, whole) :: rs) →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero vp) =>
              KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) vp fP ((nexFol.laz, subj, fc) :: rs)
          | x => x)) := by
  have b35 := PQ.bo_le
  have r35 := PQ.re_le
  -- the entries of the born need, and the soft calls of their labels
  have pO : ∀ q ∈ entries (A 0) lazP whole, sK.g.bo ≤ q.o ∧ q.o < s5.g.bo := fun q hq =>
    ⟨(NP.ent q hq).1, (NP.ent q hq).2.lt PQ.ok⟩
  have pS : ∀ q ∈ entries (A 0) lazP whole, ∀ p, HoonMap.get s5.sofp q.o = some p → sK.g.bo ≤ p.o ∧
      ∀ e, HoonMap.get s5.soft p.o = some e → sK.g.bo ≤ e.head := fun q hq p hp =>
    ⟨(NP.sofp q hq p hp).1, fun e he => ((NP.sofp q hq p hp).2 e he).1⟩
  have nSB : ∀ o, o < sK.g.bo → ¬ SoftBlk s5 lazP o := fun o ho ⟨q, hq, p, hp, h⟩ => by
    rcases h with h | ⟨e, he, h⟩
    · have := (pS q hq p hp).1; omega
    · have := (pS q hq p hp).2 e he; omega
  have pT := NP.tag
  -- the run of `p`
  have hG5 : GoalN s5 lazP nexFol.th :=
    ⟨PQ.th_args, PQ.th_blk, PQ.th_soft, fun q hq => (NP.ent q hq).2, fun r hr => (NP.regs r hr).2, NP.nodup,
      NP.ncond, NP.once,
      ⟨fun h => (by
        by_cases hc : s1.g.bo ≤ nexFol.th.there
        · exact PQ.own.th hc
        · rw [hPl (Nat.lt_of_not_le hc)] at h; cases h), NP.own⟩, ⟨PQ.celG.thC, NP.cel, NP.par⟩⟩
  obtain ⟨hp6, PP, EP, gP⟩ := hp lazP nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5 NP.cls
    (StatPre.of_next NP.norm NP.keys NP.lax NP.normB)
  have b56 := PP.bo_le
  have r56 := PP.re_le
  -- where the entries and the registers are
  have eF : ∀ q ∈ entries (A 0) nexFol.laz whole, q.o < sK.g.bo := hFe
  have eS : ∀ q ∈ entries (A 0) nexSub.laz whole, sK.g.bo ≤ q.o := fun q hq => by
    rcases (PP.ent q hq).1 with h | ⟨e, he, h⟩
    · omega
    · rw [← h]; exact (pO e he).1
  have rFol : ∀ x ∈ lazyRegs nexFol.laz, (s1.g.re ≤ x ∨ x ∈ lazyRegs lazG) ∧ x < s5.g.re :=
    fun x hx => PQ.regs x hx
  have rSub : ∀ x ∈ lazyRegs nexSub.laz, s1.g.re ≤ x ∧ x < s6.g.re := fun x hx => by
    refine ⟨?_, (PP.regs x hx).2⟩
    rcases (PP.regs x hx).1 with h | h
    · omega
    · have := (NP.regs x h).1; omega
  have dPF : ∀ x, x ∈ lazyRegs lazP → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => hPF x h1 h2
  have dSF : ∀ x, x ∈ lazyRegs nexSub.laz → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PP.regs x h1).1 with h | h
    · have := (PQ.regs x h2).2; omega
    · exact dPF x h h2
  -- the frames of the two runs, below the pivot
  have U56 : ∀ o, o < s1.g.bo → HoonMap.get (unpM s6.g) o = HoonMap.get (unpM s5.g) o :=
    fun o ho => PP.frame o (by omega) (fun h => hPl (h ▸ ho)) (fun q hq h => by have := (pO q hq).1; omega)
      (nSB o (by omega))
  have so56 : ∀ o, o < sK.g.bo → HoonMap.get s6.soft o = HoonMap.get s5.soft o :=
    fun o ho => PP.soft_old o (by omega) (fun q hq p hp h => by have := (pS q hq p hp).1; omega)
  have sp56 : ∀ o, o < sK.g.bo → HoonMap.get s6.sofp o = HoonMap.get s5.sofp o :=
    fun o ho => PP.sofp_old o (by omega) (fun q hq h => by have := (pO q hq).1; omega)
  have T35 := PQ.tags
  have T56 := PP.tags
  have up56 : ∀ o, o < sK.g.bo → EntAt s5 o → EntAt s6 o := fun o ho h => by
    rcases h with ⟨hb, hs⟩ | hl
    · refine Or.inl ⟨?_, PP.soft_keys o (by omega) hs⟩
      obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨b', hb'', _⟩ := PP.keep o b hb'
      rw [hb'']; rfl
    · exact Or.inr (by rw [sp56 o ho]; exact hl)
  -- the last step
  have CP : CopyPre s6 nexSub nexFol.laz :=
    { goal := PP.goalN
      cel2 := fun q hq => PP.celKeep _ (Nat.lt_of_lt_of_le (eF q hq) hK5) (PQ.celG.entC q hq)
      par2 := fun q hq => PP.parKeep _ (Nat.lt_of_lt_of_le (eF q hq) hK5) (PQ.celG.entP q hq)
      once2 := fun x hx => PP.defs x (PQ.regs x hx).2 (fun h => hPF x h hx) (PQ.once x hx)
      ent := fun q hq => up56 _ (eF q hq) (PQ.ent q hq).2
      own2 := fun q hq => PP.own.old.1 _ (Nat.lt_of_lt_of_le (eF q hq) hK5) (PQ.own.g.ent q hq)
      apart := fun e he m hm hem => by
        have a := eS ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
        have b := eF ⟨m.o, m.sure, A 0, whole⟩ (List.mem_map.2 ⟨m, hm, rfl⟩)
        have a' : sK.g.bo ≤ e.o := a
        have b' : m.o < sK.g.bo := b
        omega
      regs := fun x hx => by have := (rFol x hx).2; omega
      nodup := List.nodup_append.2 ⟨PP.nodup, PQ.nodup, fun a ha b hb e => dSF a ha (by rw [e]; exact hb)⟩
      ncond := fun x hx => by rw [PP.cond_old x (rFol x hx).2]; exact PQ.ncond x hx
      merge := MergeOK.of_apart (fun q hq e he => by
        have a := eS q hq
        have b := eF e he
        omega) (pairOK_of_noPNN _ _ PQ.norm.1) PP.lax PQ.lax }
  have L := copy_law (gul := gul) h7 PP.ok CP
  have TY := copyPost_tidy h7 ⟨PP.keys, PP.norm⟩ ⟨PQ.keys, PQ.norm⟩ PP.lax PQ.lax
  have b67 := L.bo_le
  have r67 := L.re_le
  have hth7 := L.th_new
  -- the view with no guard (the first conjunct of the core): the operand's rider form, the run of `p` with the
  -- need handed back riding, `+copy`
  have VT : (∀ l, l < s1.g.bo → (HoonMap.get s5.sofp l).isSome = true → (HoonMap.get s1.sofp l).isSome = true) →
      Total.VwTodo → Total.VwN s1 s7 lazG thG nex := fun hwas hT =>
    Total.VwN.pairTail (lazG := lazG) (lazP := lazP) (hQ hT)
      (PP.vw trivial hT PQ.ok hG5) (Total.VwG.copy PP.ok CP h7)
      b35 r35 PQ.entL
      (fun q hq => Or.inl (Nat.le_trans hK1 (pO ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1))
      hwas
      (fun r hr => (PQ.regs r hr).1)
      (fun r hr => Or.inl (Nat.le_trans hKr (NP.regs r hr).1))
      (fun e he => Nat.lt_of_lt_of_le (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)) hK5)
      (fun q hq _ e he heq => by
        have h1 := (pO ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1
        have h2 := eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
        have h3 : e.o < sK.g.bo := h2
        have h4 : sK.g.bo ≤ q.o := h1
        omega)
      (fun r hr => ⟨(rFol r hr).2, fun hm => dPF r hm hr⟩)
      b56 r56 PP.entL (PP.softWas hG5) (fun r hr => (PP.regs r hr).1)
      (fun F _ => Total.EntFar.of_noJmp PP.ok.sofp
        (PP.th_nojmp (PP.th_new.elim (fun h => NoJmp.of_ge PQ.ok h) (fun h => by rw [h]; exact hNJf))).blk
        PP.th_soft _)
  refine ⟨VT, hpre.same L.soft hp6, ?_, ?_, ?_⟩
  · exact
      { ok := L.ok
        shape := fun hS => L.shape (PP.shape (PQ.shape hS))
        celKeep := (PQ.celKeep.trans PP.celKeep b35).trans L.celKeep (by omega)
        parKeep := (PQ.parKeep.trans PP.parKeep b35).trans L.parKeep (by omega)
        entReg := L.entRegOf (by omega) (by omega)
          (EntReg.ofNew _ fun q hq => by have := eS q hq; omega) PQ.entReg
        celG := L.celG
        th_nojmp := fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7)
        born := fun hs => BornP.gateS PP.ok (by omega) (PP.bornAfter PQ.ok.lite PQ.bo_le (PQ.born hs)) L.soft
          L.edges (Or.inl hth7) (fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7))
        chain := fun hs =>
          (PP.chainAfter PQ.ok PQ.bo_le (PQ.chain hs) (fun hn _ => (PQ.own.th hn).lp)).then L.edges PP.ok L.ok
            (by omega) L.soft (fun t ht hn _ => by
              have e : t = _ := ht
              subst e
              exact (PP.toPostN0.ownTh PQ.own.th hn).lp)
        edges := fun hok =>
          have t5 := PQ.tgt (n := s1.g.bo) (T := fun t => t = thG.there) hok (Nat.le_refl _)
            ⟨Or.inr rfl, fun a => NoJmp.of_elt hok a⟩
          ((PQ.edges hok).seqT (PP.edges PQ.ok.elt) PQ.bo_le t5).seqT L.edges (by omega) (PP.tgt PQ.ok.elt PQ.bo_le t5)
        own := ⟨(PQ.own.old.trans PP.own.old b35).trans (Owns.sameF L.soft (L.bfr PP.ok CP) L.sofp) (by omega),
          fun _ => (Own.of_ge PP.ok hth7).same L.soft, L.ownG PP.ok CP⟩
        defs := (PQ.defs.trans PP.defs r35 (fun x hx h => by have := (NP.regs x h).1; omega)).trans L.defs
          (by omega) (fun x hx h => by
            rcases h with h | h
            · rcases (PP.regs x h).1 with a | a
              · omega
              · have := (NP.regs x a).1; omega
            · exact (PQ.regs x h).1.resolve_left (by omega))
        once := L.once
        bo_le := by omega
        re_le := by omega
        frame := fun o ho hl hne hnb => by
          rw [L.frame o (by omega) (fun q hq => by
              rcases (PQ.ent q hq).1 with h | ⟨e, he, heq⟩
              · omega
              · exact fun e' => hne e he (heq.trans e')), U56 o ho, PQ.frame o ho hl hne hnb]
        th_lax := fun h _ => absurd h (by omega)
        jumps := (PQ.jumps.trans PP.jumps PQ.bo_le (fun t ht h => by
            have h' : t = nexFol.th.there := h
            have h2 : nexFol.th.there = thG.there := PQ.th_new.resolve_left (by omega)
            exact h'.trans h2)).trans L.jumps (by omega) (fun t ht h => by
            have h' : t = nexSub.th.there := h
            have h0 : nexSub.th.there = nexFol.th.there := PP.th_new.resolve_left (by omega)
            have h2 : nexFol.th.there = thG.there := PQ.th_new.resolve_left (by omega)
            exact h'.trans (h0.trans h2))
        soft_keys := fun o ho h => by
          rw [L.soft]
          exact PP.soft_keys o (by omega) (PQ.soft_keys o ho h)
        soft_old := fun o ho hc => by rw [L.soft, so56 o (by omega), PQ.soft_old o ho hc]
        req_old := fun o ho c' hc' => PQ.req_old o ho c' (by rw [← so56 o (by omega), ← L.soft]; exact hc')
        sofp_old := fun l hl hc => by rw [L.sofp, sp56 l (by omega), PQ.sofp_old l hl hc]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k hk]
        keep := fun o b hb => by
          obtain ⟨b5, hb5, hpar5⟩ := PQ.keep o b hb
          obtain ⟨b6, hb6, hpar6⟩ := PP.keep o b5 hb5
          obtain ⟨b7, hb7, hpar7⟩ := L.keep o b6 hb6
          exact ⟨b7, hb7, hpar7.trans (hpar6.trans hpar5)⟩
        vw := fun _ hT _ hG1 => VT (PQ.softWas hG1) hT
        front := fun o b ho hb hne => by
          obtain ⟨K1, h1⟩ := PQ.front o b ho hb hne
          refine ⟨K1, ?_⟩
          rw [L.frame o (by omega) (fun q hq => by
              rcases (PQ.ent q hq).1 with h | ⟨e, he, heq⟩
              · omega
              · exact fun e' => hne e he (heq.trans e')), U56 o ho]
          exact h1
        th_args := L.th_args
        th_new := Or.inl (by omega)
        th_blk := L.th_blk
        ent := fun x hx => by
          obtain ⟨hex, e, he, heo⟩ := L.ent x hx
          refine ⟨?_, hex⟩
          rcases he with he | he
          · have := eS e he
            exact Or.inl (by omega)
          · rcases (PQ.ent e he).1 with h | ⟨e0, he0, h0⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨e0, he0, h0.trans heo⟩
        th_soft := by rw [L.soft]; exact PP.ok.soft_none hth7
        regs := fun r hr => by
          obtain ⟨hlt, h⟩ := L.regs r hr
          refine ⟨?_, hlt⟩
          rcases h with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inl (rSub r h).1
          · exact (rFol r h).1
        nodup := L.nodup
        ncond := L.ncond
        cond := fun k e h => by
          rcases L.cond k e h with h | ⟨hk, q, hq, htag⟩
          · rcases PP.cond k e h with h | ⟨hk, h⟩
            · exact PQ.cond k e h
            · rcases h with h | ⟨q, hq, ht⟩
              · exact Or.inr ⟨by omega, Or.inl h⟩
              · exact Or.inr ⟨by omega, Or.inl (pT q hq e.2 ht)⟩
          · rw [T56 q.o (by have := eF q hq; omega)] at htag
            rcases PQ.ent_tag q hq e.2 (Or.inl htag) with h | h
            · exact Or.inr ⟨by omega, Or.inl h⟩
            · exact Or.inr ⟨by omega, Or.inr h⟩
        tags := fun o ho => by rw [L.tags, T56 o (by omega), T35 o ho]
        ent_tag := fun x hx t ht => by
          obtain ⟨_, e, he, heo⟩ := L.ent x hx
          rw [← heo, L.tags, L.sofp] at ht
          rcases he with he | he
          · rcases PP.ent_tag e he t ht with h | ⟨q', hq', ht'⟩
            · exact Or.inl h
            · exact Or.inl (pT q' hq' t ht')
          · have hlt := eF e he
            have ht5 : HoonMap.get s5.g.tags e.o = some t ∨
                ∃ p, HoonMap.get s5.sofp e.o = some p ∧ HoonMap.get s5.g.tags p.o = some t := by
              rcases ht with ht | ⟨p, hp, ht⟩
              · exact Or.inl (by rw [← T56 _ (by omega)]; exact ht)
              · rw [sp56 _ hlt] at hp
                exact Or.inr ⟨p, hp, by rw [← T56 _ (PQ.ok.lab_lt hp)]; exact ht⟩
            exact PQ.ent_tag e he t ht5
        blk := fun o ho hb => by
          obtain ⟨x, hx, p, hp, hb⟩ := hb
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          rw [L.soft] at hb
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · exact (nSB o (by omega) (PP.blk o (by omega) ⟨x, he, p, hp, hb⟩)).elim
          · have hlt := eF x he
            rw [sp56 _ hlt] at hp
            rw [so56 _ (hFp x he p hp)] at hb
            exact PQ.blk o ho ⟨x, he, p, hp, hb⟩
        lax := TY.2
        norm := TY.1.2
        normB := copyPost_normB h7 PP.norm PQ.norm PP.normB PQ.normB
        keys := TY.1.1
        lab_new := fun x hx p hp => by
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · rcases PP.lab_new x he p hp with h | ⟨e, he', p', hp', hpo⟩
            · exact Or.inl (by omega)
            · have := (pS e he' p' hp').1
              exact Or.inl (by omega)
          · rw [sp56 _ (eF x he)] at hp
            exact PQ.lab_new x he p hp
        names := ((PQ.names).trans (PP.names) r35 b35
            (fun x hx h => absurd (NP.regs x h).1 (by omega))
            (fun ep hep ⟨q, hq, e⟩ => absurd (pO q hq).1 (by omega))).trans
            (copy_names h7 PP.ok CP (fun _ => False)) (by omega) (by omega)
            (fun x hx h => by
              rcases h with h | h
              · exact absurd (rSub x h).1 (by omega)
              · exact (rFol x h).1.resolve_left (by omega))
            (fun _ _ h => h.elim)
        fam := fun hG => copy_tail_fam (PQ.fam) (PP.fam) (fun _ _ => hPN hG) h7 PP.ok CP r35 r56
          (fun x hx => (rFol x hx).2)
          (fun e he => sp56 _ (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))) hG }
  · -- the class of the need handed back
    intro x hx
    cases hs : HoonMap.get s7.sofp x.o with
    | none => exact hE.blk _ _ hs
    | some p0 =>
      have hs6 : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hs]; rfl
      rcases copy_softs h7 PP.ok CP x hx hs6 with he | he
      · exact hE.mono s6 s7 x (gP x he) (by rw [L.sofp]) (fun p _ => by rw [L.soft])
      · have hlt := eF x he
        exact hE.mono s5 s7 x (gQ x he) (by rw [L.sofp, sp56 _ hlt])
          (fun p hp => by rw [L.soft, so56 _ (hFp x he p hp)])
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hO hF hR hS
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s1.g.re := fun l hl => (hN l hl).1
    -- the last step
    have hW6 : WOld w s6 (nexSub.laz :: nexFol.laz :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        have := (rSub x hm).1; omega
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
          · have h1 := (rSub x hx).1
            have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega,
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases (rFol x hx).1 with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
    obtain ⟨fc, stepA⟩ := L.run w subj f rs hW6 hN6 hRA6
    -- the premises of the run of `p`, the need of what came before riding
    have hRp : ∀ x ∈ (nexFol.laz, subj, fc) :: rs, ridesOn env.cod p x.1 x.2.1 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact ridesOn_of_rides env.cod p nexFol.laz subj hride
      · exact hR x hx
    have hW5 : WOld w s5 (lazP :: ((nexFol.laz, subj, fc) :: rs).map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        have := (NP.regs x hm).1; omega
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
        exact ⟨fun x hx => (rFol x hx).2, fun y hy => by have := eF y hy; omega⟩
      · obtain ⟨hr', he⟩ := hN l hl
        exact ⟨fun x hx => by have := hr' x hx; omega, fun y hy => by have := he y hy; omega⟩
    have hA5 : RidersApart ((lazP, A 0, whole) :: (nexFol.laz, subj, fc) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact dPF x hx hx'
          · have h1 := (NP.regs x hx).1
            have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega,
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases (rFol x hx).1 with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
    have hLA : LabApart s5 lazP (ridersE ((nexFol.laz, subj, fc) :: rs) ++ w.frames) := by
      intro q hq _ e he
      have hq1 := (pO q hq).1
      have eR : ridersE ((nexFol.laz, subj, fc) :: rs) = entries subj nexFol.laz fc ++ ridersE rs := by
        simp [ridersE]
      rw [eR] at he
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨q', hq', ho, _⟩ := entries_o he
          have := eF q' hq'; omega
        · simp only [ridersE, List.mem_flatMap] at he
          obtain ⟨r, hr, he⟩ := he
          obtain ⟨q', hq', ho, _⟩ := entries_o he
          have := (hN r.1 (List.mem_map_of_mem hr)).2 q' hq'; omega
      · have := (hW.frames e he).1; omega
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS (gul := gul) w s6 nexSub subj fc
          (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) :=
      EP w subj ((nexFol.laz, subj, fc) :: rs) fuel fc hW5 hN5 hA5 hLA hO hF hRp hS
    refine ⟨fc, fp, ?_⟩
    rw [← hpE]
    congr 1

/-- `pair_tailB_core` without the view of the tail (the statement that the callers read). -/
theorem pair_tailB (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 sK s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {lazP : Lazy LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned)
      (nexFol.laz.ents ++ lazP.ents) nexFol.th.there
      (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned))
    (hNJf : NoJmp s5 nexFol.th.there)
    (hK1 : s1.g.bo ≤ sK.g.bo) (hK5 : sK.g.bo ≤ s5.g.bo) (hKr : s1.g.re ≤ sK.g.re)
    (hFe : ∀ q ∈ entries (A 0) nexFol.laz whole, q.o < sK.g.bo)
    (hFp : ∀ q ∈ entries (A 0) nexFol.laz whole, ∀ p, HoonMap.get s5.sofp q.o = some p → p.o < sK.g.bo)
    (NP : NewNeed E sK s5 region lazP)
    (hPF : ∀ r ∈ lazyRegs lazP, r ∉ lazyRegs nexFol.laz)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPl : nexFol.th.there < s1.g.bo → noLax lazP.sure.ned = true)
    (hPN : FamG s1 lazG → GFree s5 lazP ∧ PendFam s5 lazP) :
    pre s7 ∧ PostN s1 s7 lazG thG region nex ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (lazG :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart ((lazG, A 0, whole) :: rs) →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero vp) =>
              KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) vp fP ((nexFol.laz, subj, fc) :: rs)
          | x => x)) :=
  (pair_tailB_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp p hp region (s1 := s1) (sK := sK) (s5 := s5) (s6 := s6) (s7 := s7) (lazG := lazG) (thG := thG) (lazP := lazP) (nexFol := nexFol) PQ hQ hNJf hK1 hK5 hKr hFe hFp NP hPF gQ hride hp5 (nexSub := nexSub) h6 (nex := nex) h7 hPl hPN).2

/-- **The view of the tail, with no guard**: from the base of the operand's rider form `hQ`, which may be a state with `re-gen` set back (there `StOK` and `GoalN` are false and the field `vw` of the law says nothing).  The one premise is `PQ.softWas`, the only place where the goal of the base is read. -/
theorem pair_tailB_vw (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 sK s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {lazP : Lazy LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned)
      (nexFol.laz.ents ++ lazP.ents) nexFol.th.there
      (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned))
    (hNJf : NoJmp s5 nexFol.th.there)
    (hK1 : s1.g.bo ≤ sK.g.bo) (hK5 : sK.g.bo ≤ s5.g.bo) (hKr : s1.g.re ≤ sK.g.re)
    (hFe : ∀ q ∈ entries (A 0) nexFol.laz whole, q.o < sK.g.bo)
    (hFp : ∀ q ∈ entries (A 0) nexFol.laz whole, ∀ p, HoonMap.get s5.sofp q.o = some p → p.o < sK.g.bo)
    (NP : NewNeed E sK s5 region lazP)
    (hPF : ∀ r ∈ lazyRegs lazP, r ∉ lazyRegs nexFol.laz)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPl : nexFol.th.there < s1.g.bo → noLax lazP.sure.ned = true)
    (hPN : FamG s1 lazG → GFree s5 lazP ∧ PendFam s5 lazP) :
    (∀ l, l < s1.g.bo → (HoonMap.get s5.sofp l).isSome = true → (HoonMap.get s1.sofp l).isSome = true) →
      Total.VwTodo → Total.VwN s1 s7 lazG thG nex :=
  (pair_tailB_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp p hp region (s1 := s1) (sK := sK) (s5 := s5) (s6 := s6) (s7 := s7) (lazG := lazG) (thG := thG) (lazP := lazP) (nexFol := nexFol) PQ hQ hNJf hK1 hK5 hKr hFe hFp NP hPF gQ hride hp5 (nexSub := nexSub) h6 (nex := nex) h7 hPl hPN).1

end Formalization.SkaModel.RunSpec
