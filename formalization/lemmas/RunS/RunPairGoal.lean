import lemmas.RunS.RunPair

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The ending of a pair toward a goal with entries

Track RN1, round of 2026-12-16 (Fable).  `pair_tail` of `RunPair.lean` is the ending shared by the paths of
`[%2 p q info]`: the run of `p` toward a sure need, with the need that `q` handed back riding, then `+copy`.  It
is stated for a call, whose blocks stand between the goal and the two runs, so the need of the goal of `q` has
no entries.  A hint with a frame (Hoon lines 4298 to 4302) ends the same way,

```
=^  nex-toke  gen  $(nomm q.p.nomm, goal [%next (lazy-from-reg toke) ~ prol])
(copy nex-toke laz.nex-fol2)
```

but the need that rides is what the bracket of the hint handed back toward the goal of the hint, whose need may
have entries.  `pair_tailGoal` is `pair_tail` for that: from `PostN s1 s5 lazG thG` of what came before, to
`PostN s1 s7 lazG thG`, with the same equation.  The proof is that of `pair_tail`, with every fact about an
entry or a register of the need that rides passed through to the goal's need where `pair_tail` had none.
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

set_option maxHeartbeats 1600000 in
/-- **The run of `p` toward a sure need, with the need `nexFol` of what came before riding, and `+copy`**, when
what came before was a call toward a goal `[%next lazG thG]` from the state `s1` (`PQ`).  The registers of the
sure need `surP` are new for `s1`, below `re-gen` of `s5`, no proxies, and not in the need that rides. -/
theorem pair_tailGoal_core (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {surP : Sure LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned) nexFol.laz.ents
      nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed surP.ned))
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s5.g.re)
    (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s5.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s5 r)
    (hPF : ∀ r ∈ flattenNeed surP.ned, r ∉ lazyRegs nexFol.laz)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPl : nexFol.th.there < s1.g.bo → noLax surP.ned = true)
    (hPN : FamG s1 lazG → ∀ r ∈ flattenNeed surP.ned, NoFam s5 r) :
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
              RunNexS (gul := gul) w s5 nexFol subj fc (riders nexFol.th.there ((ofSure surP, vp, fP) :: rs))
          | x => x)) := by
  have noE : ∀ {sur : Sure LS} {x : Req}, x ∈ entries (A 0) (ofSure sur) whole → False := fun hx => by cases hx
  have noB : ∀ {s : GenSf TM} {sur : Sure LS} {o : Nat}, SoftBlk s (ofSure sur) o → False :=
    fun ⟨_, hy, _⟩ => noE hy
  have b35 := PQ.bo_le
  have r35 := PQ.re_le
  -- the run of `p`
  have hG5 : GoalN s5 (ofSure surP) nexFol.th :=
    ⟨PQ.th_args, PQ.th_blk, PQ.th_soft, fun q hq => (noE hq).elim,
      fun r hr => by rw [lazyRegs_ofSure] at hr; have := (hPr r hr).2; omega,
      by rw [lazyRegs_ofSure]; exact hPn,
      fun r hr => by
        rw [lazyRegs_ofSure] at hr
        exact hPc r hr,
      fun r hr => by rw [lazyRegs_ofSure] at hr; exact hPo r hr,
      ⟨fun h => (by
        by_cases hc : s1.g.bo ≤ nexFol.th.there
        · exact PQ.own.th hc
        · have h2 : noLax surP.ned = false := h
          rw [hPl (Nat.lt_of_not_le hc)] at h2; cases h2), fun q hq => (noE hq).elim⟩, CelG.ofSure _ PQ.celG.thC⟩
  obtain ⟨hp6, PP, EP, gP⟩ := hp (ofSure surP) nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5
    (Ents.ofSure E s5 surP) (StatPre.of_sure hPnorm hPlax hPnormB)
  have b56 := PP.bo_le
  have r56 := PP.re_le
  -- where the entries and the registers are
  have eF : ∀ q ∈ entries (A 0) nexFol.laz whole, True ∧ q.o < s5.g.bo :=
    fun q hq => ⟨trivial, EntAt.lt PQ.ok (PQ.ent q hq).2⟩
  have eS : ∀ q ∈ entries (A 0) nexSub.laz whole, s5.g.bo ≤ q.o := fun q hq => by
    rcases (PP.ent q hq).1 with h | ⟨e, he, _⟩
    · exact h
    · exact (noE he).elim
  have rFol : ∀ x ∈ lazyRegs nexFol.laz, (s1.g.re ≤ x ∨ x ∈ lazyRegs lazG) ∧ x < s5.g.re :=
    fun x hx => PQ.regs x hx
  have rSub : ∀ x ∈ lazyRegs nexSub.laz, s1.g.re ≤ x ∧ x < s6.g.re := fun x hx => by
    refine ⟨?_, (PP.regs x hx).2⟩
    rcases (PP.regs x hx).1 with h | h
    · omega
    · rw [lazyRegs_ofSure] at h; exact (hPr x h).1
  have dPF : ∀ x, x ∈ flattenNeed surP.ned → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => hPF x h1 h2
  have dSF : ∀ x, x ∈ lazyRegs nexSub.laz → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PP.regs x h1).1 with h | h
    · have := (PQ.regs x h2).2; omega
    · rw [lazyRegs_ofSure] at h; exact dPF x h h2
  -- the frames of the two runs
  have U56 : ∀ o, o < s1.g.bo → HoonMap.get (unpM s6.g) o = HoonMap.get (unpM s5.g) o :=
    fun o ho => PP.frame o (Nat.lt_of_lt_of_le ho PQ.bo_le) (fun h => hPl (h ▸ ho)) (fun q hq => (noE hq).elim)
      (fun hb => noB hb)
  have so56 : ∀ o, o < s5.g.bo → HoonMap.get s6.soft o = HoonMap.get s5.soft o :=
    fun o ho => PP.soft_old o ho (fun q hq => (noE hq).elim)
  have sp56 : ∀ o, o < s5.g.bo → HoonMap.get s6.sofp o = HoonMap.get s5.sofp o :=
    fun o ho => PP.sofp_old o ho (fun q hq => (noE hq).elim)
  have T35 := PQ.tags
  have T56 := PP.tags
  have up56 : ∀ o, EntAt s5 o → EntAt s6 o := fun o h => by
    have ho := h.lt PQ.ok
    rcases h with ⟨hb, hs⟩ | hl
    · refine Or.inl ⟨?_, PP.soft_keys o ho hs⟩
      obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨b', hb'', _⟩ := PP.keep o b hb'
      rw [hb'']; rfl
    · exact Or.inr (by rw [sp56 o ho]; exact hl)
  -- the last step
  have CP : CopyPre s6 nexSub nexFol.laz :=
    { goal := PP.goalN
      cel2 := fun q hq => PP.celKeep _ (eF q hq).2 (PQ.celG.entC q hq)
      par2 := fun q hq => PP.parKeep _ (eF q hq).2 (PQ.celG.entP q hq)
      own2 := fun q hq => PP.own.old.1 _ (eF q hq).2 (PQ.own.g.ent q hq)
      once2 := fun x hx => PP.defs x (PQ.regs x hx).2
        (fun h => by rw [lazyRegs_ofSure] at h; exact hPF x h hx) (PQ.once x hx)
      ent := fun q hq => up56 _ (PQ.ent q hq).2
      apart := fun e he m hm hem => by
        have a := eS ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
        have b := (eF ⟨m.o, m.sure, A 0, whole⟩ (List.mem_map.2 ⟨m, hm, rfl⟩)).2
        have a' : s5.g.bo ≤ e.o := a
        have b' : m.o < s5.g.bo := b
        omega
      regs := fun x hx => by have := (rFol x hx).2; omega
      nodup := List.nodup_append.2 ⟨PP.nodup, PQ.nodup, fun a ha b hb e => dSF a ha (by rw [e]; exact hb)⟩
      ncond := fun x hx => by rw [PP.cond_old x (rFol x hx).2]; exact PQ.ncond x hx
      merge := MergeOK.of_apart (fun q hq e he => by
        have a := eS q hq
        have b := (eF e he).2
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
    Total.VwN.pairTail (lazG := lazG) (lazP := ofSure surP)
      ((hQ hT).congrB (fun e => by
        show e ∈ nexFol.laz.ents ++ [] ↔ e ∈ nexFol.laz.ents
        rw [List.append_nil]) (fun r => Iff.rfl))
      (PP.vw trivial hT PQ.ok hG5) (Total.VwG.copy PP.ok CP h7)
      b35 r35 PQ.entL (fun q hq => by cases hq) hwas
      (fun r hr => (PQ.regs r hr).1)
      (fun r hr => Or.inl (hPr r (by rw [lazyRegs_ofSure] at hr; exact hr)).1)
      (fun e he => (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2)
      (fun q hq => by cases hq)
      (fun r hr => ⟨(rFol r hr).2, fun hm => dPF r (by rw [lazyRegs_ofSure] at hm; exact hm) hr⟩)
      b56 r56 PP.entL (PP.softWas hG5) (fun r hr => (PP.regs r hr).1)
      (fun F hfar5 => Total.EntFar.back PQ.ok (PostN0.finBackSure PP.toPostN0 PQ.th_blk)
        (fun e he p hp => by
          rw [sp56 e.o (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2] at hp
          exact hp)
        PP.th_new.symm hfar5)
  refine ⟨VT, hpre.same L.soft hp6, ?_, ?_, ?_⟩
  · exact
      { ok := L.ok
        shape := fun hS => L.shape (PP.shape (PQ.shape hS))
        celKeep := (PQ.celKeep.trans PP.celKeep b35).trans L.celKeep (by omega)
        parKeep := (PQ.parKeep.trans PP.parKeep b35).trans L.parKeep (by omega)
        entReg := L.entRegOf (by omega) (by omega)
          (EntReg.ofNew _ fun q hq => by have := eS q hq; omega) PQ.entReg
        celG := L.celG
        defs := (PQ.defs.trans PP.defs r35 (fun x hx h => by
            rw [lazyRegs_ofSure] at h; have := (hPr x h).1; omega)).trans L.defs (by omega) (fun x hx h => by
            rcases h with h | h
            · rcases (PP.regs x h).1 with a | a
              · omega
              · rw [lazyRegs_ofSure] at a; have := (hPr x a).1; omega
            · exact (PQ.regs x h).1.resolve_left (by omega))
        once := L.once
        th_nojmp := fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7)
        born := fun hs => BornP.gateS PP.ok (by omega) (PP.bornAfter PQ.ok.lite PQ.bo_le (PQ.born hs)) L.soft
          L.edges (Or.inl hth7) (fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7))
        chain := fun hs =>
          (PP.chainAfter PQ.ok PQ.bo_le (PQ.chain hs) (fun hn _ => (PQ.own.th hn).lp)).then L.edges PP.ok L.ok
            (by omega) L.soft (fun t ht hn _ => by
              have e : t = _ := ht
              subst e
              exact (PP.toPostN0.ownTh PQ.own.th hn).lp)
        own := ⟨(PQ.own.old.trans PP.own.old b35).trans (Owns.sameF L.soft (L.bfr PP.ok CP) L.sofp) (by omega),
          fun _ => (Own.of_ge PP.ok hth7).same L.soft, L.ownG PP.ok CP⟩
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
        edges := fun hok =>
          have t5 := PQ.tgt (n := s1.g.bo) (T := fun t => t = thG.there) hok (Nat.le_refl _)
            ⟨Or.inr rfl, fun a => NoJmp.of_elt hok a⟩
          ((PQ.edges hok).seqT (PP.edges PQ.ok.elt) PQ.bo_le t5).seqT L.edges (by omega) (PP.tgt PQ.ok.elt PQ.bo_le t5)
        soft_keys := fun o ho h => by
          rw [L.soft]
          exact PP.soft_keys o (by omega) (PQ.soft_keys o ho h)
        soft_old := fun o ho hc => by rw [L.soft, so56 o (by omega), PQ.soft_old o ho hc]
        req_old := PQ.req_old.trans (R2 := []) (ReqOld.of_eq (fun o ho => by rw [L.soft, so56 o ho])) PQ.bo_le
          PQ.re_le (fun r hr => Or.inr hr) (fun r hr => by cases hr)
        sofp_old := fun l hl hc => by rw [L.sofp, sp56 l (by omega), PQ.sofp_old l hl hc]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k hk]
        keep := fun o b hb => by
          obtain ⟨b5, hb5, hpar5⟩ := PQ.keep o b hb
          have ho5 : o < s5.g.bo := unpM_lt PQ.ok (by rw [hb5]; rfl)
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
            · rcases h with h | ⟨q, hq, _⟩
              · exact Or.inr ⟨by omega, Or.inl h⟩
              · exact (noE hq).elim
          · rw [T56 q.o (eF q hq).2] at htag
            rcases PQ.ent_tag q hq e.2 (Or.inl htag) with h | h
            · exact Or.inr ⟨by omega, Or.inl h⟩
            · exact Or.inr ⟨by omega, Or.inr h⟩
        tags := fun o ho => by rw [L.tags, T56 o (by omega), T35 o ho]
        ent_tag := fun x hx t ht => by
          obtain ⟨_, e, he, heo⟩ := L.ent x hx
          rw [← heo, L.tags, L.sofp] at ht
          rcases he with he | he
          · rcases PP.ent_tag e he t ht with h | ⟨q', hq', _⟩
            · exact Or.inl h
            · exact (noE hq').elim
          · have hlt := (eF e he).2
            have ht5 : HoonMap.get s5.g.tags e.o = some t ∨
                ∃ p, HoonMap.get s5.sofp e.o = some p ∧ HoonMap.get s5.g.tags p.o = some t := by
              rcases ht with ht | ⟨p, hp, ht⟩
              · exact Or.inl (by rw [← T56 _ hlt]; exact ht)
              · rw [sp56 _ hlt] at hp
                exact Or.inr ⟨p, hp, by rw [← T56 _ (PQ.ok.lab_lt hp)]; exact ht⟩
            exact PQ.ent_tag e he t ht5
        blk := fun o ho hb => by
          obtain ⟨x, hx, p, hp, hb⟩ := hb
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          rw [L.soft] at hb
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · exact (noB (PP.blk o (by omega) ⟨x, he, p, hp, hb⟩)).elim
          · have hlt := (eF x he).2
            rw [sp56 _ hlt] at hp
            rw [so56 _ (PQ.ok.lab_lt hp)] at hb
            exact PQ.blk o ho ⟨x, he, p, hp, hb⟩
        lax := TY.2
        norm := TY.1.2
        normB := copyPost_normB h7 PP.norm PQ.norm PP.normB PQ.normB
        keys := TY.1.1
        lab_new := fun x hx p hp => by
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · rcases PP.lab_new x he p hp with h | ⟨e, he', _⟩
            · exact Or.inl (by omega)
            · exact (noE he').elim
          · rw [sp56 _ (eF x he).2] at hp
            exact PQ.lab_new x he p hp
        names := ((PQ.names).trans (PP.names) r35 b35
            (fun x hx h => by rw [lazyRegs_ofSure] at h; exact absurd (hPr x h).1 (by omega))
            (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)).trans (copy_names h7 PP.ok CP (fun _ => False))
            (by omega) (by omega)
            (fun x hx h => by
              rcases h with h | h
              · exact absurd (rSub x h).1 (by omega)
              · exact (rFol x h).1.resolve_left (by omega))
            (fun _ _ h => h.elim)
        fam := fun hG => copy_tail_fam (PQ.fam) (PP.fam)
          (fun _ _ => ⟨fun x hx => hx.elim (fun h => hPN hG x h) (fun ⟨_, he, _⟩ => (by cases he)),
            fun _ he => (by cases he)⟩) h7 PP.ok CP r35 r56 (fun x hx => (rFol x hx).2)
          (fun e he => sp56 _ (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2) hG }
  · -- the class of the need handed back
    intro x hx
    cases hs : HoonMap.get s7.sofp x.o with
    | none => exact hE.blk _ _ hs
    | some p0 =>
      have hs6 : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hs]; rfl
      rcases copy_softs h7 PP.ok CP x hx hs6 with he | he
      · exact hE.mono s6 s7 x (gP x he) (by rw [L.sofp]) (fun p _ => by rw [L.soft])
      · have hlt := (eF x he).2
        exact hE.mono s5 s7 x (gQ x he) (by rw [L.sofp, sp56 _ hlt])
          (fun p hp => by rw [L.soft, so56 _ (PQ.ok.lab_lt hp)])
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
    -- the premises of the run of `p`, the need of `q` riding
    have hRp : ∀ x ∈ (nexFol.laz, subj, fc) :: rs, ridesOn env.cod p x.1 x.2.1 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact ridesOn_of_rides env.cod p nexFol.laz subj hride
      · exact hR x hx
    have hW5 : WOld w s5 (ofSure surP :: ((nexFol.laz, subj, fc) :: rs).map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl, lazyRegs_ofSure]; intro hm
        have := (hPr x hm).1; omega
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
    have hA5 : RidersApart ((ofSure surP, A 0, whole) :: (nexFol.laz, subj, fc) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rw [lazyRegs_ofSure] at hx
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact dPF x hx hx'
          · have h1 := (hPr x hx).1
            have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega,
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases (rFol x hx).1 with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS (gul := gul) w s6 nexSub subj fc
          (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next (ofSure surP) nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) :=
      EP w subj ((nexFol.laz, subj, fc) :: rs) fuel fc hW5 hN5 hA5 (fun q hq => (noE hq).elim) hO hF hRp hS
    refine ⟨fc, fp, ?_⟩
    have lhsE : RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next (ofSure surP) nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) := by
      rw [← hpE]
      congr 1
    rw [lhsE]
    obtain ⟨bk, hbk, hpar⟩ := PQ.th_blk
    cases hpv : nommA libT gul ans fuel w.trace subj p with
    | none => rfl
    | some tp =>
      cases tp with
      | zero vp =>
        show RunSpec.blur (RunS (gul := gul) w s5 nexFol.th (about vp nexFol.th.there (ofSure surP) fp ++
            riders nexFol.th.there ((nexFol.laz, subj, fc) :: rs))) =
          RunSpec.blur (RunS (gul := gul) w s5 nexFol.th (about subj nexFol.th.there nexFol.laz fc ++
            riders nexFol.th.there ((ofSure surP, vp, fp) :: rs)))
        congr 1
        rw [← riders_cons, ← riders_cons]
        refine RunS_reqEq w _ (riders_swap nexFol.th.there (ofSure surP) vp fp nexFol.laz subj fc rs
          (fun x hx hx' => by rw [lazyRegs_ofSure] at hx; exact dPF x hx hx')) ?_
        have z : labs s5 (about vp nexFol.th.there (ofSure surP) fp) = [] :=
          labs_nil_of (fun q hq => by
            have hq' : q = ⟨nexFol.th.there, surP, vp, fp⟩ := by simpa [about, entries, ofSure] using hq
            rw [hq']
            exact PQ.ok.not_label (by rw [hbk]; rfl))
        simp only [riders_cons, labs_append, z, List.nil_append]
      | _ => rfl

/-- `pair_tailGoal_core` without the view of the tail (the statement that the callers read). -/
theorem pair_tailGoal (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {surP : Sure LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned) nexFol.laz.ents
      nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed surP.ned))
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s5.g.re)
    (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s5.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s5 r)
    (hPF : ∀ r ∈ flattenNeed surP.ned, r ∉ lazyRegs nexFol.laz)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPl : nexFol.th.there < s1.g.bo → noLax surP.ned = true)
    (hPN : FamG s1 lazG → ∀ r ∈ flattenNeed surP.ned, NoFam s5 r) :
    pre s7 ∧ PostN s1 s7 lazG thG region nex ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (lazG :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart ((lazG, A 0, whole) :: rs) →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero vp) =>
              RunNexS (gul := gul) w s5 nexFol subj fc (riders nexFol.th.there ((ofSure surP, vp, fP) :: rs))
          | x => x)) :=
  (pair_tailGoal_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp p hp region (s1 := s1) (s5 := s5) (s6 := s6) (s7 := s7) (lazG := lazG) (thG := thG) (surP := surP) (nexFol := nexFol) PQ hQ hPr hPn hPc hPo hPF hPnorm hPlax hPnormB gQ hride hp5 (nexSub := nexSub) h6 (nex := nex) h7 hPl hPN).2

/-- **The view of the tail, with no guard**: from the base of the operand's rider form `hQ`, which may be a state with `re-gen` set back (there `StOK` and `GoalN` are false and the field `vw` of the law says nothing).  The one premise is `PQ.softWas`, the only place where the goal of the base is read. -/
theorem pair_tailGoal_vw (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {surP : Sure LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned) nexFol.laz.ents
      nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed surP.ned))
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s5.g.re)
    (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s5.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s5 r)
    (hPF : ∀ r ∈ flattenNeed surP.ned, r ∉ lazyRegs nexFol.laz)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPl : nexFol.th.there < s1.g.bo → noLax surP.ned = true)
    (hPN : FamG s1 lazG → ∀ r ∈ flattenNeed surP.ned, NoFam s5 r) :
    (∀ l, l < s1.g.bo → (HoonMap.get s5.sofp l).isSome = true → (HoonMap.get s1.sofp l).isSome = true) →
      Total.VwTodo → Total.VwN s1 s7 lazG thG nex :=
  (pair_tailGoal_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp p hp region (s1 := s1) (s5 := s5) (s6 := s6) (s7 := s7) (lazG := lazG) (thG := thG) (surP := surP) (nexFol := nexFol) PQ hQ hPr hPn hPc hPo hPF hPnorm hPlax hPnormB gQ hride hp5 (nexSub := nexSub) h6 (nex := nex) h7 hPl hPN).1

end Formalization.SkaModel.RunSpec
