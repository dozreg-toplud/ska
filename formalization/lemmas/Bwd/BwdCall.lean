import lemmas.Bwd.BwdSeven
import lemmas.Bwd.BwdFol
import lemmas.Bwd.BwdSure
import lemmas.Bwd.BwdPure
import lemmas.RunS.RunCallN

/-! # (BWD), part fourteen: the backward step at a direct call by arguments (track BWD, run two, 2026-12-22)

Task 1 (c) of run two: **the price of route (A) at a call, measured on one**: the direct call that is not soft
(`sof` of Hoon line 4019 false), toward a goal with a need, `mono` `|`, from the state before
`+need-ord-alloc-regs` (RN1's `call_core`, `RunS/RunCallN.lean`).  The forward proof is a stack of five
theorems, and each has a backward twin here:

* `pair_tail_bwd` (twin of `pair_tail`, `RunS/RunPair.lean`): the run from the block that `+copy` made returns
  only if the subject part returns in the reference.
* `past_bwdN` (twin of the (RUN) part of `past_thenN`, `RunS/RunPast.lean`): (RUN-BWD) through `+past`.
* `direct_tail_bwd` (twin of `direct_tail`, `RunS/RunDirect.lean`): then the formula part returns.
* `blockStep_call_none`, `call_block_some` (new facts about the run, `RunS/RunCall.lean` has only the case where
  the oracle answers): the block of a call returns only if the oracle answers.
* `call_mid_bwd`, `call_core_bwd` (twins of `call_mid`, `call_core`): then the callee returns in the reference:
  where the oracle answered, by the backward oracle; where the block crashed on entry because the subject lacks
  a part of the callee's need, by (SURE-T); where it crashed because a rider lacks a part, by (PURE-T).

Every twin takes the hypotheses of the forward theorem (to have its posts and its equation), the backward laws
of the parts, and COPIES from the forward proof the conditions of the state between (`WOld`, `NeedsOK`,
`RidersApart`) and the facts they are proved from: no lemma of RN1 states them.  The file is ASSEMBLED by
`B/r2/gen_call.py`, which takes the copied lines from RN1's files; the counts are in the report (section 11). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}

/-! ## 1. The run of the subject part toward the need of the call -/

set_option maxHeartbeats 1600000 in
/-- **The backward twin of `pair_tail`**: the run from the block that `+copy` made returns only if the subject
part returns in the reference. -/
theorem pair_tail_bwd (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s3 s5 s6 s7 : GenSf TM} (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region)
    {surQ surP : Sure LS} {thQ : Jmp}
    (hQr : ∀ r ∈ flattenNeed surQ.ned, s1.g.re ≤ r)
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re)
    (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPQ : ∀ r ∈ flattenNeed surP.ned, r ∉ flattenNeed surQ.ned)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true)
    {nexFol : NextL LS} (PQ : PostN s3 s5 (ofSure surQ) thQ region nexFol) (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hQl : thQ.there < s1.g.bo → noLax surQ.ned = true ∧ noLax surP.ned = true)
    (hXo : s1.g.bo ≤ thQ.there → noLax surP.ned = false → Own s3 thQ.there)
    (hXo' : s1.g.bo ≤ thQ.there → Own s3 thQ.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3)
    (bp : RunBwdLawNG (Ents E) pre rp env code sup p) :
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleX w.O code env.need → FitsS code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (RunNexS w s7 nex subj f (riders nex.th.there rs)).isSome = true →
      ∃ fuel, (nommF libT (A 0) code fuel w.trace subj p).isSome = true := by
  have noE : ∀ {sur : Sure LS} {x : Req}, x ∈ entries (A 0) (ofSure sur) whole → False := fun hx => by cases hx
  have noB : ∀ {s : GenSf TM} {sur : Sure LS} {o : Nat}, SoftBlk s (ofSure sur) o → False :=
    fun ⟨_, hy, _⟩ => noE hy
  have b13 := X.bo_le
  have r13 := X.re_le
  have b35 := PQ.bo_le
  have r35 := PQ.re_le
  -- the run of `p`
  have hG5 : GoalN s5 (ofSure surP) nexFol.th :=
    ⟨PQ.th_args, PQ.th_blk, PQ.th_soft, fun q hq => (noE hq).elim,
      fun r hr => by rw [lazyRegs_ofSure] at hr; have := (hPr r hr).2; omega,
      by rw [lazyRegs_ofSure]; exact hPn,
      fun r hr => by
        rw [lazyRegs_ofSure] at hr
        rw [PQ.cond_old r (hPr r hr).2]; exact hPc r hr,
      fun r hr => by
        rw [lazyRegs_ofSure] at hr
        exact PQ.defs r (hPr r hr).2 (fun h => by rw [lazyRegs_ofSure] at h; exact hPQ r hr h) (hPo r hr),
      ⟨fun h => (by
        by_cases h1 : s3.g.bo ≤ nexFol.th.there
        · exact PQ.own.th h1
        · have h' : nexFol.th.there = thQ.there := PQ.th_new.resolve_left h1
          by_cases hc : thQ.there < s1.g.bo
          · have h2 : noLax surP.ned = false := h
            rw [(hQl hc).2] at h2; cases h2
          · rw [h']; exact PQ.own.old.1 _ (by omega) (hXo (by omega) h)), fun q hq => (noE hq).elim⟩⟩
  obtain ⟨hp6, PP, EP, gP⟩ := hp (ofSure surP) nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5
    (Ents.ofSure E s5 surP) (StatPre.of_sure hPnorm hPlax)
  have b56 := PP.bo_le
  have r56 := PP.re_le
  -- where the entries and the registers are
  have eF : ∀ q ∈ entries (A 0) nexFol.laz whole, s3.g.bo ≤ q.o ∧ q.o < s5.g.bo := fun q hq => by
    refine ⟨?_, EntAt.lt PQ.ok (PQ.ent q hq).2⟩
    rcases (PQ.ent q hq).1 with h | ⟨e, he, _⟩
    · exact h
    · exact (noE he).elim
  have eS : ∀ q ∈ entries (A 0) nexSub.laz whole, s5.g.bo ≤ q.o := fun q hq => by
    rcases (PP.ent q hq).1 with h | ⟨e, he, _⟩
    · exact h
    · exact (noE he).elim
  have rFol : ∀ x ∈ lazyRegs nexFol.laz, s1.g.re ≤ x ∧ x < s5.g.re := fun x hx => by
    refine ⟨?_, (PQ.regs x hx).2⟩
    rcases (PQ.regs x hx).1 with h | h
    · omega
    · rw [lazyRegs_ofSure] at h; exact hQr x h
  have rSub : ∀ x ∈ lazyRegs nexSub.laz, s1.g.re ≤ x ∧ x < s6.g.re := fun x hx => by
    refine ⟨?_, (PP.regs x hx).2⟩
    rcases (PP.regs x hx).1 with h | h
    · omega
    · rw [lazyRegs_ofSure] at h; exact (hPr x h).1
  have dPF : ∀ x, x ∈ flattenNeed surP.ned → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PQ.regs x h2).1 with h | h
    · have := (hPr x h1).2; omega
    · rw [lazyRegs_ofSure] at h; exact hPQ x h1 h
  have dSF : ∀ x, x ∈ lazyRegs nexSub.laz → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PP.regs x h1).1 with h | h
    · have := (PQ.regs x h2).2; omega
    · rw [lazyRegs_ofSure] at h; exact dPF x h h2
  -- the frames of the two runs
  have U35 : ∀ o, o < s3.g.bo → (o = thQ.there → noLax surQ.ned = true) →
      HoonMap.get (unpM s5.g) o = HoonMap.get (unpM s3.g) o :=
    fun o ho hl => PQ.frame o ho hl (fun q hq => (noE hq).elim) (fun hb => noB hb)
  have U56 : ∀ o, o < s5.g.bo → (o = nexFol.th.there → noLax surP.ned = true) →
      HoonMap.get (unpM s6.g) o = HoonMap.get (unpM s5.g) o :=
    fun o ho hl => PP.frame o ho hl (fun q hq => (noE hq).elim) (fun hb => noB hb)
  -- the targets of the two runs are blocks of the call, or the sure needs hold no `%lax`
  have lQ : ∀ o, o < s1.g.bo → o = thQ.there → noLax surQ.ned = true := fun o ho h => (hQl (h ▸ ho)).1
  have lP : ∀ o, o < s1.g.bo → o = nexFol.th.there → noLax surP.ned = true := fun o ho h => by
    have h1 : nexFol.th.there < s1.g.bo := h ▸ ho
    have h2 : nexFol.th.there = thQ.there := PQ.th_new.resolve_left (by omega)
    exact (hQl (h2 ▸ h1)).2
  have so35 : ∀ o, o < s3.g.bo → HoonMap.get s5.soft o = HoonMap.get s3.soft o :=
    fun o ho => PQ.soft_old o ho (fun q hq => (noE hq).elim)
  have so56 : ∀ o, o < s5.g.bo → HoonMap.get s6.soft o = HoonMap.get s5.soft o :=
    fun o ho => PP.soft_old o ho (fun q hq => (noE hq).elim)
  have sp35 : ∀ o, o < s3.g.bo → HoonMap.get s5.sofp o = HoonMap.get s3.sofp o :=
    fun o ho => PQ.sofp_old o ho (fun q hq => (noE hq).elim)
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
      own2 := fun q hq => PP.own.old.1 _ (eF q hq).2 (PQ.own.g.ent q hq)
      once2 := fun x hx => PP.defs x (PQ.regs x hx).2 (fun h => by
        rw [lazyRegs_ofSure] at h
        rcases (PQ.regs x hx).1 with a | a
        · have := (hPr x h).2; omega
        · rw [lazyRegs_ofSure] at a; exact hPQ x h a) (PQ.once x hx)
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
  have L := copy_law h7 PP.ok CP
  have BP : RunBwdN env code sup p (ofSure surP) s5 s6 nexSub :=
    bp (ofSure surP) nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5 (Ents.ofSure E s5 surP)
      (StatPre.of_sure hPnorm hPlax)
  intro σ w subj rs f hW hN hRA hO hF hR hrun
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
      have := (rSub x hm).1; omega
    · rw [hl]; intro hm
      have := (rFol x hm).1; omega
    · exact hxl l hl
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
        have := (rFol x hx).1
        have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRA⟩⟩
  obtain ⟨fc, stepA⟩ := L.run w subj f rs hW6 hN6 hRA6
  -- the premises of the run of `p`, the need of `q` riding
  have hRp : ∀ x ∈ (nexFol.laz, subj, fc) :: rs, ridesOn env.cod p x.1 x.2.1 = true := fun x hx => by
    rw [List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact ridesOn_of_rides env.cod p nexFol.laz subj hride
    · exact hR x hx
  have hW5 : WOld w s5 (ofSure surP :: ((nexFol.laz, subj, fc) :: rs).map (·.1)) := by
    refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
    obtain ⟨hyo, hyr⟩ := hW.frames y hy
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨hx0, hxl⟩ := hyr x hx
    refine ⟨by omega, fun l hl => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with hl | hl | hl
    · rw [hl, lazyRegs_ofSure]; intro hm
      have := (hPr x hm).1; omega
    · rw [hl]; intro hm
      have := (rFol x hm).1; omega
    · exact hxl l hl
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
        have := (rFol x hx).1
        have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRA⟩⟩
  refine BP w subj ((nexFol.laz, subj, fc) :: rs) fc hW5 hN5 hA5 (fun q hq => (noE hq).elim) hO hF hRp ?_
  have e : RunNexS w s7 nex subj f (riders nex.th.there rs) =
      RunNexS w s6 nexSub subj fc (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs)) := stepA
  rw [← e]; exact hrun

/-! ## 2. Through `+past` -/

/-- **The backward twin of the (RUN) part of `past_thenN`**: (RUN-BWD) of a run toward a goal with a need holds
after `+past`. -/
theorem past_bwdN {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s4 s5 : GenSf TM} {nex0 nex : NextL LS}
    (nom : Nomm) (hoka : StOK sa)
    (P : PostN sa s4 laz th region nex0) (R : RunBwdN env code sup nm laz sa s4 nex0)
    (h : liftS (pastL env.cod nex0 nom region) s4 = some (nex, s5)) :
    RunBwdN env code sup nm laz sa s5 nex := by
  rcases pastL_cases _ _ _ _ _ _ _ P.ok.nodrop h with ⟨rfl, rfl, hc⟩ | ⟨he, hh, rfl, rfl⟩
  · exact R
  · obtain ⟨bk, hbk, hpar⟩ := P.th_blk
    have hbo := P.bo_le
    have hre := P.re_le
    have eo : ∀ q ∈ entries (A 0) nex0.laz whole, q.o < s4.g.bo := fun q hq => (P.ent q hq).2.lt P.ok
    intro σ w subj rs f hW hN hRA hLA hO hF hrd hrun
    have bR := hN.ridersE_lt hoka
    have rR := hN.sure_lt
    have key := RunNexS_past P.ok nex0 region P.th_args hbk hpar w subj f rs eo
      (fun q hq => by have := bR q hq; omega) (fun q hq => by have := (hW.frames q hq).1; omega)
      (List.pairwise_cons.1 hRA).2
      (fun r hr x hx hx' => by
        have a := rR r hr x hx
        rcases (P.regs x hx').1 with b | b
        · omega
        · exact (List.pairwise_cons.1 hRA).1 r hr x b (mem_lazyRegs.2 (Or.inl hx)))
    refine R w subj rs f hW hN hRA hLA hO hF hrd ?_
    rw [← key]; exact hrun

/-! ## 3. The ending shared by the paths of a direct call -/

set_option maxHeartbeats 1600000 in
/-- **The backward twin of `direct_tail`**: the run from the block that `+copy` made returns only if the subject
part returns in the reference, and, when it returns a product, the formula part returns. -/
theorem direct_tail_bwd (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (hq : RunLawNG (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) {surP : Sure LS}
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re) (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax surP.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax surP.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3)
    (bp : RunBwdLawNG (Ents E) pre rp env code sup p) (bq : RunBwdLawNG (Ents E) pre rq env code sup q) :
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleX w.O code env.need → FitsS code sup p subj → FitsS code sup q subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (∀ n vp, nommF libT (A 0) code n w.trace subj p = some (Tone.zero vp) →
        ridesOn env.cod q (ofSure surP) vp = true) →
      (RunNexS w sb nex subj f (riders nex.th.there rs)).isSome = true →
      ∃ n tp, nommF libT (A 0) code n w.trace subj p = some tp ∧
        ∀ vp, tp = Tone.zero vp → ∃ m, (nommF libT (A 0) code m w.trace subj q).isSome = true := by
  have hG3 : GoalN s3 (ofSure Sure.bunt) thA :=
    ⟨hta, htb, hts, fun x hx => (by cases hx), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      (by rw [lazyRegs_bunt]; exact List.nodup_nil), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      Once.bunt _, OwnG.ofSureNoLax _ _ rfl⟩
  -- the stage of `q`: compiled by its law, or not run
  obtain ⟨qe, hp4, PQ0, EQ0, gQ0, BQ0⟩ : ∃ qe : Nomm, pre s4 ∧ PostN s3 s4 (ofSure Sure.bunt) thA region nexFol0 ∧
      RunEqN env code sup qe (ofSure Sure.bunt) thA s3 s4 nexFol0 ∧ Ents E s4 nexFol0.laz ∧
      (safeFolFol q = false → RunBwdN env code sup q (ofSure Sure.bunt) s3 s4 nexFol0) := by
    by_cases hsf : safeFolFol q = true
    · rw [if_pos hsf] at h4
      have hz : zeroRun 1 (CGoalL.next (ofSure Sure.bunt) thA) s3 = some (nexFol0, s4) := by
        unfold zeroRun
        rw [if_neg (by decide), cms_bind_some _ (show liftS (simpleNextL (CGoalL.next (ofSure Sure.bunt) thA)) s3 =
          some (⟨ofSure Sure.bunt, thA⟩, s3) from rfl), if_pos rfl]
        exact h4
      obtain ⟨a, b, c, d⟩ := zero_next hE hpre env code 1 (ofSure Sure.bunt) thA region s3 s4 nexFol0 hz hp3 X.ok
        hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl)
      exact ⟨Nomm.n0 1, a, b, c, d, fun h => by rw [hsf] at h; cases h⟩
    · rw [if_neg hsf] at h4
      obtain ⟨a, b, c, d⟩ := hq (ofSure Sure.bunt) thA region s3 s4 nexFol0 h4 hp3 X.ok hG3 (Ents.ofSure E s3 _)
        (StatPre.of_sure trivial rfl)
      exact ⟨q, a, b, c, d, fun _ => bq (ofSure Sure.bunt) thA region s3 s4 nexFol0 h4 hp3 X.ok hG3
        (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl)⟩
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  obtain ⟨hpb, PP, gb, RUN, _, _⟩ := pair_tail env code hpre hE rp p hp region hlt1 X (surQ := Sure.bunt) (surP := surP)
    (fun r hr => by cases hr) hPr hPn hPc hPo (fun r _ hr' => by cases hr') hPnorm hPlax PQ gQ hride hp5 h6 h7
    (fun h => ⟨rfl, hAl h⟩) hAo hAo' hC3
  have BQ : safeFolFol q = false → RunBwdN env code sup q (ofSure Sure.bunt) s3 s5 nexFol :=
    fun h => past_bwdN p X.ok PQ0 (BQ0 h) h5
  intro σ w subj rs f hW hN hRA hO hFp hFq hRp hRq hrq hrun
  obtain ⟨n, hn⟩ := pair_tail_bwd env code hpre hE rp p hp region hlt1 X (surQ := Sure.bunt) (surP := surP)
    (fun r hr => by cases hr) hPr hPn hPc hPo (fun r _ hr' => by cases hr') hPnorm hPlax PQ gQ hride hp5 h6 h7
    (fun h => ⟨rfl, hAl h⟩) hAo hAo' hC3 bp w subj rs f hW hN hRA hO hFp hRp hrun
  obtain ⟨tp, hpv⟩ := Option.isSome_iff_exists.1 hn
  refine ⟨n, tp, hpv, fun vp hv => ?_⟩
  subst hv
  by_cases hsf : safeFolFol q = true
  · obtain ⟨m, r, hr⟩ := sff_returns code hsf w.trace subj
    exact ⟨m, by rw [hr]; rfl⟩
  · obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hN hRA (hO.fwd n) hFp hRp hn
    rw [hpv] at hE1
    have hE1' : RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (RunNexS w s5 nexFol subj fc (riders nexFol.th.there ((ofSure surP, vp, fP) :: rs))) := hE1
    have hlt : ∀ r ∈ flattenNeed surP.ned, ∀ y, y < s1.g.re → y ≠ r := fun r hr y hy he => by
      have := (hPr r hr).1; omega
    have hW3 : WOld w s3 (ofSure Sure.bunt :: (((ofSure surP, vp, fP) :: rs : List Rider).map (·.1))) :=
      ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
        obtain ⟨ho, hrg⟩ := hW.frames e he
        refine ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ?_⟩
        obtain ⟨hlt', hne⟩ := hrg r hr
        refine ⟨Nat.lt_of_lt_of_le hlt' X.re_le, fun l hl => ?_⟩
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with rfl | rfl | hl
        · intro hx; rw [lazyRegs_bunt] at hx; cases hx
        · intro hx; rw [lazyRegs_ofSure] at hx; exact hlt r hx r hlt' rfl
        · exact hne l hl⟩
    have hN3 : NeedsOK s3 (((ofSure surP, vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with rfl | hl
      · refine ⟨fun r hr => ?_, fun e he => by cases he⟩
        rw [lazyRegs_ofSure] at hr
        exact (hPr r hr).2
      · exact ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
          fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
    have hRA3 : RidersApart ((ofSure Sure.bunt, A 0, whole) :: (ofSure surP, vp, fP) :: rs) := by
      refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA⟩⟩
      · have hx : x ∈ lazyRegs (ofSure (Sure.bunt : Sure LS)) := hx
        rw [lazyRegs_bunt] at hx; cases hx
      · have hx : x ∈ lazyRegs (ofSure surP) := hx
        rw [lazyRegs_ofSure] at hx
        exact hlt x hx x ((hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx') rfl
    exact BQ (by simpa using hsf) w subj ((ofSure surP, vp, fP) :: rs) fc hW3 hN3 hRA3 (fun e he => by cases he) hO hFq
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hrq n vp hpv
        · exact hRq x hx)
      (by rw [← blur_isSome hE1']; exact hrun)

/-! ## 4. The block of a call returns only if the oracle answers -/

/-- The step of the block of a call when the oracle does not answer: no step (the twin of `blockStep_call`). -/
theorem blockStep_call_none (O : Oracle σ) (scry : Noun) (pl : Pole) (a : Bell) (v : List Nat) (d o t : Nat)
    (rqs : List Req) (st : σ) (regs m1 : Regs) (trace : Trace) (vs : List Noun)
    {md : Bool} (hpl : CallOp pl a v d md)
    (h : fills regs rqs = some m1) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a md vs trace scry = none) :
    blockStep O scry ⟨[], [pl], Termin.hop ⟨[], t⟩⟩ rqs st regs trace ⟨[], o⟩ = none := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, hv, hO, afterCall, finStep]
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    obtain ⟨x, hx, rfl⟩ : ∃ x, read s m1 = some x ∧ vs = [x] := by
      cases hx : read s m1 with
      | none => simp [List.mapM_cons, hx] at hv
      | some x =>
        simp [List.mapM_cons, List.mapM_nil, hx] at hv
        exact ⟨x, rfl, hv.symm⟩
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, hx, hO, afterCall, finStep]

set_option maxHeartbeats 1600000 in
/-- **The block of a direct call, every request at it honoured, returns only if the oracle answers the call**
on the arguments of the subject (the converse of `call_block`, `RunS/RunCall.lean`). -/
theorem call_block_some {s1 : GenSf TM} (hok : StOK s1) (out pro : Nat)
    (hpc : HoonMap.get s1.g.cond pro = none)
    (bl : Bell) (pl : Pole) (subNed : Need)
    {md : Bool} (hpl : CallOp pl bl (flattenNeed subNed) pro md)
    (hnl : ordNoLax (needToOrd subNed) = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA2 : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs))
    (hfx : fits subNed x = true) (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (hrun : (RunS w (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs))).isSome = true) :
    ∃ vals a, split (needToOrd subNed) x = some vals ∧ w.O.call w.st bl md vals w.trace (A 0) = some a := by
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA2).2
  have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hblk := call_blk (s1 := s1) out pro bl pl subNed hpl hpc hsc
  have eS : ∀ y, ((⟨0, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS 0 rs).map (atO y) =
      ⟨y, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS y rs := by
    intro y; rw [List.map_cons, ridersS_atO]; rfl
  -- the requests at the block: the need of the callee, then the sure parts of the riders
  have hfs : (fillNeed fP subNed x w.store).isSome = true := by rw [fillNeed_isSome]; exact hfx
  cases hm0 : fillNeed fP subNed x w.store with
  | none => rw [hm0] at hfs; cases hfs
  | some m0 =>
  have hsome := fills_ridersS_isSome s1.g.bo rs m0 hH
  cases hm1 : fills m0 (ridersS s1.g.bo rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : ∀ y, fills w.store (⟨y, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS y rs) = some m1 := by
    intro y
    rw [fills_cons, fillReq_nolook, hm0, Option.bind_some, ← ridersS_atO y s1.g.bo, fills_atO]
    exact hm1
  obtain ⟨vals, hsp, hrd0⟩ := fill_split fP subNed x w.store m0 hnl hnd hm0
  have noR : ∀ q ∈ ridersS s1.g.bo rs, ∀ r ∈ flattenNeed subNed, r ∉ flattenNeed q.sur.ned := by
    intro q hq r hr hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    exact (List.pairwise_cons.1 hRA2).1 rd hrd r (by rw [lazyRegs_ofSure]; exact hr) (mem_lazyRegs.2 (Or.inl hin))
  have hrd : (flattenNeed subNed).mapM (fun r => read r m1) = some vals := by
    rw [← hrd0]
    exact mapM_congr_mem (fun r hr => read_congr (fills_get _ _ _ hm1 r (fun q hq => noR q hq r hr)))
  have stepA : RunS w (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS w (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) ⟨[], s1.g.bo⟩
        ((⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ (L := [⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ riders s1.g.bo rs)
      (L' := [⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ (ridersS s1.g.bo rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s1 ([_] ++ riders s1.g.bo rs) = labs s1 ([_] ++ (ridersS s1.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  have hf : (((⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS s1.g.bo rs) ++ ridersE rs ++
        w.frames).filter (·.o == s1.g.bo) =
      ⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs := by
    rw [← eS, List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => Nat.ne_of_lt (hEl q hq)), filter_o_nil (fun q hq => Nat.ne_of_lt (hFl q hq)),
      List.append_nil, List.append_nil]
  rw [stepA, RunS_block w s1.g.bo _ _ hblk (hok.soft_none (Nat.le_refl _)), hf] at hrun
  cases hc : w.O.call w.st bl md vals w.trace (A 0) with
  | some a => exact ⟨vals, a, hsp, hc⟩
  | none =>
    rw [blockStep_call_none w.O (A 0) pl bl (flattenNeed subNed) pro s1.g.bo out
      (⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs)
      w.st w.store m1 w.trace vals hpl (hS1 _) hrd hc] at hrun
    cases hrun

/-! ## 5. The direct call that is not soft, from the block of the call on -/

set_option maxHeartbeats 1600000 in
/-- **The backward twin of `call_mid`**: the run of the code of a direct call that is not soft returns only if
the call returns in the reference.  `hob` is the backward oracle at the op of the call (the converse of
`CallNeedOK.oracle`); `hsT` is (SURE-T) of the callee, `hpT` is (PURE-T). -/
theorem call_mid_bwd (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun) (sup : Option Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (hq : RunLawNG (Ents E) pre rq env code sup q)
    (region : List Nat) {sa s1 s4 s5 s6 sb : GenSf TM} {M : Nat} (hok : StOK sa)
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOK env snd code b p q sup md bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) {out pro : Nat} (MID : CallMid sa M s1 out pro)
    (hun : ∀ r ∈ flattenNeed subNed, Unused s1 r) (hp1 : pre s1)
    (pl : Pole) (hpl : CallOp pl b (flattenNeed subNed) pro md)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 s1.g.bo⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) region)
        (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (bp : RunBwdLawNG (Ents E) pre rp env code sup p) (bq : RunBwdLawNG (Ents E) pre rq env code sup q)
    (hpT : Drv.PureOKT env code)
    (hsT : needSoft bNed (env.sure b) b.less = some false → Drv.SureAtT code b bNed)
    (hob : ∀ {σ : Type} (O : Oracle σ), OracleBwd O code env.need → ∀ st nb x vals t a, code b = some nb →
      SkaModel.Fits b.less x → split bNed x = some vals → O.call st b md vals t (A 0) = some a →
      ∃ m r, nommF libT (A 0) code m t x nb = some r) :
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (f : Form),
      WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs →
      OracleX w.O code env.need → FitsS code sup (Nomm.n2 p q (some (b, key))) subj →
      (∀ r ∈ rs, ridesOn env.cod (Nomm.n2 p q (some (b, key))) r.1 r.2.1 = true) →
      (RunNexS w sb nex subj f (riders nex.th.there rs)).isSome = true →
      ∃ fuel, (nommF libT (A 0) code fuel w.trace subj (Nomm.n2 p q (some (b, key)))).isSome = true := by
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
      (fun x hx => by have := (hreg x hx).2; omega) hpl region MID.nsoft
  have X : CallExt (rew s1 sa.g.re) s3 region := X0.rew (by omega)
  have hso3 : s3.soft = s1.soft := by rw [hs3]; rfl
  have hco3 : s3.g.cond = s1.g.cond := by rw [hs3]; rfl
  have hblk := call_blk (s1 := s1) out pro b pl subNed hpl hpc hsc
  rw [← hs3] at h4 hblk
  have hp3 : pre s3 := hpre.same hso3 hp1
  have hlax : laxIn false subNed = true := by
    rw [laxIn_ord, hord]; exact laxInO_noLax bNed hcn.nolax
  obtain ⟨hpb, PP, gb, RUN⟩ := direct_tail env code hpre hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X hp3 (thA := jmp0 s1.g.bo) rfl
    ⟨_, hblk, rfl⟩ (by rw [hso3]; exact hok1.soft_none (Nat.le_refl _))
    (surP := ⟨subNed, HoonSet.empty⟩)
    (fun r hr' => ⟨(hreg r hr').1, by have := (hreg r hr').2; have := X0.re_le; omega⟩) hnd
    (fun r hr' => by rw [hco3]; exact hsc r hr')
    (fun r hr' => by
      rw [hs3]
      exact (MID.nodef r (hreg r hr').1 (hreg r hr').2).emit _ (fun d hd => by
        rw [callOp_defs hpl _ d hd, unproxy_fix hpc]; have := (hreg r hr').2; omega))
    hnn hlax h4 h5 h6 h7
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (fun _ _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3)
    (fun _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)

  intro σ w subj rs f hW hN hRA' hO hF hR hrun
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  have hn2 : ∀ n, nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun s' =>
        tbind (nommF libT (A 0) code n w.trace subj q) fun _ =>
          (code b).bind fun nb => nommF libT (A 0) code n w.trace s' nb := fun _ => rfl
  have hh := hinted_direct env.cod p q b key
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sa.g.re := fun l hl => (hN l hl).1
  have hsofc := hcn.sof
  -- the world and the riders, old for the state `s1` with `re-gen` set back
  have hWr : WOld w (rew s1 sa.g.re) (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨by have := (hW.frames e he).1; show e.o < s1.g.bo; omega, (hW.frames e he).2⟩⟩
  have hNr : NeedsOK (rew s1 sa.g.re) (rs.map (·.1)) := fun l hl =>
    ⟨(hN l hl).1, fun e he => by have := (hN l hl).2 e he; show e.o < s1.g.bo; omega⟩
  have hW1 : WOld w s1 (rs.map (·.1)) :=
    ⟨fun k x hk => by have := hW.store k x hk; omega, fun e he =>
      ⟨by have := (hW.frames e he).1; omega, fun r hr' =>
        ⟨by have := ((hW.frames e he).2 r hr').1; omega, ((hW.frames e he).2 r hr').2⟩⟩⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun e he => by have := (hN l hl).2 e he; omega⟩
  have hrq : ∀ n vp, nommF libT (A 0) code n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (ofSure ⟨subNed, HoonSet.empty⟩) vp = true := fun n vp hpv => by
    rcases hsofc with hsd | ⟨_, _, hhq⟩
    · obtain ⟨xM, mM, tM, hfM, hnM⟩ := made_product hFp hpv
      have h1 := hen.sound (made p sup) bNed hsd xM mM tM vp hfM hnM
      rw [← hord, ← fits_ord] at h1
      exact ridesOn_parts env.cod q _ vp (hasParts_fits subNed vp h1)
    · simp [ridesOn, hhq]
  have hRp : ∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true :=
    fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr')
  have hRq : ∀ r ∈ rs, ridesOn env.cod q r.1 r.2.1 = true :=
    fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr')
  obtain ⟨n1, tp, hpv, hq'⟩ := direct_tail_bwd env code hpre hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X hp3 (thA := jmp0 s1.g.bo) rfl
    ⟨_, hblk, rfl⟩ (by rw [hso3]; exact hok1.soft_none (Nat.le_refl _))
    (surP := ⟨subNed, HoonSet.empty⟩)
    (fun r hr' => ⟨(hreg r hr').1, by have := (hreg r hr').2; have := X0.re_le; omega⟩) hnd
    (fun r hr' => by rw [hco3]; exact hsc r hr')
    (fun r hr' => by
      rw [hs3]
      exact (MID.nodef r (hreg r hr').1 (hreg r hr').2).emit _ (fun d hd => by
        rw [callOp_defs hpl _ d hd, unproxy_fix hpc]; have := (hreg r hr').2; omega))
    hnn hlax h4 h5 h6 h7
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (fun _ _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3)
    (fun _ => (Own.of_ge hok1 (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3) bp bq
    w subj rs f hWr hNr hRA' hO hFp hFq hRp hRq hrq hrun
  cases tp with
  | one x => exact ⟨n1 + 1, by rw [hn2, hpv]; rfl⟩
  | two x => exact ⟨n1 + 1, by rw [hn2, hpv]; rfl⟩
  | zero vp =>
    obtain ⟨n2, hq2⟩ := hq' vp rfl
    obtain ⟨tq, hqv⟩ := Option.isSome_iff_exists.1 hq2
    have hpv' := nommF_le libT (A 0) code (Nat.le_max_left n1 n2) w.trace subj p _ hpv
    have hqv' := nommF_le libT (A 0) code (Nat.le_max_right n1 n2) w.trace subj q _ hqv
    cases tq with
    | one x => exact ⟨max n1 n2 + 1, by rw [hn2, hpv', hqv']; rfl⟩
    | two x => exact ⟨max n1 n2 + 1, by rw [hn2, hpv', hqv']; rfl⟩
    | zero g =>
      have hbfit := hfit n1 w.trace vp hpv
      -- it is enough that the callee returns
      suffices hcal : ∃ m r, nommF libT (A 0) code m w.trace vp nb = some r by
        obtain ⟨m, r, hr⟩ := hcal
        refine ⟨max (max n1 n2) m + 1, ?_⟩
        rw [hn2, nommF_le libT (A 0) code (Nat.le_max_left _ m) w.trace subj p _ hpv',
          nommF_le libT (A 0) code (Nat.le_max_left _ m) w.trace subj q _ hqv']
        show ((code b).bind fun nb => nommF libT (A 0) code (max (max n1 n2) m) w.trace vp nb).isSome = true
        rw [hnb]
        show (nommF libT (A 0) code (max (max n1 n2) m) w.trace vp nb).isSome = true
        rw [nommF_le libT (A 0) code (Nat.le_max_right _ m) w.trace vp nb _ hr]; rfl
      -- the run from the block of the call returns: the forward equation of the two parts
      obtain ⟨fP, hE1⟩ := RUN w subj rs (max n1 n2) f hWr hNr hRA' (hO.fwd _) hFp hFq hfol hRp hRq (hrq _)
        (by rw [hpv', hqv']; rfl)
      rw [hpv', hqv'] at hE1
      have hE1' : RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (RunS w s3 (jmp0 s1.g.bo)
            (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs))) := hE1
      have hblkrun : (RunS w s3 (jmp0 s1.g.bo)
          (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, vp, fP) :: rs))).isSome = true := by
        rw [← blur_isSome hE1']; exact hrun
      cases hfx : fits subNed vp with
      | false =>
        -- the block crashes on entry: the subject lacks a part of the callee's need, and the callee crashes ((SURE-T))
        rcases hsofc with hsd | ⟨hns, _, _⟩
        · obtain ⟨xM, mM, tM, hfM, hnM⟩ := made_product hFp hpv
          have h1 := hen.sound (made p sup) bNed hsd xM mM tM vp hfM hnM
          rw [← hord, ← fits_ord, hfx] at h1
          cases h1
        · have h1 : hasPartsOrd bNed vp = false := by rw [← hord, ← fits_ord]; exact hfx
          obtain ⟨m, hm⟩ := hsT hns nb hnb vp hbfit h1 w.trace
          exact ⟨m, _, hm⟩
      | true =>
        by_cases hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true
        · -- every request at the block can be honoured: the oracle answered, and the backward oracle
          have hRA2 : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) :=
            List.pairwise_cons.2 ⟨fun y hy x hx hx' => by
              have hx : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx
              rw [lazyRegs_ofSure] at hx
              have := (hreg x hx).1
              have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega, hRA'⟩
          rw [hs3] at hblkrun
          obtain ⟨vals, a, hsp, hca⟩ := call_block_some hok1 out pro hpc b pl subNed hpl hnl hnd hsc w vp fP rs
            hW1 hN1 hRA2 hfx hH hblkrun
          exact hob w.O hO.bwd w.st nb vp vals w.trace a hnb hbfit (by rw [← hord]; exact hsp) hca
        · -- a rider lacks a part of its need: the call is not hinted, so the callee returns ((PURE-T))
          have hex : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false := by
            refine Classical.byContradiction fun hne => hH (fun y hy => ?_)
            cases hy' : hasParts y.1.sure y.2.1 with
            | true => rfl
            | false => exact (hne ⟨y, hy, hy'⟩).elim
          obtain ⟨y, hy, hyf⟩ := hex
          have hnh : hinted env.cod (Nomm.n2 p q (some (b, key))) = some false := by
            have := hR y hy
            simpa [ridesOn, hyf] using this
          obtain ⟨m, v, hv⟩ := hpT b nb (Or.inr (hinted_direct_cod env.cod p q b key hnh)) hnb vp hbfit w.trace
          exact ⟨m, _, hv⟩

/-! ## 6. Toward a goal with a need -/

/-- **(RUN-BWD) at the direct call that is not soft, toward a goal with a need, `mono` `|`** (the backward twin
of `call_core`), from the state `sa` before `+need-ord-alloc-regs`. -/
theorem call_core_bwd (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun) (sup : Option Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (hq : RunLawNG (Ents E) pre rq env code sup q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {sa s1 s4 s5 s6 sb : GenSf TM} {M : Nat}
    (hok : StOK sa) (hps : pre sa) (hG : GoalN sa laz th)
    {bNed : NeedOrd} {md : Bool} (hcn : CallNeedOK env snd code b p q sup md bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    (hnn : NoPNN subNed) {out pro : Nat} (KF : KerfPostS (rew sa M) s1 laz th out pro)
    (hun : ∀ r ∈ flattenNeed subNed, Unused s1 r)
    (pl : Pole) (hpl : CallOp pl b (flattenNeed subNed) pro md)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 s1.g.bo⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) region)
        (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (bp : RunBwdLawNG (Ents E) pre rp env code sup p) (bq : RunBwdLawNG (Ents E) pre rq env code sup q)
    (hpT : Drv.PureOKT env code)
    (hsT : needSoft bNed (env.sure b) b.less = some false → Drv.SureAtT code b bNed)
    (hob : ∀ {σ : Type} (O : Oracle σ), OracleBwd O code env.need → ∀ st nb x vals t a, code b = some nb →
      SkaModel.Fits b.less x → split bNed x = some vals → O.call st b md vals t (A 0) = some a →
      ∃ m r, nommF libT (A 0) code m t x nb = some r) :
    RunBwdN env code sup (Nomm.n2 p q (some (b, key))) laz sa sb nex := by
  have hp1 : pre s1 := hpre sa s1 (RecK.of_reqOld (sa := rew sa M) hok.softTop KF.soft_keys KF.req_old) hps
  intro σ w subj rs f hW hN hRA hLA hO hF hR hrun
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hWs : WOld w sa (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩⟩
  exact call_mid_bwd env snd code hc hen hpre hE rp rq p q b key sup hp hq region hok hcn
    hM hnd hreg hord hnn (CallMid.of_kerf KF (StOK_rew hok hM) hok hG.regs) hun hp1 pl hpl h4 h5 h6 h7
    bp bq hpT hsT hob w subj rs f hWs hN hRA' hO hF hR hrun

/-- The backward oracle at the op of a call on the registers of the callee's need (the converse of
`CallNeedOK.ofNeed`). -/
theorem callNeed_bwd {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} {bNed : NeedOrd}
    (hbn : env.need b = some bNed) {σ : Type} (O : Oracle σ) (hO : OracleBwd O code env.need) (st : σ) (nb : Nomm)
    (x : Noun) (vals : List Noun) (t : Trace) (a : Tone × σ) (hnb : code b = some nb)
    (hfit : SkaModel.Fits b.less x) (hv : split bNed x = some vals)
    (hc : O.call st b false vals t (A 0) = some a) : ∃ m r, nommF libT (A 0) code m t x nb = some r := by
  obtain ⟨m, r, hr, _⟩ := hO.args st b nb x vals t a hnb hfit (by rw [hbn]; exact hv) hc
  exact ⟨m, r, hr⟩

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms pair_tail_bwd
open Formalization.SkaModel.RunSpec in
#print axioms past_bwdN
open Formalization.SkaModel.RunSpec in
#print axioms direct_tail_bwd
open Formalization.SkaModel.RunSpec in
#print axioms call_block_some
open Formalization.SkaModel.RunSpec in
#print axioms call_mid_bwd
open Formalization.SkaModel.RunSpec in
#print axioms call_core_bwd
open Formalization.SkaModel.RunSpec in
#print axioms callNeed_bwd
