import lemmas.RunS.RunBorn
import lemmas.RunS.RunSix

/-! # The ending of a direct call toward a need with entries (track RN1, Opus 5.5, 2026-12-16)

`pair_tail` (`RunPair.lean`) and `direct_tail` (`RunDirect.lean`) take the need of the subject as a sure part
without entries.  A soft call hands the need of its callee to the subject part as ONE entry at a soft label of
its own (`+soft-bond`, Hoon line 5257): `softLaz` of `RunBorn.lean`.  The two theorems here are the same endings
for a need `lazP` with entries, all of them made since the state `s1` before the blocks of the call: at labels
and blocks at or above `bo-gen` of `s1`, whose bonds and heads are there too, whose tags end in the region of
the call.  The old blocks see nothing of them, so the frame facts are those of `pair_tail`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- **A run does not tell apart two lists of requests that do the same at every block** and that every soft
call reads the same. -/
theorem RunS_reqEqP {s : GenSf TM} (w : World σ) (j : Jmp) {L L' : List Req} (h : ReqEq L L')
    (hp : ∀ o, pend s (L ++ w.frames) o = pend s (L' ++ w.frames) o) : RunS w s j L = RunS w s j L' := by
  rw [RunS_eq, RunS_eq]
  congr 1
  exact runSoft_frame (fun _ => True) (fun _ _ => rfl) (fun o _ m => (h.append (ReqEq.refl w.frames)) o m)
    (fun o _ => (HSame.of_pend rfl rfl rfl (hp o)).same _ _)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) _ _ _ _ trivial

/-- What `pair_tailG` asks of the need `lazP` of the subject, in the state `s3` after the blocks of the call
from `s1`: its registers are new for `s1` and below `re-gen`, none twice, none a proxy; it is well formed; it is
in the class; every entry is at a label or block made since `s1`, whose bond and head are made since `s1`, and
whose tag ends in the region. -/
structure NewNeed (E : GenSf TM → Req → Prop) (s1 s3 : GenSf TM) (region : List Nat) (lazP : Lazy LS) : Prop where
  regs : ∀ r ∈ lazyRegs lazP, s1.g.re ≤ r ∧ r < s3.g.re
  nodup : (lazyRegs lazP).Nodup
  ncond : ∀ r ∈ lazyRegs lazP, HoonMap.get s3.g.cond r = none
  norm : NormA lazP
  keys : KeysOK lazP
  lax : laxOK lazP = true
  cls : Ents E s3 lazP
  ent : ∀ q ∈ entries (A 0) lazP whole, s1.g.bo ≤ q.o ∧ EntAt s3 q.o
  sofp : ∀ q ∈ entries (A 0) lazP whole, ∀ p, HoonMap.get s3.sofp q.o = some p → s1.g.bo ≤ p.o ∧
    ∀ e, HoonMap.get s3.soft p.o = some e → s1.g.bo ≤ e.head ∧ e.head < s3.g.bo
  tag : ∀ q ∈ entries (A 0) lazP whole, ∀ t, (HoonMap.get s3.g.tags q.o = some t ∨
    ∃ p, HoonMap.get s3.sofp q.o = some p ∧ HoonMap.get s3.g.tags p.o = some t) → region <:+ t

/-- A need without entries is new when its registers are. -/
theorem NewNeed.ofSure (E : GenSf TM → Req → Prop) {s1 s3 : GenSf TM} {region : List Nat} {surP : Sure LS}
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re) (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) : NewNeed E s1 s3 region (ofSure surP) where
  regs := fun r hr => by rw [lazyRegs_ofSure] at hr; exact hPr r hr
  nodup := by rw [lazyRegs_ofSure]; exact hPn
  ncond := fun r hr => by rw [lazyRegs_ofSure] at hr; exact hPc r hr
  norm := ⟨hPnorm, fun q hq => by cases hq⟩
  keys := keysOK_ofSure _
  lax := by simp [laxOK]; exact ⟨hPlax, fun x hx => by cases hx⟩
  cls := Ents.ofSure E s3 surP
  ent := fun q hq => by cases hq
  sofp := fun q hq => by cases hq
  tag := fun q hq => by cases hq

set_option maxHeartbeats 3200000 in
/-- **`pair_tail` toward a need of the subject with entries** (`NewNeed`): the run of `p` toward `lazP`, with
the need of `q` riding, and `+copy`. -/
theorem pair_tailG (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s3 s5 s6 s7 : GenSf TM} (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region)
    {surQ : Sure LS} {lazP : Lazy LS} {thQ : Jmp}
    (hQr : ∀ r ∈ flattenNeed surQ.ned, s1.g.re ≤ r)
    (NP : NewNeed E s1 s3 region lazP)
    (hPQ : ∀ r ∈ lazyRegs lazP, r ∉ flattenNeed surQ.ned)
    {nexFol : NextL LS} (PQ : PostN s3 s5 (ofSure surQ) thQ region nexFol) (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7)) :
    pre s7 ∧ (∀ (surG : Sure LS) (thG : Jmp), PostN s1 s7 (ofSure surG) thG region nex) ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleOK w.O code env.need → FitsS code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommF libT (A 0) code fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj p with
          | some (Tone.zero vp) =>
              RunNexS w s5 nexFol subj fc (riders nexFol.th.there ((lazP, vp, fP) :: rs))
          | x => x)) := by
  have noE : ∀ {sur : Sure LS} {x : Req}, x ∈ entries (A 0) (ofSure sur) whole → False := fun hx => by cases hx
  have noB : ∀ {s : GenSf TM} {sur : Sure LS} {o : Nat}, SoftBlk s (ofSure sur) o → False :=
    fun ⟨_, hy, _⟩ => noE hy
  have b13 := X.bo_le
  have r13 := X.re_le
  have b35 := PQ.bo_le
  have r35 := PQ.re_le
  have hok3 : StOK s3 := X.ok
  -- the entries of the need of the subject, in `s5`
  have pO : ∀ q ∈ entries (A 0) lazP whole, s1.g.bo ≤ q.o ∧ q.o < s3.g.bo := fun q hq =>
    ⟨(NP.ent q hq).1, (NP.ent q hq).2.lt hok3⟩
  have U35 : ∀ o, o < s3.g.bo → HoonMap.get (unpM s5.g) o = HoonMap.get (unpM s3.g) o :=
    fun o ho => PQ.frame o ho (fun q hq => (noE hq).elim) (fun hb => noB hb)
  have so35 : ∀ o, o < s3.g.bo → HoonMap.get s5.soft o = HoonMap.get s3.soft o :=
    fun o ho => PQ.soft_old o ho (fun q hq => (noE hq).elim)
  have sp35 : ∀ o, o < s3.g.bo → HoonMap.get s5.sofp o = HoonMap.get s3.sofp o :=
    fun o ho => PQ.sofp_old o ho (fun q hq => (noE hq).elim)
  have T35 := PQ.tags
  -- a soft label of an entry of `lazP` in `s5`: as in `s3`
  have pS : ∀ q ∈ entries (A 0) lazP whole, ∀ p, HoonMap.get s5.sofp q.o = some p →
      HoonMap.get s3.sofp q.o = some p ∧ s1.g.bo ≤ p.o ∧ p.o < s3.g.bo ∧
        HoonMap.get s5.soft p.o = HoonMap.get s3.soft p.o ∧ HoonMap.get s5.g.tags p.o = HoonMap.get s3.g.tags p.o ∧
        ∀ e, HoonMap.get s3.soft p.o = some e → s1.g.bo ≤ e.head ∧ e.head < s3.g.bo := fun q hq p hp => by
    rw [sp35 _ (pO q hq).2] at hp
    have hlt := hok3.lab_lt hp
    exact ⟨hp, (NP.sofp q hq p hp).1, hlt, so35 _ hlt, T35 _ hlt, (NP.sofp q hq p hp).2⟩
  have nSB : ∀ o, o < s1.g.bo → ¬ SoftBlk s5 lazP o := fun o ho ⟨q, hq, p, hp, h⟩ => by
    obtain ⟨_, h1, _, hso, _, hh⟩ := pS q hq p hp
    rcases h with h | ⟨e, he, h⟩
    · omega
    · rw [hso] at he
      have := (hh e he).1
      omega
  -- the tag of an entry of `lazP` in `s5` ends in the region
  have pT : ∀ q ∈ entries (A 0) lazP whole, ∀ t, (HoonMap.get s5.g.tags q.o = some t ∨
      ∃ p, HoonMap.get s5.sofp q.o = some p ∧ HoonMap.get s5.g.tags p.o = some t) → region <:+ t := by
    intro q hq t ht
    refine NP.tag q hq t ?_
    rcases ht with ht | ⟨p, hp, ht⟩
    · exact Or.inl (by rw [← T35 _ (pO q hq).2]; exact ht)
    · obtain ⟨hp3, _, _, _, ht3, _⟩ := pS q hq p hp
      exact Or.inr ⟨p, hp3, by rw [← ht3]; exact ht⟩
  -- the run of `p`
  have hG5 : GoalN s5 lazP nexFol.th :=
    ⟨PQ.th_args, PQ.th_blk, PQ.th_soft, fun q hq => by
      have ho := (pO q hq).2
      rcases (NP.ent q hq).2 with ⟨hb, hs⟩ | hl
      · exact Or.inl ⟨by rw [U35 _ ho]; exact hb, by rw [so35 _ ho]; exact hs⟩
      · exact Or.inr (by rw [sp35 _ ho]; exact hl),
      fun r hr => by have := (NP.regs r hr).2; omega,
      NP.nodup,
      fun r hr => by rw [PQ.cond_old r (NP.regs r hr).2]; exact NP.ncond r hr⟩
  have gP5 : Ents E s5 lazP := fun q hq =>
    hE.mono s3 s5 q (NP.cls q hq) (sp35 _ (pO q hq).2)
      (fun p hp => so35 _ (hok3.lab_lt hp))
  obtain ⟨hp6, PP, EP, gP⟩ := hp lazP nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5 gP5
    ⟨fun l hl => by rw [List.mem_singleton.1 hl]; exact NP.norm,
      fun l hl => by rw [List.mem_singleton.1 hl]; exact NP.keys,
      fun l hl => by rw [List.mem_singleton.1 hl]; exact NP.lax⟩
  have b56 := PP.bo_le
  have r56 := PP.re_le
  -- where the entries and the registers are
  have eF : ∀ q ∈ entries (A 0) nexFol.laz whole, s3.g.bo ≤ q.o ∧ q.o < s5.g.bo := fun q hq => by
    refine ⟨?_, EntAt.lt PQ.ok (PQ.ent q hq).2⟩
    rcases (PQ.ent q hq).1 with h | ⟨e, he, _⟩
    · exact h
    · exact (noE he).elim
  have eS : ∀ q ∈ entries (A 0) nexSub.laz whole, s5.g.bo ≤ q.o ∨ (s1.g.bo ≤ q.o ∧ q.o < s3.g.bo) :=
    fun q hq => by
      rcases (PP.ent q hq).1 with h | ⟨e, he, h⟩
      · exact Or.inl h
      · rw [← h]; exact Or.inr (pO e he)
  have fS : ∀ q ∈ entries (A 0) nexFol.laz whole, ∀ p, HoonMap.get s5.sofp q.o = some p → s3.g.bo ≤ p.o :=
    fun q hq p hp => by
      rcases PQ.lab_new q hq p hp with h | ⟨e, he, _⟩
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
    · exact (NP.regs x h).1
  have dPF : ∀ x, x ∈ lazyRegs lazP → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PQ.regs x h2).1 with h | h
    · have := (NP.regs x h1).2; omega
    · rw [lazyRegs_ofSure] at h; exact hPQ x h1 h
  have dSF : ∀ x, x ∈ lazyRegs nexSub.laz → x ∈ lazyRegs nexFol.laz → False := fun x h1 h2 => by
    rcases (PP.regs x h1).1 with h | h
    · have := (PQ.regs x h2).2; omega
    · exact dPF x h h2
  -- the frames of the two runs
  have U56 : ∀ o, o < s1.g.bo → HoonMap.get (unpM s6.g) o = HoonMap.get (unpM s5.g) o :=
    fun o ho => PP.frame o (by omega) (fun q hq h => by have := (pO q hq).1; omega) (nSB o ho)
  have so56 : ∀ o, o < s1.g.bo → HoonMap.get s6.soft o = HoonMap.get s5.soft o :=
    fun o ho => PP.soft_old o (by omega) (fun q hq p hp h => by
      have := (pS q hq p hp).2.1; omega)
  have sp56 : ∀ o, o < s5.g.bo → (∀ q ∈ entries (A 0) lazP whole, q.o ≠ o) →
      HoonMap.get s6.sofp o = HoonMap.get s5.sofp o := fun o ho h => PP.sofp_old o ho h
  have T56 := PP.tags
  -- the soft labels of the entries of `nexFol` in `s6`
  have spF : ∀ q ∈ entries (A 0) nexFol.laz whole, HoonMap.get s6.sofp q.o = HoonMap.get s5.sofp q.o :=
    fun q hq => sp56 _ (eF q hq).2 (fun e he h => by
      have := (pO e he).2; have := (eF q hq).1; omega)
  have soF : ∀ q ∈ entries (A 0) nexFol.laz whole, ∀ p, HoonMap.get s5.sofp q.o = some p →
      HoonMap.get s6.soft p.o = HoonMap.get s5.soft p.o := fun q hq p hp =>
    PP.soft_old p.o (PQ.ok.lab_lt hp) (fun e he p' hp' h => by
      have h1 := (pS e he p' hp').2.2.1
      have h2 := fS q hq p hp
      omega)
  -- an old block of `s5` at or above `bo-gen` of `s3` is no block of the bond or head of an entry of `lazP`
  have nSB3 : ∀ o, s3.g.bo ≤ o → ¬ SoftBlk s5 lazP o := fun o ho ⟨e, he, p, hp, h⟩ => by
    obtain ⟨_, _, h1, hso, _, hh⟩ := pS e he p hp
    rcases h with h | ⟨c, hc, h⟩
    · omega
    · rw [hso] at hc
      have := (hh c hc).2
      omega
  have U56F : ∀ o, s3.g.bo ≤ o → o < s5.g.bo → HoonMap.get (unpM s6.g) o = HoonMap.get (unpM s5.g) o :=
    fun o h1 h2 => PP.frame o h2 (fun e he h => by have := (pO e he).2; omega) (nSB3 o h1)
  have up56 : ∀ q ∈ entries (A 0) nexFol.laz whole, EntAt s6 q.o := fun q hq => by
    have h := (PQ.ent q hq).2
    have ho := (eF q hq).2
    rcases h with ⟨hb, hs⟩ | hl
    · refine Or.inl ⟨?_, PP.soft_keys q.o ho hs⟩
      rw [U56F q.o (eF q hq).1 ho]; exact hb
    · exact Or.inr (by rw [spF q hq]; exact hl)
  -- the last step
  have CP : CopyPre s6 nexSub nexFol.laz :=
    { goal := PP.goalN
      ent := fun q hq => up56 q hq
      apart := fun e he m hm hem => by
        have a := eS ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
        have b := eF ⟨m.o, m.sure, A 0, whole⟩ (List.mem_map.2 ⟨m, hm, rfl⟩)
        have a' : s5.g.bo ≤ e.o ∨ (s1.g.bo ≤ e.o ∧ e.o < s3.g.bo) := a
        have b' : s3.g.bo ≤ m.o ∧ m.o < s5.g.bo := b
        omega
      regs := fun x hx => by have := (rFol x hx).2; omega
      nodup := List.nodup_append.2 ⟨PP.nodup, PQ.nodup, fun a ha b hb e => dSF a ha (by rw [e]; exact hb)⟩
      ncond := fun x hx => by rw [PP.cond_old x (rFol x hx).2]; exact PQ.ncond x hx
      merge := MergeOK.of_apart (fun q hq e he => by
        have a := eS q hq
        have b := eF e he
        omega) (pairOK_of_noPNN _ _ PQ.norm.1) PP.lax PQ.lax }
  have L := copy_law h7 PP.ok CP
  have TY := copyPost_tidy h7 ⟨PP.keys, PP.norm⟩ ⟨PQ.keys, PQ.norm⟩ PP.lax PQ.lax
  have b67 := L.bo_le
  have r67 := L.re_le
  have hth7 := L.th_new
  refine ⟨hpre.same L.soft hp6, fun surG thG => ?_, ?_, ?_⟩
  · exact
      { ok := L.ok
        bo_le := by omega
        re_le := by omega
        frame := fun o ho _ _ => by
          rw [L.frame o (by omega) (fun q hq => by have := (eF q hq).1; omega), U56 o ho,
            U35 o (by omega), X.frame o ho]
        soft_keys := fun o ho h => by
          rw [L.soft]
          exact PP.soft_keys o (by omega) (PQ.soft_keys o (by omega) (by rw [X.soft_old o ho]; exact h))
        soft_old := fun o ho _ => by rw [L.soft, so56 o ho, so35 o (by omega), X.soft_old o ho]
        sofp_old := fun l hl _ => by
          rw [L.sofp, sp56 l (by omega) (fun q hq h => by have := (pO q hq).1; omega), sp35 l (by omega),
            X.sofp_old l hl]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k (by omega), X.cond_old k hk]
        keep := fun o b hb => by
          have ho := hlt1 _ (by rw [hb]; rfl)
          exact L.keep o b (by rw [U56 o ho, U35 o (by omega), X.frame o ho]; exact hb)
        th_args := L.th_args
        th_new := Or.inl (by omega)
        th_blk := L.th_blk
        ent := fun x hx => by
          obtain ⟨hex, e, he, heo⟩ := L.ent x hx
          refine ⟨Or.inl ?_, hex⟩
          rcases he with he | he
          · have := eS e he; omega
          · have := (eF e he).1; omega
        th_soft := by rw [L.soft]; exact PP.ok.soft_none hth7
        regs := fun r hr => by
          obtain ⟨hlt, h⟩ := L.regs r hr
          refine ⟨Or.inl ?_, hlt⟩
          rcases h with h | h | h
          · omega
          · exact (rSub r h).1
          · exact (rFol r h).1
        nodup := L.nodup
        ncond := L.ncond
        cond := fun k e h => by
          rcases L.cond k e h with h | ⟨hk, q, hq, htag⟩
          · rcases PP.cond k e h with h | ⟨hk, h⟩
            · rcases PQ.cond k e h with h | ⟨hk, h⟩
              · rcases X.cond k e h with h | ⟨hk, h⟩
                · exact Or.inl h
                · exact Or.inr ⟨hk, Or.inl h⟩
              · rcases h with h | ⟨q, hq, _⟩
                · exact Or.inr ⟨by omega, Or.inl h⟩
                · exact (noE hq).elim
            · rcases h with h | ⟨q, hq, ht⟩
              · exact Or.inr ⟨by omega, Or.inl h⟩
              · exact Or.inr ⟨by omega, Or.inl (pT q hq e.2 ht)⟩
          · refine Or.inr ⟨by omega, Or.inl ?_⟩
            rw [T56 q.o (eF q hq).2] at htag
            rcases PQ.ent_tag q hq e.2 (Or.inl htag) with h | ⟨q', hq', _⟩
            · exact h
            · exact (noE hq').elim
        tags := fun o ho => by rw [L.tags, T56 o (by omega), T35 o (by omega), X.tags o ho]
        ent_tag := fun x hx t ht => by
          obtain ⟨_, e, he, heo⟩ := L.ent x hx
          rw [← heo, L.tags, L.sofp] at ht
          refine Or.inl ?_
          rcases he with he | he
          · rcases PP.ent_tag e he t ht with h | ⟨q', hq', ht'⟩
            · exact h
            · exact pT q' hq' t ht'
          · have hlt := (eF e he).2
            have ht5 : HoonMap.get s5.g.tags e.o = some t ∨
                ∃ p, HoonMap.get s5.sofp e.o = some p ∧ HoonMap.get s5.g.tags p.o = some t := by
              rcases ht with ht | ⟨p, hp, ht⟩
              · exact Or.inl (by rw [← T56 _ hlt]; exact ht)
              · rw [spF e he] at hp
                exact Or.inr ⟨p, hp, by rw [← T56 _ (PQ.ok.lab_lt hp)]; exact ht⟩
            rcases PQ.ent_tag e he t ht5 with h | ⟨q', hq', _⟩
            · exact h
            · exact (noE hq').elim
        blk := fun o ho hb => by
          obtain ⟨x, hx, p, hp, hb⟩ := hb
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          rw [L.soft] at hb
          exfalso
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · exact nSB o ho (PP.blk o (by omega) ⟨x, he, p, hp, hb⟩)
          · rw [spF x he] at hp
            rw [soF x he p hp] at hb
            exact noB (PQ.blk o (by omega) ⟨x, he, p, hp, hb⟩)
        lax := TY.2
        norm := TY.1.2
        keys := TY.1.1
        lab_new := fun x hx p hp => by
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          refine Or.inl ?_
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · rcases PP.lab_new x he p hp with h | ⟨e, he', p', hp', hpo⟩
            · omega
            · have := (pS e he' p' hp').2.1; omega
          · rw [spF x he] at hp
            rcases PQ.lab_new x he p hp with h | ⟨e, he', _⟩
            · omega
            · exact (noE he').elim }
  · -- the class of the need handed back
    intro x hx
    cases hs : HoonMap.get s7.sofp x.o with
    | none => exact hE.blk _ _ hs
    | some p0 =>
      have hs6 : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hs]; rfl
      rcases copy_softs h7 PP.ok CP x hx hs6 with he | he
      · exact hE.mono s6 s7 x (gP x he) (by rw [L.sofp]) (fun p _ => by rw [L.soft])
      · exact hE.mono s5 s7 x (gQ x he) (by rw [L.sofp, spF x he])
          (fun p hp => by rw [L.soft, soF x he p hp])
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
    have hW5 : WOld w s5 (lazP :: ((nexFol.laz, subj, fc) :: rs).map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        have := (NP.regs x hm).1; omega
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
    have hA5 : RidersApart ((lazP, A 0, whole) :: (nexFol.laz, subj, fc) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact dPF x hx hx'
          · have h1 := (NP.regs x hx).1
            have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega,
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have := (rFol x hx).1
          have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRA⟩⟩
    have hLA : LabApart s5 lazP (ridersE ((nexFol.laz, subj, fc) :: rs) ++ w.frames) := by
      intro q hq _ e he
      have hq1 := (pO q hq).1
      have hq2 := (pO q hq).2
      have eR : ridersE ((nexFol.laz, subj, fc) :: rs) = entries subj nexFol.laz fc ++ ridersE rs := by
        simp [ridersE]
      rw [eR] at he
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨q', hq', ho, _⟩ := entries_o he
          have := (eF q' hq').1; omega
        · simp only [ridersE, List.mem_flatMap] at he
          obtain ⟨r, hr, he⟩ := he
          obtain ⟨q', hq', ho, _⟩ := entries_o he
          have := (hN r.1 (List.mem_map_of_mem hr)).2 q' hq'; omega
      · have := (hW.frames e he).1; omega
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS w s6 nexSub subj fc
          (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj p with
          | some (Tone.zero v) => KS w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) :=
      EP w subj ((nexFol.laz, subj, fc) :: rs) fuel fc hW5 hN5 hA5 hLA hO hF hRp hS
    refine ⟨fc, fp, ?_⟩
    have lhsE : RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj p with
          | some (Tone.zero v) => KS w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) := by
      rw [← hpE]
      congr 1
    rw [lhsE]
    obtain ⟨bk, hbk, hpar⟩ := PQ.th_blk
    have hnl : HoonMap.get s5.sofp nexFol.th.there = none := PQ.ok.not_label (by rw [hbk]; rfl)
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
        refine RunS_reqEqP w _ (riders_swap nexFol.th.there lazP vp fp nexFol.laz subj fc rs
          (fun x hx hx' => dPF x hx hx')) (fun o => ?_)
        simp only [riders_cons, List.append_assoc]
        have hh : (about vp nexFol.th.there lazP fp).filter (atBond s5 o) = [] ∨
            (about subj nexFol.th.there nexFol.laz fc).filter (atBond s5 o) = [] := by
          by_cases ho : o < s3.g.bo
          · refine Or.inr (atBond_nil fun q hq p hp => ?_)
            rw [about_eq] at hq
            rcases List.mem_cons.1 hq with rfl | hq
            · rw [hnl] at hp; cases hp
            · obtain ⟨q', hq', ho', _⟩ := entries_o hq
              rw [← ho'] at hp
              have := fS q' hq' p hp; omega
          · refine Or.inl (atBond_nil fun q hq p hp => ?_)
            rw [about_eq] at hq
            rcases List.mem_cons.1 hq with rfl | hq
            · rw [hnl] at hp; cases hp
            · obtain ⟨q', hq', ho', _⟩ := entries_o hq
              rw [← ho'] at hp
              have := (pS q' hq' p hp).2.2.1; omega
        exact pend_swap (s := s5) [] (about vp nexFol.th.there lazP fp)
          (about subj nexFol.th.there nexFol.laz fc) (riders nexFol.th.there rs ++ w.frames) o hh
      | _ => rfl

set_option maxHeartbeats 3200000 in
/-- **`direct_tail` toward a need of the subject with entries** (`NewNeed`).  `s1` is
the state before the blocks of the call and `s3` the state after them (`CallExt`), `thA` the block of the call,
`surP` the need of the call, with registers made since `s1`.  From the laws of `p` and `q`: the frame facts from
`s1`, and (RUN) in this form: the run from what `+copy` hands back is, when `p` returns `vp` and `q` returns,
the run from `thA` with the need of the call about `vp` and the riders; and the outcome of `p` or of `q`
otherwise.  The need of the call must be able to ride on the run of `q` (`hrq`). -/
theorem direct_tailG (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p) (hq : RunLawNG (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) {lazP : Lazy LS} (NP : NewNeed E s1 s3 region lazP)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ (∀ surG thG, PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleOK w.O code env.need → FitsS code sup p subj → FitsS code sup q subj →
      (safeFolFol q = true → ∀ m t r, nommF libT (A 0) code m t subj q = some r → ∃ g, r = Tone.zero g) →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (∀ vp, nommF libT (A 0) code n w.trace subj p = some (Tone.zero vp) →
        ridesOn env.cod q lazP vp = true) →
      (tbind (nommF libT (A 0) code n w.trace subj p) fun _ =>
        nommF libT (A 0) code n w.trace subj q).isSome = true →
      ∃ fP, RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero vp) => (match nommF libT (A 0) code n w.trace subj q with
              | some (Tone.zero _) => RunS w s3 thA (riders thA.there ((lazP, vp, fP) :: rs))
              | x => x)
          | x => x) := by
  have hG3 : GoalN s3 (ofSure Sure.bunt) thA :=
    ⟨hta, htb, hts, fun x hx => (by cases hx), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      (by rw [lazyRegs_bunt]; exact List.nodup_nil), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr)⟩
  -- the stage of `q`: compiled by its law, or not run, which is the model of `[%0 1]`
  obtain ⟨qe, hp4, PQ0, EQ0, gQ0, QF⟩ : ∃ qe : Nomm, pre s4 ∧ PostN s3 s4 (ofSure Sure.bunt) thA region nexFol0 ∧
      RunEqN env code sup qe (ofSure Sure.bunt) thA s3 s4 nexFol0 ∧ Ents E s4 nexFol0.laz ∧
      (∀ {σ : Type} (w : World σ) (subj : Noun) (rs' : List Rider) (fc : Form) (n : Nat) {s5' : GenSf TM}
          {nf : NextL LS}, RunEqN env code sup qe (ofSure Sure.bunt) thA s3 s5' nf →
        WOld w s3 (ofSure Sure.bunt :: rs'.map (·.1)) → NeedsOK s3 (rs'.map (·.1)) →
        RidersApart ((ofSure Sure.bunt, A 0, whole) :: rs') → OracleOK w.O code env.need → FitsS code sup q subj →
        (safeFolFol q = true → ∀ m t r, nommF libT (A 0) code m t subj q = some r → ∃ g, r = Tone.zero g) →
        (∀ x ∈ rs', ridesOn env.cod q x.1 x.2.1 = true) →
        (nommF libT (A 0) code n w.trace subj q).isSome = true →
        RunSpec.blur (RunNexS w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
            | some (Tone.zero _) => RunS w s3 thA (riders thA.there rs')
            | x => x)) := by
    by_cases hsf : safeFolFol q = true
    · rw [if_pos hsf] at h4
      have hz : zeroRun 1 (CGoalL.next (ofSure Sure.bunt) thA) s3 = some (nexFol0, s4) := by
        unfold zeroRun
        rw [if_neg (by decide), cms_bind_some _ (show liftS (simpleNextL (CGoalL.next (ofSure Sure.bunt) thA)) s3 =
          some (⟨ofSure Sure.bunt, thA⟩, s3) from rfl), if_pos rfl]
        exact h4
      obtain ⟨a, b, c, d⟩ := zero_next hE hpre env code 1 (ofSure Sure.bunt) thA region s3 s4 nexFol0 hz hp3 X.ok
        hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl)
      refine ⟨Nomm.n0 1, a, b, c, d, ?_⟩
      intro σ w subj rs' fc n s5' nf R5 hW hN hRA hO hFq hfol hR hSq
      have hz1 : nommF libT (A 0) code 1 w.trace subj (Nomm.n0 1) = some (Tone.zero subj) :=
        nommF_zero_some code 0 w.trace subj subj 1 (slot?_one subj)
      obtain ⟨f', hE0⟩ := R5 w subj rs' 1 fc hW hN hRA (fun e he => by cases he) hO ⟨Fits.simple code 1 subj, hFq.2⟩
        (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
      have hE' : RunSpec.blur (RunNexS w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommF libT (A 0) code 1 w.trace subj (Nomm.n0 1) with
            | some (Tone.zero u) => KS w s3 (CGoalL.next (ofSure Sure.bunt) thA) u f' rs'
            | r => r) := hE0
      rw [hz1] at hE'
      have hK := KS_none X.ok noneEq_bunt hta htb hts w subj f' rs'
        (fun e he r hr => ((hW.frames e he).2 r hr).1) hN
      cases hqv : nommF libT (A 0) code n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some r =>
        obtain ⟨g, rfl⟩ := hfol hsf n w.trace r hqv
        show _ = RunSpec.blur (RunS w s3 thA (riders thA.there rs'))
        rw [← hK]
        exact hE'
    · rw [if_neg hsf] at h4
      obtain ⟨a, b, c, d⟩ := hq (ofSure Sure.bunt) thA region s3 s4 nexFol0 h4 hp3 X.ok hG3 (Ents.ofSure E s3 _)
        (StatPre.of_sure trivial rfl)
      refine ⟨q, a, b, c, d, ?_⟩
      intro σ w subj rs' fc n s5' nf R5 hW hN hRA hO hFq hfol hR hSq
      obtain ⟨f', hE0⟩ := R5 w subj rs' n fc hW hN hRA (fun e he => by cases he) hO hFq hR hSq
      have hE' : RunSpec.blur (RunNexS w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
            | some (Tone.zero u) => KS w s3 (CGoalL.next (ofSure Sure.bunt) thA) u f' rs'
            | r => r) := hE0
      cases hqv : nommF libT (A 0) code n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some r =>
        rw [hqv] at hE'
        cases r with
        | zero u =>
          show _ = RunSpec.blur (RunS w s3 thA (riders thA.there rs'))
          rw [← KS_none X.ok noneEq_bunt hta htb hts w u f' rs' (fun e he r hr => ((hW.frames e he).2 r hr).1) hN]
          exact hE'
        | one x => exact hE'
        | two x => exact hE'
  -- `+past`, `p` toward the need of the call, `+copy`
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  obtain ⟨hpb, PP, gb, RUN⟩ := pair_tailG env code hpre hE rp p hp region hlt1 X (surQ := Sure.bunt)
    (fun r hr => by cases hr) NP (fun r _ hr' => by cases hr') PQ gQ hride hp5 h6 h7
  refine ⟨hpb, PP, gb, ?_⟩
  intro σ w subj rs n f hW hN hRA hO hFp hFq hfol hRp hRq hrq hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO hFp hRp hSp
  refine ⟨fP, ?_⟩
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommF libT (A 0) code n w.trace subj q).isSome = true := hS
      have hW3 : WOld w s3 (ofSure Sure.bunt :: (((lazP, vp, fP) :: rs : List Rider).map (·.1))) :=
        ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
          obtain ⟨ho, hrg⟩ := hW.frames e he
          refine ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ?_⟩
          obtain ⟨hlt', hne⟩ := hrg r hr
          refine ⟨Nat.lt_of_lt_of_le hlt' X.re_le, fun l hl => ?_⟩
          simp only [List.map_cons, List.mem_cons] at hl
          rcases hl with rfl | rfl | hl
          · intro hx; rw [lazyRegs_bunt] at hx; cases hx
          · intro hx; have := (NP.regs r hx).1; omega
          · exact hne l hl⟩
      have hN3 : NeedsOK s3 (((lazP, vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨fun r hr => (NP.regs r hr).2, fun e he => (NP.ent e he).2.lt X.ok⟩
        · exact ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
            fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
      have hRA3 : RidersApart ((ofSure Sure.bunt, A 0, whole) :: (lazP, vp, fP) :: rs) := by
        refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA⟩⟩
        · have hx : x ∈ lazyRegs (ofSure (Sure.bunt : Sure LS)) := hx
          rw [lazyRegs_bunt] at hx; cases hx
        · have := (NP.regs x hx).1
          have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
          omega
      have h2 := QF w subj ((lazP, vp, fP) :: rs) fc n EQ hW3 hN3 hRA3 hO hFq hfol (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hrq vp hpv
        · exact hRq x hx) hSq
      exact hE1.trans h2

end Formalization.SkaModel.RunSpec
