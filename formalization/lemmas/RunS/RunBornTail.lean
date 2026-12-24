import lemmas.RunS.RunEpiBorn
import lemmas.RunS.RunChainBorn
import lemmas.RunS.RunBorn
import lemmas.RunS.RunSix
import lemmas.RunS.RunFamBorn
import lemmas.RunS.RunVwCopy
import lemmas.RunS.RunVwBorn
import lemmas.RunS.RunCallVw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- **A run does not tell apart two lists of requests that do the same at every block** and that every soft
call reads the same. -/
theorem RunS_reqEqP {s : GenSf TM} (w : World σ) (j : Jmp) {L L' : List Req} (h : ReqEq L L')
    (hp : ∀ o, pend s (L ++ w.frames) o = pend s (L' ++ w.frames) o) : RunS (gul := gul) w s j L = RunS (gul := gul) w s j L' := by
  rw [RunS_eq, RunS_eq]
  congr 1
  exact runSoft_frame (fun _ => True) (fun _ _ => rfl) (fun o _ m => (h.append (ReqEq.refl w.frames)) o m)
    (fun o _ => (HSame.of_pend rfl rfl rfl (hp o)).same _ _)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) _ _ _ _ trivial

/-- A label at or above the main label of a born call is no block (run 46). -/
theorem celLab_bornS_ge {s1 : GenSf TM} (hok : StOK s1) (B : Blob) (c : SoftCall) (region : List Nat) {o : Nat}
    (ho : s1.g.bo + 4 ≤ o) : CelLab (bornS s1 B c region) o := fun b hb => by
  rw [bornS_blocks, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb
  exact absurd (hok.lab _ b hb).1 (by omega)

/-- A label at or above the main label of a born call is no block (run 47). -/
theorem noPar_bornS_ge {s1 : GenSf TM} (hok : StOK s1) (B : Blob) (c : SoftCall) (region : List Nat) {o : Nat}
    (ho : s1.g.bo + 4 ≤ o) : NoPar (bornS s1 B c region) o := fun b hb => by
  rw [bornS_blocks, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb
  exact absurd (hok.lab _ b hb).1 (by omega)

/-- The head of a born call is a hop block: it is guarded (run 46). -/
theorem celLab_bornS_head (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat) :
    CelLab (bornS s1 B c region) (s1.g.bo + 3) :=
  CelLab.of_get (b := hopB (s1.g.bo + 2)) (by rw [bornS_blocks, if_pos rfl]) opsCel_nil

/-- What `pair_tailG` asks of the need `lazP` of the subject, in the state `s3` after the blocks of the call
from `s1`: its registers are new for `s1` and below `re-gen`, none twice, none a proxy; it is well formed; it is
in the class; every entry is at a label or block made since `s1`, whose bond and head are made since `s1`, and
whose tag ends in the region. -/
structure NewNeed (E : GenSf TM → Req → Prop) (s1 s3 : GenSf TM) (region : List Nat) (lazP : Lazy LS) : Prop where
  cel : ∀ q ∈ entries (A 0) lazP whole, CelLab s3 q.o
  par : ∀ q ∈ entries (A 0) lazP whole, NoPar s3 q.o
  regs : ∀ r ∈ lazyRegs lazP, s1.g.re ≤ r ∧ r < s3.g.re
  nodup : (lazyRegs lazP).Nodup
  ncond : ∀ r ∈ lazyRegs lazP, HoonMap.get s3.g.cond r = none
  norm : NormA lazP
  normB : NormB lazP
  keys : KeysOK lazP
  lax : laxOK lazP = true
  cls : Ents E s3 lazP
  ent : ∀ q ∈ entries (A 0) lazP whole, s1.g.bo ≤ q.o ∧ EntAt s3 q.o
  sofp : ∀ q ∈ entries (A 0) lazP whole, ∀ p, HoonMap.get s3.sofp q.o = some p → s1.g.bo ≤ p.o ∧
    ∀ e, HoonMap.get s3.soft p.o = some e → s1.g.bo ≤ e.head ∧ e.head < s3.g.bo
  tag : ∀ q ∈ entries (A 0) lazP whole, ∀ t, (HoonMap.get s3.g.tags q.o = some t ∨
    ∃ p, HoonMap.get s3.sofp q.o = some p ∧ HoonMap.get s3.g.tags p.o = some t) → region <:+ t
  once : Once s3 lazP
  own : ∀ q ∈ entries (A 0) lazP whole, Own s3 q.o

/-- A need without entries is new when its registers are. -/
theorem NewNeed.ofSure (E : GenSf TM → Req → Prop) {s1 s3 : GenSf TM} {region : List Nat} {surP : Sure LS}
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re) (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned) : NewNeed E s1 s3 region (ofSure surP) where
  once := fun r hr => by rw [lazyRegs_ofSure] at hr; exact hPo r hr
  regs := fun r hr => by rw [lazyRegs_ofSure] at hr; exact hPr r hr
  nodup := by rw [lazyRegs_ofSure]; exact hPn
  ncond := fun r hr => by rw [lazyRegs_ofSure] at hr; exact hPc r hr
  norm := ⟨hPnorm, fun q hq => by cases hq⟩
  normB := ⟨hPnormB, fun e he => by cases he⟩
  keys := keysOK_ofSure _
  lax := by simp [laxOK]; exact ⟨hPlax, fun x hx => by cases hx⟩
  cls := Ents.ofSure E s3 surP
  cel := fun q hq => by cases hq
  par := fun q hq => by cases hq
  ent := fun q hq => by cases hq
  sofp := fun q hq => by cases hq
  tag := fun q hq => by cases hq
  own := fun q hq => by cases hq

set_option maxHeartbeats 3200000 in
/-- **`pair_tail` toward a need of the subject with entries** (`NewNeed`): the run of `p` toward `lazP`, with
the need of `q` riding, and `+copy`. -/
theorem pair_tailG (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s3 s5 s6 s7 : GenSf TM} (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region)
    {surQ : Sure LS} {lazP : Lazy LS} {thQ : Jmp}
    (hQr : ∀ r ∈ flattenNeed surQ.ned, s1.g.re ≤ r)
    (NP : NewNeed E s1 s3 region lazP)
    (hPQ : ∀ r ∈ lazyRegs lazP, r ∉ flattenNeed surQ.ned)
    {nexFol : NextL LS} (PQ : PostN s3 s5 (ofSure surQ) thQ region nexFol) (hGQ : GoalN s3 (ofSure surQ) thQ)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hQl : thQ.there < s1.g.bo → noLax surQ.ned = true ∧ noLax lazP.sure.ned = true)
    (hXo : s1.g.bo ≤ thQ.there → noLax lazP.sure.ned = false → Own s3 thQ.there)
    (hXo' : s1.g.bo ≤ thQ.there → Own s3 thQ.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3)
    (hNJq : NoJmp s3 thQ.there) :
    pre s7 ∧ (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (thQ.there < s1.g.bo → thQ.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thQ.there → NoJmp s3 thQ.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thQ.there) →
      (FamXL s1 s3 (ofSure surG) (ofSure surQ) lazP) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) lazP.ents thQ.there
          (flattenNeed surQ.ned ++ flattenNeed lazP.sure.ned)) →
      PostN s1 s7 (ofSure surG) thG region nex) ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero vp) =>
              RunNexS (gul := gul) w s5 nexFol subj fc (riders nexFol.th.there ((lazP, vp, fP) :: rs))
          | x => x)) ∧
    (Total.VwTodo → Total.VwG s3 s7 lazP.ents thQ.there (flattenNeed surQ.ned ++ flattenNeed lazP.sure.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned)) := by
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
  have lQ : ∀ o, o < s1.g.bo → o = thQ.there → noLax surQ.ned = true := fun o ho h => (hQl (h ▸ ho)).1
  have U35 : ∀ o, o < s1.g.bo → HoonMap.get (unpM s5.g) o = HoonMap.get (unpM s3.g) o :=
    fun o ho => PQ.frame o (by omega) (lQ o ho) (fun q hq => (noE hq).elim) (fun hb => noB hb)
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
      · refine Or.inl ⟨?_, by rw [so35 _ ho]; exact hs⟩
        obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hb
        obtain ⟨b', hb'', _⟩ := PQ.keep q.o b hb'
        rw [hb'']; rfl
      · exact Or.inr (by rw [sp35 _ ho]; exact hl),
      fun r hr => by have := (NP.regs r hr).2; omega,
      NP.nodup,
      fun r hr => by rw [PQ.cond_old r (NP.regs r hr).2]; exact NP.ncond r hr,
      fun r hr => PQ.defs r (NP.regs r hr).2 (fun h => by rw [lazyRegs_ofSure] at h; exact hPQ r hr h)
        (NP.once r hr),
      ⟨fun h => (by
        by_cases h1 : s3.g.bo ≤ nexFol.th.there
        · exact PQ.own.th h1
        · have h' : nexFol.th.there = thQ.there := PQ.th_new.resolve_left h1
          by_cases hc : thQ.there < s1.g.bo
          · rw [(hQl hc).2] at h; cases h
          · rw [h']; exact PQ.own.old.1 _ (by omega) (hXo (by omega) h)),
        fun q hq => PQ.own.old.1 _ (pO q hq).2 (NP.own q hq)⟩,
      ⟨PQ.celG.thC, fun q hq => PQ.celKeep _ (pO q hq).2 (NP.cel q hq),
        fun q hq => PQ.parKeep _ (pO q hq).2 (NP.par q hq)⟩⟩
  have gP5 : Ents E s5 lazP := fun q hq =>
    hE.mono s3 s5 q (NP.cls q hq) (sp35 _ (pO q hq).2)
      (fun p hp => so35 _ (hok3.lab_lt hp))
  obtain ⟨hp6, PP, EP, gP⟩ := hp lazP nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5 gP5
    ⟨fun l hl => by rw [List.mem_singleton.1 hl]; exact NP.norm,
      fun l hl => by rw [List.mem_singleton.1 hl]; exact NP.keys,
      fun l hl => by rw [List.mem_singleton.1 hl]; exact ⟨NP.lax, NP.normB⟩⟩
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
  have lP : ∀ o, o < s1.g.bo → o = nexFol.th.there → noLax lazP.sure.ned = true := fun o ho h => by
    have h1 : nexFol.th.there < s1.g.bo := h ▸ ho
    have h2 : nexFol.th.there = thQ.there := PQ.th_new.resolve_left (by omega)
    exact (hQl (h2 ▸ h1)).2
  have U56 : ∀ o, o < s1.g.bo → HoonMap.get (unpM s6.g) o = HoonMap.get (unpM s5.g) o :=
    fun o ho => PP.frame o (by omega) (lP o ho) (fun q hq h => by have := (pO q hq).1; omega) (nSB o ho)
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
  have up56 : ∀ q ∈ entries (A 0) nexFol.laz whole, EntAt s6 q.o := fun q hq => by
    have h := (PQ.ent q hq).2
    have ho := (eF q hq).2
    rcases h with ⟨hb, hs⟩ | hl
    · refine Or.inl ⟨?_, PP.soft_keys q.o ho hs⟩
      obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨b', hb'', _⟩ := PP.keep q.o b hb'
      rw [hb'']; rfl
    · exact Or.inr (by rw [spF q hq]; exact hl)
  -- the last step
  have CP : CopyPre s6 nexSub nexFol.laz :=
    { goal := PP.goalN
      cel2 := fun q hq => PP.celKeep _ (eF q hq).2 (PQ.celG.entC q hq)
      par2 := fun q hq => PP.parKeep _ (eF q hq).2 (PQ.celG.entP q hq)
      once2 := fun x hx => PP.defs x (PQ.regs x hx).2 (fun h => by
        rcases (PQ.regs x hx).1 with a | a
        · have := (NP.regs x h).2; omega
        · rw [lazyRegs_ofSure] at a; exact hPQ x h a) (PQ.once x hx)
      ent := fun q hq => up56 q hq
      own2 := fun q hq => PP.own.old.1 _ (eF q hq).2 (PQ.own.g.ent q hq)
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
  have L := copy_law (gul := gul) h7 PP.ok CP
  have TY := copyPost_tidy h7 ⟨PP.keys, PP.norm⟩ ⟨PQ.keys, PQ.norm⟩ PP.lax PQ.lax
  have b67 := L.bo_le
  have r67 := L.re_le
  have hth7 := L.th_new
  have pOl : ∀ q ∈ lazP.ents, s1.g.bo ≤ q.o ∧ q.o < s3.g.bo := fun q hq =>
    pO ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)
  have eFl : ∀ e ∈ nexFol.laz.ents, s3.g.bo ≤ e.o ∧ e.o < s5.g.bo := fun e he =>
    eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
  -- the view of the tail from behind the blocks of `X`, with no goal in it (the last conjunct): the run of `q`
  -- with the born need riding, the run of `p` with the need handed back riding, `+copy`
  have VT : Total.VwTodo → Total.VwG s3 s7 lazP.ents thQ.there
      (flattenNeed surQ.ned ++ flattenNeed lazP.sure.ned) nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned) := fun hT =>
    -- (ENT-FAR) of the riders is free: nothing jumps to the target of the tail (`hNJq`), so nothing jumps to
    -- the two targets handed back (`th_new`, `th_nojmp`)
    have hNJ5 : NoJmp s5 nexFol.th.there := by
      rcases PQ.th_new with h | h
      · exact PQ.th_nojmp (NoJmp.of_ge hok3 h)
      · exact PQ.th_nojmp (by rw [h]; exact hNJq)
    have hNJ6 : NoJmp s6 nexSub.th.there := by
      rcases PP.th_new with h | h
      · exact PP.th_nojmp (NoJmp.of_ge PQ.ok h)
      · exact PP.th_nojmp (by rw [h]; exact hNJ5)
    have hin : ∀ r, r ∈ lazyRegs lazP → r < s3.g.re ∧
        r ∉ Total.sideRegs (ofSure surQ).ents (flattenNeed (ofSure surQ).sure.ned) := fun r hr =>
      ⟨(NP.regs r hr).2, fun hm => hPQ r hr (by
        have h' := Total.mem_sideRegs_lazy.1 hm
        rw [lazyRegs_ofSure] at h'
        exact h')⟩
    have hQ5 : Total.VwG s3 s5 lazP.ents thQ.there (flattenNeed surQ.ned ++ flattenNeed lazP.sure.ned)
        (nexFol.laz.ents ++ lazP.ents) nexFol.th.there
        (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned) :=
      (PQ.vw trivial hT X.ok hGQ).toG.frame lazP.ents (flattenNeed lazP.sure.ned) (fun e he => (pOl e he).2)
        (fun q hq => by cases hq)
        (fun e he r hr => hin r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inr ⟨e, he, hr⟩))))
        (fun r hr => hin r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inl hr))))
        (fun F _ => Total.EntFar.of_noJmp PQ.ok.sofp hNJ5.blk PQ.th_soft _)
    Total.VwG.pairTail (lazP := lazP) hQ5 (PP.vw trivial hT PQ.ok hG5) (Total.VwG.copy PP.ok CP h7)
      b35 r35
      (fun q hq => Or.inl (eFl q hq).1)
      (fun q hq => Or.inr ⟨q, hq, rfl⟩)
      (fun l hl h => by rw [sp35 l hl] at h; exact h)
      (fun r hr => (PQ.regs r hr).1.imp id (fun h => Total.mem_sideRegs.2 (Or.inl (List.mem_append_left _ (by
        rw [lazyRegs_ofSure] at h; exact h)))))
      (fun r hr => Or.inr ((Total.mem_sideRegs.1 (Total.mem_sideRegs_lazy.2 hr)).elim
        (fun h => Total.mem_sideRegs.2 (Or.inl (List.mem_append_right _ h)))
        (fun h => Total.mem_sideRegs.2 (Or.inr h))))
      (fun e he => (eFl e he).2)
      (fun q hq _ e he heq => by
        have h1 := (pOl q hq).2
        have h2 := (eFl e he).1
        omega)
      (fun r hr => ⟨(rFol r hr).2, fun hm => dPF r hm hr⟩)
      b56 r56 PP.entL (PP.softWas hG5) (fun r hr => (PP.regs r hr).1)
      (fun F _ => Total.EntFar.of_noJmp PP.ok.sofp hNJ6.blk PP.th_soft _)
  refine ⟨hpre.same L.soft hp6, fun surG thG hJ hXd hG' hEJ hNJ hBo hFX hNm hXv => ?_, ?_, ?_, VT⟩
  · exact
      { ok := L.ok
        shape := fun hS => L.shape (PP.shape (PQ.shape (X.shape hS)))
        celKeep := ((X.celKeep.trans PQ.celKeep b13).trans PP.celKeep (by omega)).trans L.celKeep (by omega)
        parKeep := ((X.parKeep.trans PQ.parKeep b13).trans PP.parKeep (by omega)).trans L.parKeep (by omega)
        celG := L.celG
        names := ((((hNm).trans (PQ.names) r13 b13
            (fun x hx h => by rw [lazyRegs_ofSure] at h; exact absurd (hQr x h) (by omega))
            (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)).trans (PP.names) (by omega) (by omega)
            (fun x hx h => absurd (NP.regs x h).1 (by omega))
            (fun ep hep ⟨q, hq, e⟩ => absurd (pO q hq).1 (by omega))).trans
            (copy_names h7 PP.ok CP (fun _ => False)) (by omega) (by omega)
            (fun x hx h => by
              rcases h with h | h
              · exact absurd (rSub x h).1 (by omega)
              · exact absurd (rFol x h).1 (by omega))
            (fun _ _ h => h)).wide (fun _ _ h => h) (fun _ _ h => h.elim)
        fam := fun hG => by
          obtain ⟨⟨g3, f3⟩, hP3⟩ := hFX hG
          obtain ⟨g7, f7⟩ := copy_tail_fam (PQ.fam) (PP.fam)
            (fun h5 f => (FamG.fly f h5 hP3 (fun x hx => (NP.regs x hx).2)
              (fun e he => sp35 _ (pO ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2)).2)
            h7 PP.ok CP r35 r56 (fun x hx => (rFol x hx).2)
            (fun e he => spF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)) g3
          exact ⟨g7, f3.trans f7 r13⟩
        defs := (((hXd.trans PQ.defs r13 (fun x hx h => by
            rw [lazyRegs_ofSure] at h; have := hQr x h; omega)).trans PP.defs (by omega) (fun x hx h => by
            have := (NP.regs x h).1; omega)).trans L.defs (by omega) (fun x hx h => by
            rcases h with h | h
            · rcases (PP.regs x h).1 with a | a
              · omega
              · have := (NP.regs x a).1; omega
            · rcases (PQ.regs x h).1 with a | a
              · omega
              · rw [lazyRegs_ofSure] at a; have := hQr x a; omega))
        once := L.once
        th_nojmp := fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7)
        born := fun hs => BornP.gateS PP.ok (by omega)
          (PP.bornAfter PQ.ok.lite (by omega) (PQ.bornAfter X.ok.lite b13 (hBo hs))) L.soft
          L.edges (Or.inl hth7) (fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7))
        chain := fun hs =>
          have o5 : s1.g.bo ≤ nexFol.th.there → Own s5 nexFol.th.there := fun hn => PQ.toPostN0.ownTh hXo' hn
          have o6 : s1.g.bo ≤ nexSub.th.there → Own s6 nexSub.th.there := fun hn => PP.toPostN0.ownTh o5 hn
          (PP.chainAfter PQ.ok (by omega) (PQ.chainAfter X.ok b13 (hC3 hs) (fun hn _ => (hXo' hn).lp))
            (fun hn _ => (o5 hn).lp)).then L.edges PP.ok L.ok (by omega) L.soft (fun t ht hn _ => by
              have e : t = _ := ht
              subst e
              exact (o6 hn).lp)
        edges := fun _ =>
          have hT : TgtOK s1.g.bo s3 (fun t => t = thG.there) thQ.there :=
            ⟨(Nat.lt_or_ge thQ.there s1.g.bo).elim (fun a => Or.inr (hG' a)) Or.inl, hNJ⟩
          have t5 := PQ.tgt X.ok.elt b13 hT
          ((hEJ.seqT (PQ.edges X.ok.elt) b13 hT).seqT (PP.edges PQ.ok.elt) (by omega) t5).seqT L.edges (by omega)
            (PP.tgt PQ.ok.elt (by omega) t5)
        own := ⟨((X.owns.trans PQ.own.old b13).trans PP.own.old (by omega)).trans (Owns.sameF L.soft (L.bfr PP.ok CP) L.sofp) (by omega),
          fun _ => (Own.of_ge PP.ok hth7).same L.soft, L.ownG PP.ok CP⟩
        bo_le := by omega
        re_le := by omega
        frame := fun o ho _ _ _ => by
          rw [L.frame o (by omega) (fun q hq => by have := (eF q hq).1; omega), U56 o ho,
            U35 o ho, X.frame o ho]
        th_lax := fun h _ => absurd h (by omega)
        jumps := ((hJ.trans PQ.jumps b13 (fun t ht h => by
            have h' : t = thQ.there := h
            exact h'.trans (hG' (h' ▸ ht)))).trans PP.jumps (by omega) (fun t ht h => by
            have h' : t = nexFol.th.there := h
            have h1 : nexFol.th.there < s1.g.bo := h' ▸ ht
            have h2 : nexFol.th.there = thQ.there := PQ.th_new.resolve_left (by omega)
            exact h'.trans (h2.trans (hG' (h2 ▸ h1))))).trans L.jumps (by omega) (fun t ht h => by
            have h' : t = nexSub.th.there := h
            have h0 : nexSub.th.there = nexFol.th.there := PP.th_new.resolve_left (by omega)
            have h1 : nexFol.th.there < s1.g.bo := by omega
            have h2 : nexFol.th.there = thQ.there := PQ.th_new.resolve_left (by omega)
            exact h'.trans (h0.trans (h2.trans (hG' (h2 ▸ h1)))))
        soft_keys := fun o ho h => by
          rw [L.soft]
          exact PP.soft_keys o (by omega) (PQ.soft_keys o (by omega) (by rw [X.soft_old o ho]; exact h))
        soft_old := fun o ho _ => by rw [L.soft, so56 o ho, so35 o (by omega), X.soft_old o ho]
        req_old := ReqOld.of_eq (fun o ho => by rw [L.soft, so56 o ho, so35 o (by omega), X.soft_old o ho])
        sofp_old := fun l hl _ => by
          rw [L.sofp, sp56 l (by omega) (fun q hq h => by have := (pO q hq).1; omega), sp35 l (by omega),
            X.sofp_old l hl]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k (by omega), X.cond_old k hk]
        keep := fun o b hb => by
          have ho := hlt1 _ (by rw [hb]; rfl)
          exact L.keep o b (by rw [U56 o ho, U35 o ho, X.frame o ho]; exact hb)
        vw := fun _ hT hok1 hG1 =>
          -- the form of the blocks of `X` (the caller's, `hXv`), then the view of the tail (`VT`)
          Total.VwG.toN (laz := ofSure surG) (th := thG) ((hXv hT hok1 hG1).then (VT hT) b13 r13
            (fun q hq => Or.inl (pOl q hq).1) (fun l hl h => by rw [X.sofp_old l hl] at h; exact h)
            (fun r hr => Or.inl (by
              rcases Total.mem_sideRegs.1 hr with h | ⟨e, he, h⟩
              · rcases List.mem_append.1 h with h | h
                · exact hQr r h
                · exact (NP.regs r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inl h)))).1
              · exact (NP.regs r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inr ⟨e, he, h⟩)))).1)))
        front := fun o b _ hb _ => by
          have ho := hlt1 _ (by rw [hb]; rfl)
          exact front_of_eq (by rw [L.frame o (by omega) (fun q hq => by have := (eF q hq).1; omega), U56 o ho,
            U35 o ho, X.frame o ho]) hb
        th_args := L.th_args
        th_new := Or.inl (by omega)
        th_blk := L.th_blk
        ent := fun x hx => by
          obtain ⟨hex, e, he, heo⟩ := L.ent x hx
          refine ⟨Or.inl ?_, hex⟩
          rcases he with he | he
          · have := eS e he; omega
          · have := (eF e he).1; omega
        entReg := EntReg.ofNew _ fun x hx => by
          obtain ⟨hex, e, he, heo⟩ := L.ent x hx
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
        normB := copyPost_normB h7 PP.norm PQ.norm PP.normB PQ.normB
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
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS (gul := gul) w s6 nexSub subj fc
          (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) :=
      EP w subj ((nexFol.laz, subj, fc) :: rs) fuel fc hW5 hN5 hA5 hLA hO hF hRp hS
    refine ⟨fc, fp, ?_⟩
    have lhsE : RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) := by
      rw [← hpE]
      congr 1
    rw [lhsE]
    obtain ⟨bk, hbk, hpar⟩ := PQ.th_blk
    have hnl : HoonMap.get s5.sofp nexFol.th.there = none := PQ.ok.not_label (by rw [hbk]; rfl)
    cases hpv : nommA libT gul ans fuel w.trace subj p with
    | none => rfl
    | some tp =>
      cases tp with
      | zero vp =>
        show RunSpec.blur (RunS (gul := gul) w s5 nexFol.th (about vp nexFol.th.there lazP fp ++
            riders nexFol.th.there ((nexFol.laz, subj, fc) :: rs))) =
          RunSpec.blur (RunS (gul := gul) w s5 nexFol.th (about subj nexFol.th.there nexFol.laz fc ++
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
`lazP` the need of the subject, made since `s1` (`NewNeed`).  From the laws of `p` and `q`: the frame facts from
`s1`, and (RUN) in this form: the run from what `+copy` hands back is, when `p` returns `vp` and `q` returns,
the run from `thA` with the need of the call about `vp` and the riders; and the outcome of `p` or of `q`
otherwise.  The need of the call must be able to ride on the run of `q` (`hrq`). -/
theorem direct_tailG_core (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) (htc : CelLab s3 thA.there)
    {lazP : Lazy LS} (NP : NewNeed E s1 s3 region lazP)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax lazP.sure.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax lazP.sure.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3)
    (hNJA : NoJmp s3 thA.there) :
    (Total.VwTodo → Total.VwG s3 sb lazP.ents thA.there (flattenNeed lazP.sure.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned)) ∧
    pre sb ∧ (∀ surG thG, Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) → (thA.there < s1.g.bo → thA.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thA.there → NoJmp s3 thA.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thA.there) →
      (FamXL s1 s3 (ofSure surG) (ofSure Sure.bunt) lazP) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) lazP.ents thA.there (flattenNeed lazP.sure.ned)) →
      PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup p subj → FitsS (gul := gul) code sup q subj →
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
        ridesOn env.cod q lazP vp = true) →
      (tbind (nommA libT gul ans n w.trace subj p) fun _ =>
        nommA libT gul ans n w.trace subj q).isSome = true →
      ∃ fP, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero vp) => (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero _) => RunS (gul := gul) w s3 thA (riders thA.there ((lazP, vp, fP) :: rs))
              | x => x)
          | x => x) := by
  have hG3 : GoalN s3 (ofSure Sure.bunt) thA :=
    ⟨hta, htb, hts, fun x hx => (by cases hx), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      (by rw [lazyRegs_bunt]; exact List.nodup_nil), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      Once.bunt _, OwnG.ofSureNoLax _ _ rfl, CelG.ofSure _ htc⟩
  -- the stage of `q`: compiled by its law, or not run, which is the model of `[%0 1]`
  obtain ⟨qe, hp4, PQ0, EQ0, gQ0, QF⟩ : ∃ qe : Nomm, pre s4 ∧ PostN s3 s4 (ofSure Sure.bunt) thA region nexFol0 ∧
      RunEqNA ans gul env code sup qe (ofSure Sure.bunt) thA s3 s4 nexFol0 ∧ Ents E s4 nexFol0.laz ∧
      (∀ {σ : Type} (w : World σ) (subj : Noun) (rs' : List Rider) (fc : Form) (n : Nat) {s5' : GenSf TM}
          {nf : NextL LS}, RunEqNA ans gul env code sup qe (ofSure Sure.bunt) thA s3 s5' nf →
        WOld w s3 (ofSure Sure.bunt :: rs'.map (·.1)) → NeedsOK s3 (rs'.map (·.1)) →
        RidersApart ((ofSure Sure.bunt, A 0, whole) :: rs') → OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup q subj →
        (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) →
        (∀ x ∈ rs', ridesOn env.cod q x.1 x.2.1 = true) →
        (nommA libT gul ans n w.trace subj q).isSome = true →
        RunSpec.blur (RunNexS (gul := gul) w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero _) => RunS (gul := gul) w s3 thA (riders thA.there rs')
            | x => x)) := by
    by_cases hsf : safeFolFol q = true
    · rw [if_pos hsf] at h4
      have hz : zeroRun 1 (CGoalL.next (ofSure Sure.bunt) thA) s3 = some (nexFol0, s4) := by
        unfold zeroRun
        rw [if_neg (by decide), cms_bind_some _ (show liftS (simpleNextL (CGoalL.next (ofSure Sure.bunt) thA)) s3 =
          some (⟨ofSure Sure.bunt, thA⟩, s3) from rfl), if_pos rfl]
        exact h4
      obtain ⟨a, b, c, d⟩ := zero_next (gul := gul) hE hpre env code 1 (ofSure Sure.bunt) thA region s3 s4 nexFol0 hz hp3 X.ok
        hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl trivial)
      refine ⟨Nomm.n0 1, a, b, c, d, ?_⟩
      intro σ w subj rs' fc n s5' nf R5 hW hN hRA hO hFq hfol hR hSq
      have hz1 : nommA libT gul ans 1 w.trace subj (Nomm.n0 1) = some (Tone.zero subj) :=
        nommA_zero_some ans gul 0 w.trace subj subj 1 (slot?_one subj)
      obtain ⟨f', hE0⟩ := R5 w subj rs' 1 fc hW hN hRA (fun e he => by cases he) (hO.oneS hSq) ⟨Fits.simple code 1 subj, hFq.2⟩
        (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
      have hE' : RunSpec.blur (RunNexS (gul := gul) w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommA libT gul ans 1 w.trace subj (Nomm.n0 1) with
            | some (Tone.zero u) => KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) thA) u f' rs'
            | r => r) := hE0
      rw [hz1] at hE'
      have hK := KS_none (gul := gul) X.ok noneEq_bunt hta htb hts w subj f' rs'
        (fun e he r hr => ((hW.frames e he).2 r hr).1) hN
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some r =>
        obtain ⟨g, rfl⟩ := nommA_fol code ans hsf hqv (hfol hsf)
        show _ = RunSpec.blur (RunS (gul := gul) w s3 thA (riders thA.there rs'))
        rw [← hK]
        exact hE'
    · rw [if_neg hsf] at h4
      obtain ⟨a, b, c, d⟩ := hq (ofSure Sure.bunt) thA region s3 s4 nexFol0 h4 hp3 X.ok hG3 (Ents.ofSure E s3 _)
        (StatPre.of_sure trivial rfl trivial)
      refine ⟨q, a, b, c, d, ?_⟩
      intro σ w subj rs' fc n s5' nf R5 hW hN hRA hO hFq hfol hR hSq
      obtain ⟨f', hE0⟩ := R5 w subj rs' n fc hW hN hRA (fun e he => by cases he) hO hFq hR hSq
      have hE' : RunSpec.blur (RunNexS (gul := gul) w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero u) => KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) thA) u f' rs'
            | r => r) := hE0
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some r =>
        rw [hqv] at hE'
        cases r with
        | zero u =>
          show _ = RunSpec.blur (RunS (gul := gul) w s3 thA (riders thA.there rs'))
          rw [← KS_none X.ok noneEq_bunt hta htb hts w u f' rs' (fun e he r hr => ((hW.frames e he).2 r hr).1) hN]
          exact hE'
        | one x => exact hE'
        | two x => exact hE'
  -- `+past`, `p` toward the need of the call, `+copy`
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  obtain ⟨hpb, PP, gb, RUN, VT⟩ := pair_tailG (gul := gul) env code hpre hE rp p hp region hlt1 X (surQ := Sure.bunt)
    (fun r hr => by cases hr) NP (fun r _ hr' => by cases hr') PQ hG3 gQ hride hp5 h6 h7
    (fun h => ⟨rfl, hAl h⟩) hAo hAo' hC3 hNJA
  refine ⟨VT, hpb, PP, gb, ?_⟩
  intro σ w subj rs n f hW hN hRA hO hFp hFq hfol hRp hRq hrq hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO hFp hRp hSp
  refine ⟨fP, ?_⟩
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := hS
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
          · exact hne l hl, by wold_good⟩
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

/-- `direct_tailG_core` without the view of the tail (the statement that the callers read). -/
theorem direct_tailG (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) (htc : CelLab s3 thA.there)
    {lazP : Lazy LS} (NP : NewNeed E s1 s3 region lazP)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax lazP.sure.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax lazP.sure.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3)
    (hNJA : NoJmp s3 thA.there) :
    pre sb ∧ (∀ surG thG, Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) → (thA.there < s1.g.bo → thA.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thA.there → NoJmp s3 thA.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thA.there) →
      (FamXL s1 s3 (ofSure surG) (ofSure Sure.bunt) lazP) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) lazP.ents thA.there (flattenNeed lazP.sure.ned)) →
      PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup p subj → FitsS (gul := gul) code sup q subj →
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
        ridesOn env.cod q lazP vp = true) →
      (tbind (nommA libT gul ans n w.trace subj p) fun _ =>
        nommA libT gul ans n w.trace subj q).isSome = true →
      ∃ fP, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero vp) => (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero _) => RunS (gul := gul) w s3 thA (riders thA.there ((lazP, vp, fP) :: rs))
              | x => x)
          | x => x) :=
  (direct_tailG_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp rq p q hp hq region (s1 := s1) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (sb := sb) hlt1 X hp3 (thA := thA) hta htb hts htc (lazP := lazP) NP (nexFol0 := nexFol0) (nexFol := nexFol) (nexSub := nexSub) (nex := nex) h4 h5 h6 h7 hAl hAo hAo' hC3 hNJA).2

/-- **The view of the ending from behind the blocks of the call**, with no goal in it (the last conjunct of the pair tail): from the side of the block of the call with the need of the call, to the need handed back.  A caller composes it with the form of ITS blocks: `VwG.then` toward a need, `VwHG.then` toward a goal without a need (`PostN0.toFlat`), the same from a state with `re-gen` set back. -/
theorem direct_tailG_vw (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) (htc : CelLab s3 thA.there)
    {lazP : Lazy LS} (NP : NewNeed E s1 s3 region lazP)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax lazP.sure.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax lazP.sure.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3)
    (hNJA : NoJmp s3 thA.there) :
    Total.VwTodo → Total.VwG s3 sb lazP.ents thA.there (flattenNeed lazP.sure.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) :=
  (direct_tailG_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp rq p q hp hq region (s1 := s1) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (sb := sb) hlt1 X hp3 (thA := thA) hta htb hts htc (lazP := lazP) NP (nexFol0 := nexFol0) (nexFol := nexFol) (nexSub := nexSub) (nex := nex) h4 h5 h6 h7 hAl hAo hAo' hC3 hNJA).1

/-! ## The direct call that is soft, from the block of the call on -/

theorem noLax_ord : ∀ n : Need, noLax n = ordNoLax (needToOrd n)
  | Need.none => rfl
  | Need.this _ => rfl
  | Need.pair a b => by simp only [noLax, needToOrd, ordNoLax, noLax_ord a, noLax_ord b]
  | Need.both _ a b => by simp only [noLax, needToOrd, ordNoLax, noLax_ord a, noLax_ord b]
  | Need.lax _ _ _ _ => rfl

theorem entries_softLaz (v : Noun) (l : Nat) (n : Need) (f : Form) :
    entries v (softLaz l n) f = [⟨l, ⟨n, HoonSet.empty⟩, v, f⟩] := rfl

theorem lazyRegs_softLaz (l : Nat) (n : Need) : lazyRegs (softLaz l n) = flattenNeed n := by
  simp [lazyRegs, about, entries, softLaz, Sure.bunt, flattenNeed]

/-- **(SURE-READ)**, the meaning of `+callee-sure` (Hoon line 4569, `sure.cache.gen` from `+sure-of`: what the
callee reads first thing) as `+soft-cut` reads it through `+sure-at` and `+cell-sure` (Hoon lines 7973 and
7963): a subject that fits the bell and is an atom at a node that the sure need of the callee knows to be a cell
crashes the callee at once, with the trace that it was entered with.  (`EnvOK.sure` is this at the nodes of the
callee's need, when `+need-soft` is false.)  A premise about how `env` is built, for the coordinator. -/
def SureRead (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ b nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ z a, sureAt z (env.sure b) b.less = some true →
    slot? z x = some (Noun.atom a) → ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.two t

/-- A class of entries holds the entry that a soft call is born with (`+soft-bond`): at a label of a call with no
recorded request, whose need it is, against `env` ((PIECE) and the record against `env`).  Since the
thirty-third run (2026-12-21) with what makes the born entry of (ENT-SHAPE): its need IS the need in the record
of the call, and the part of its label is the whole callee's need (node 1, prefix 1). -/
def BornIn (need : Bell → Option NeedOrd) (E : GenSf TM → Req → Prop) : Prop :=
  ∀ s q p c, HoonMap.get s.sofp q.o = some p → HoonMap.get s.soft p.o = some c → c.req = [] →
    noLax q.sur.ned = true → (∀ r ∈ flattenNeed q.sur.ned, r ∈ flattenNeed c.ned) →
    (q.sur.ned = c.ned ∧ p.node = 1 ∧ p.pre = 1) →
    need c.b = some (needToOrd c.ned) → E s q

theorem BornIn.piece0 (need : Bell → Option NeedOrd) : BornIn need (PieceE0 need) :=
  fun _ _ p c hp hc hq hnl hfl _ hn =>
    ⟨fun p' hp' c' hc' => by
      rw [hp] at hp'; cases hp'; rw [hc] at hc'; cases hc'
      exact ⟨hnl, fun x hx => by rw [hq] at hx; cases hx⟩,
     fun p' hp' c' hc' _ => by
      rw [hp] at hp'; cases hp'; rw [hc] at hc'; cases hc'
      exact hn⟩

theorem BornIn.any (need : Bell → Option NeedOrd) : BornIn need (fun _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- The born entry meets the three clauses (`EntR.born`): its need is the callee's need, at the node 1 with the
prefix 1. -/
theorem BornIn.ent (need : Bell → Option NeedOrd) : BornIn need EntQ :=
  fun _ _ p c hp hc _ _ _ hsh _ p' hp' c' hc' => by
    rw [hp] at hp'; cases hp'; rw [hc] at hc'; cases hc'
    obtain ⟨e1, e2, e3⟩ := hsh
    rw [e1, e2, e3]
    exact EntR.born c.ned

/-- The born entry is in the class of the round. -/
theorem BornIn.piece (need : Bell → Option NeedOrd) : BornIn need (PieceE need) :=
  fun s q p c hp hc hq hnl hfl hsh hn =>
    ⟨BornIn.piece0 need s q p c hp hc hq hnl hfl hsh hn, BornIn.ent need s q p c hp hc hq hnl hfl hsh hn⟩

/-- The block of a call and the record of `+soft-new` of a call (kind 0), born. -/
theorem born_ext_call {s1 : GenSf TM} (hok : StOK s1) (out pro : Nat) (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (pl : Pole) (bl : Bell) (subNed : Need) (hv : ∀ x ∈ flattenNeed subNed, x < s1.g.re)
    (hpl : CallOp pl bl (flattenNeed subNed) pro false) (rin : Option Noun) (sur : NeedOrd)
    (aux : Option (Nat × Noun)) (key : Option Noun) (region : List Nat)
    (houts : HoonMap.get s1.soft out = none) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (hsl : sureNoLax sur = true) (hbv : bl.less ≠ Sock.void)
    (hpl0 : ∀ c : SoftCall, c.b = bl → c.rin = rin → c.key = key → pl = softCallP c (flattenNeed subNed) pro)
    (hpn : HoonMap.get s1.g.cond pro = none) (houtb : NoPar s1 out) (hpF : DefFresh s1 [pro]) :
    CallExt s1 (bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩
      (newRec s1.g.bo 0 bl rin subNed sur pro out aux key) region) region := by
  refine born_ext hok _ ?_ ?_ ?_ _ ?_ hv (fun _ => hpro) rfl region
    (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact houts) rfl hnd hsc hsl hbv
    (fun _ => by rw [hpl0 (newRec s1.g.bo 0 bl rin subNed sur pro out aux key) rfl rfl rfl]; rfl)
    (fun hk => by cases hk) (Nat.zero_le 2) (fun _ => hpn) (fun hk => by cases hk) (fun _ => houtb)
    (fun _ => hpF)
  · intro t ht
    simp [finTargets, jmp0] at ht
    rw [ht]; exact hout
  · intro x hx
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [Opt.blockDefs, Opt.aliasDst] at hx <;>
      (rw [hx]; exact hpro)
  · intro x hx
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx <;>
      (rcases hx with h | h
       · rw [h]; exact hpro
       · exact hv x h)
  · intro _
    simp [newRec, finTargets, jmp0]

/-- **The view form of the block of a soft call with its birth** (the form of `X` at `soft_mid`; track V, run
six, 2026-12-24), from the base with `re-gen` set back: the call block `[~ [pl]~ %hop out]` reads the registers
of the callee's need, which are those of the born entry, and defines `pro`, the one register of the side before
(`VwG.born` of `RunVwBorn.lean`, then `VwG.rewBase`). -/
theorem born_call_vw {s1 : GenSf TM} {pl : Pole} {b : Bell} {subNed : Need} {pro out : Nat} {c : SoftCall}
    {region : List Nat} (R : Nat) (hR : R ≤ s1.g.re) (hok1 : StOK s1)
    (hok3 : StOK (bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩ c region))
    (hpl : CallOp pl b (flattenNeed subNed) pro false) (hout : out < s1.g.bo) (hq : c.req = [])
    (hpc : HoonMap.get s1.g.cond pro = none)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none) :
    Total.VwG (rew s1 R) (bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩ c region) [] out [pro]
      (softLaz (s1.g.bo + 4) subNed).ents (s1.g.bo + 3) [] := by
  have hid : renPole (unproxy s1.g.cond) pl = pl := renPole_id _ pl (fun x hx => by
    rcases callOp_regsV hpl x hx with h | h
    · rw [h]; exact unproxy_fix hpc
    · exact unproxy_fix (hsc x h))
  have h := Total.VwG.born (E := []) (eb := ⟨s1.g.bo + 4, [], ⟨subNed, HoonSet.empty⟩⟩) (ga := [pro])
    (gb := []) hok1 hok3
    (fun j hj => by simp [Opt.getJmps] at hj; exact ⟨hj, hout⟩) hq (fun e he => nomatch he) rfl
    (fun r hr => by
      rcases hr with ⟨op, hop, hr⟩ | hr
      · rw [List.mem_singleton.1 hop, hid] at hr
        exact Or.inr (callOp_reads hpl r hr)
      · simp [Opt.finRegs, Opt.jmpRegs, renFin, renJmp, jmp0] at hr)
    (fun r hr => by
      rw [List.mem_singleton.1 hr]
      exact Or.inr (Or.inr ⟨pl, List.mem_singleton.2 rfl, by rw [hid]; exact callOp_dstV hpl⟩))
  exact Total.VwG.rewBase h rfl rfl rfl rfl rfl hR

set_option maxHeartbeats 3200000 in
/-- **The direct call that is soft, `mono` `|`, kind 0** (Hoon lines 3994 to 4106 at `sof` true and no memo key,
the goal not `%done`), from the block of the call on: the block of the call op in the state `s1`, `+soft-new`
and `+soft-bond` (the state `bornS`), then the ending shared by the paths of a direct call, toward the need of
the subject `softLaz`: the callee's need as one entry at the main label.  As `call_mid`, with (BORN)
(`born_law0`) for the block of the call; the continuation `Kont` is asked on every store that the cut may have
filled, which differs from the world's only at the registers of the callee's need.  From (SURE-READ) and
(PURE); the class of the needs holds the born entry (`BornIn`). -/
theorem soft_mid (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    (region : List Nat) {sa s1 s4 s5 s6 sb : GenSf TM} {M : Nat} (hok : StOK sa)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hneed : env.need b = some (needToOrd subNed))
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) {out pro : Nat} (MID : CallMid sa M s1 out pro) (hso : HoonMap.get s1.soft out = none)
    (hun : ∀ r ∈ flattenNeed subNed, Unused s1 r)
    (pl : Pole) (hpl : CallOp pl b (flattenNeed subNed) pro false)
    (rin : Option Noun) (aux : Option (Nat × Noun)) (ckey : Option Noun)
    (hpl0 : ∀ c : SoftCall, c.b = b → c.rin = rin → c.key = ckey → pl = softCallP c (flattenNeed subNed) pro)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 (s1.g.bo + 3)⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 (s1.g.bo + 3))) region)
        (bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩
          (newRec s1.g.bo 0 b rin subNed (env.sure b) pro out aux ckey) region) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (softLaz (s1.g.bo + 4) subNed) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) (hp1 : EnvIf Ev env.need s1) :
    (Total.VwTodo → Total.VwN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) nex) ∧
    EnvIf Ev env.need sb ∧ PostN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region nex ∧
      Ents E sb nex.laz ∧
      ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
        (Kont : Noun → Option Tone),
        WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs →
        OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup (Nomm.n2 p q (some (b, key))) subj →
        (∀ r ∈ rs, ridesOn env.cod (Nomm.n2 p q (some (b, key))) r.1 r.2.1 = true) →
        (nommA libT gul ans fuel w.trace subj (Nomm.n2 p q (some (b, key)))).isSome = true →
        (∀ v (mK : Regs), (∀ k, k ∉ flattenNeed subNed → HoonMap.get mK k = HoonMap.get w.store k) →
          (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
          RunSpec.blur (RunS (gul := gul) { w with store := mK } s1 (jmp0 out)
            (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) :: rs))) = RunSpec.blur (Kont v)) →
        ((∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) → ∀ v, Kont v = some (Tone.two w.trace)) →
        RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n2 p q (some (b, key))) with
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
  have hnlo : ordNoLax (needToOrd subNed) = true := hen.nolax b _ hneed
  have hnl : noLax subNed = true := by rw [noLax_ord]; exact hnlo
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 = bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩
      (newRec s1.g.bo 0 b rin subNed (env.sure b) pro out aux ckey) region := ⟨_, rfl⟩
  have X0 : CallExt s1 s3 region := by
    rw [hs3]
    exact born_ext_call hok1 out pro hout hre1 pl b subNed
      (fun x hx => by have := (hreg x hx).2; omega) hpl rin _ aux ckey region hso hnd hsc
      (hen.surNoLax b _ hneed) (hen.bell b _ hneed) hpl0 hpc (par_nil_of_unp MID.blk)
      (DefFresh.of_noDef fun r hr => by rw [List.mem_singleton.1 hr]; exact ⟨MID.pro_nodef, MID.ncond⟩)
  have X : CallExt (rew s1 sa.g.re) s3 region := X0.rew (by omega)
  rw [← hs3] at h4
  have hbo3 : s3.g.bo = s1.g.bo + 5 := by rw [hs3]; rfl
  have hco3 : s3.g.cond = s1.g.cond := by rw [hs3]; rfl
  have hok3 : StOK s3 := X0.ok
  -- the need of the subject: the callee's need, one entry at the main label of the call
  have hsp3 : HoonMap.get s3.sofp (s1.g.bo + 4) = some ⟨s1.g.bo + 2, 1, 1⟩ := by
    rw [hs3, bornS_sofp, if_pos rfl]
  have hsf3 : HoonMap.get s3.soft (s1.g.bo + 2) =
      some (bornRec (newRec s1.g.bo 0 b rin subNed (env.sure b) pro out aux ckey) s1.g.bo) := by
    rw [hs3, bornS_soft, if_pos rfl]
  have htg3 : HoonMap.get s3.g.tags (s1.g.bo + 2) = some region := by
    rw [hs3, bornS_tags, if_pos rfl]
  have htg4 : HoonMap.get s3.g.tags (s1.g.bo + 4) = none := by
    rw [hs3, bornS_tags, if_neg (by omega)]
    cases ht : HoonMap.get s1.g.tags (s1.g.bo + 4) with
    | none => rfl
    | some t => have := hok1.tagl _ t ht; omega
  have NP : NewNeed E (rew s1 sa.g.re) s3 region (softLaz (s1.g.bo + 4) subNed) :=
    { once := fun r hr => by
        rw [lazyRegs_softLaz] at hr
        rw [hs3]
        have hlt := (hreg r hr).2
        exact (MID.nodef r (hreg r hr).1 hlt).born _ _ _ (fun d hd e => by
          rw [callOp_defs hpl _ d hd, unproxy_fix hpc] at e; omega) (fun _ e => by
          have e' : pro = r := e
          omega) rfl
      regs := fun r hr => by
        rw [lazyRegs_softLaz] at hr
        exact ⟨(hreg r hr).1, by have := (hreg r hr).2; have := X0.re_le; omega⟩
      nodup := by rw [lazyRegs_softLaz]; exact hnd
      ncond := fun r hr => by rw [lazyRegs_softLaz] at hr; rw [hco3]; exact hsc r hr
      norm := ⟨trivial, fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        rw [hq]; exact hnn⟩
      normB := ⟨trivial, fun e he => by
        rw [show (softLaz _ subNed).ents = [⟨_, [], ⟨subNed, HoonSet.empty⟩⟩] from rfl, List.mem_singleton] at he
        rw [he]; exact hnb⟩
      keys := by
        show ((entries (A 0) (softLaz (s1.g.bo + 4) subNed) whole).map (·.o)).Nodup
        rw [entries_softLaz]
        exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
      lax := by
        have hlax : laxIn false subNed = true := by
          rw [laxIn_ord]; exact laxInO_noLax _ hnlo
        simp [laxOK, softLaz, Sure.bunt, laxIn, hlax]
      cls := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact hEB s3 _ _ _ hsp3 hsf3 rfl hnl (fun r hr => hr) ⟨rfl, rfl, rfl⟩ hneed
      cel := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rw [hs3]
        exact celLab_bornS_ge hok1 _ _ region (Nat.le_refl _)
      par := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rw [hs3]
        exact noPar_bornS_ge hok1 _ _ region (Nat.le_refl _)
      ent := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact ⟨by show s1.g.bo ≤ s1.g.bo + 4; omega, Or.inr (by rw [hsp3]; rfl)⟩
      own := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rw [hs3]
        exact own_bornS hok1 _ _ region rfl (fun hk => by cases hk) (by show s1.g.bo + 2 ≤ s1.g.bo + 4; omega)
      sofp := fun q hq p' hp' => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rw [hsp3] at hp'; cases hp'
        refine ⟨by show s1.g.bo ≤ s1.g.bo + 2; omega, fun e he => ?_⟩
        rw [hsf3] at he; cases he
        exact ⟨by show s1.g.bo ≤ s1.g.bo + 3; omega, by rw [hbo3]; show s1.g.bo + 3 < s1.g.bo + 5; omega⟩
      tag := fun q hq t ht => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rcases ht with ht | ⟨p', hp', ht⟩
        · rw [htg4] at ht; cases ht
        · rw [hsp3] at hp'; cases hp'
          rw [htg3] at ht; cases ht
          exact List.suffix_refl _ }
  have htb3 : ∃ bk, HoonMap.get (unpM s3.g) (jmp0 (s1.g.bo + 3)).there = some bk ∧ bk.par = [] := by
    refine ⟨hopB (s1.g.bo + 2), ?_, rfl⟩
    show HoonMap.get (unpM s3.g) (s1.g.bo + 3) = _
    rw [hs3, bornS_unpM, if_pos rfl]
  have hts3 : HoonMap.get s3.soft (jmp0 (s1.g.bo + 3)).there = none := by
    show HoonMap.get s3.soft (s1.g.bo + 3) = none
    rw [hs3, bornS_soft, if_neg (by omega), if_neg (by omega)]
    exact hok1.soft_none (by omega)
  obtain ⟨VT, hpb, PP, gb, RUN⟩ := direct_tailG_core (gul := gul) env code PreOK.envIf hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X
    (by rw [hs3]; exact EnvIf.born _ _ region hp1 (fun _ => hneed)) (thA := jmp0 (s1.g.bo + 3)) rfl
    htb3 hts3 (by rw [hs3]; exact celLab_bornS_head _ _ _ region) NP h4 h5 h6 h7
    (fun h => absurd (show s1.g.bo + 3 < s1.g.bo from h) (by omega))
    (fun _ h => Bool.noConfusion (show true = false from h))
    (fun _ => by
      rw [hs3]
      exact own_bornS hok1 _ _ region rfl (fun hk => by cases hk) (Nat.le_succ _))
    (fun _ => by
      have ok3 := X.ok
      rw [hs3] at ok3 ⊢
      exact ChainN.born s1 _ _ region hok1 ok3
        (fun t ht => by simp [finTargets, jmp0] at ht; rw [ht]; exact hout) (fun _ => hout))
    (by
      rw [hs3]
      exact bornS_noJmp s1 _ _ region (NoJmp.of_ge hok1 (show s1.g.bo ≤ s1.g.bo + 3 from Nat.le_add_right _ _))
        (Or.inr (Nat.le_refl _))
        (fun hm => by simp [finTargets, jmp0] at hm; omega)
        (fun _ e => by have e' : out = s1.g.bo + 3 := e; omega))
  -- the form of the call block and the birth (`born_call_vw`), and the view of the whole from the set-back base
  -- (2026-12-24: the first conjunct; `PP.vw` is vacuous there, `GoalN` of the set-back base does not hold)
  have VB : Total.VwG (rew s1 sa.g.re) s3 [] out [pro] (softLaz (s1.g.bo + 4) subNed).ents (s1.g.bo + 3) [] := by
    have hok3' := hok3
    rw [hs3] at hok3' ⊢
    exact born_call_vw (b := b) sa.g.re (Nat.le_trans hM (Nat.le_trans hprM (Nat.le_of_lt hre1))) hok1 hok3'
      hpl hout rfl hpc hsc
  have VS : Total.VwTodo →
      Total.VwN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) nex := fun hT =>
    Total.VwG.toN (Total.VwG.then VB (VT hT)
      (by rw [hbo3]; show s1.g.bo ≤ s1.g.bo + 5; omega)
      (by rw [hs3]; show sa.g.re ≤ s1.g.re; exact Nat.le_trans hM (Nat.le_trans hprM (Nat.le_of_lt hre1)))
      (fun q hq => Or.inl (by
        have e : q = ⟨s1.g.bo + 4, [], ⟨subNed, HoonSet.empty⟩⟩ := List.mem_singleton.1 hq
        rw [e]; show s1.g.bo ≤ s1.g.bo + 4; omega))
      (fun l hl h => by
        have hl' : l < s1.g.bo := hl
        rw [hs3, bornS_sofp, if_neg (by omega)] at h
        exact h)
      (fun r hr => Or.inl (by
        have hr' : r ∈ lazyRegs (softLaz (s1.g.bo + 4) subNed) := Total.mem_sideRegs_lazy.1 hr
        rw [lazyRegs_softLaz] at hr'
        exact (hreg r hr').1)))
  refine ⟨VS, hpb, PP ⟨Need.this pro, HoonSet.empty⟩ (jmp0 out) (by
    rw [hs3]
    exact (bornS_jmps s1 _ _ region (T := fun t => t = out)
      (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr ht)
      (fun _ => Or.inr rfl)).base (sa := rew s1 sa.g.re) (Nat.le_refl _) rfl rfl)
    (fun x hx hn hN => by
      have hxp : x ≠ pro := fun e => hn (by rw [lazyRegs_ofSure]; simp [flattenNeed, e])
      rw [hs3]
      exact (NoDef.same (s' := s1) hN rfl rfl rfl).born _ _ _ (fun d hd e => by
        rw [callOp_defs hpl _ d hd, unproxy_fix hpc] at e; exact hxp e.symm) (fun _ e => hxp e.symm) rfl)
    (fun h => absurd (show s1.g.bo + 3 < s1.g.bo from h) (by omega))
    (by
      rw [hs3]
      exact (EJ.born s1 _ _ region hok1 (T := fun t => t = out)
        (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr ht)
        (fun _ => Or.inr rfl)).base (sa := rew s1 sa.g.re) rfl rfl)
    (fun _ => by
      rw [hs3]
      exact bornS_noJmp s1 _ _ region (NoJmp.of_ge hok1 (show s1.g.bo ≤ s1.g.bo + 3 from Nat.le_add_right _ _))
        (Or.inr (Nat.le_refl _))
        (fun hm => by simp [finTargets, jmp0] at hm; omega)
        (fun _ e => by have e' : out = s1.g.bo + 3 := e; omega))
    (fun hs => by rw [hs3]; exact BornP.bornK s1 _ _ region hs (by show (0 : Nat) ≠ 2; decide) _)
    (by
      rw [hs3]
      exact FamXL.born (R := sa.g.re) hok1 (Nat.le_trans hM (Nat.le_trans hprM (Nat.le_of_lt hre1))) _ _ region
        (laz := ofSure ⟨Need.this pro, HoonSet.empty⟩) rfl rfl (by show (0 : Nat) ≠ 2; decide)
        (fun x hx => (callBlk_bregs hpl _ (unproxy_fix hpc) (fun y hy => unproxy_fix (hsc y hy)) out x hx).imp
          (fun e => by rw [e]; simp [ofSure, flattenNeed]) id)
        hun (fun x hx => (hreg x hx).1)
        (fun _ => ⟨by simp [ofSure, flattenNeed, newRec], fun hm => by have := (hreg pro hm).2; omega⟩))
    (by
      rw [hs3]
      exact Names.born (Names.sameU (sa := rew s1 sa.g.re) (sb := s1) rfl (fun _ => rfl) rfl _ _) hok1
        (Nat.le_refl _) _ _ region rfl
        (fun x hx =>
          (callBlk_bregs hpl _ (unproxy_fix hpc) (fun y hy => unproxy_fix (hsc y hy)) out x hx).elim
            (fun e => Or.inr (by rw [e, lazyRegs_ofSure]; simp [flattenNeed]))
            (fun h => Or.inl (hreg x h).1))
        (fun x hx => Or.inl (hreg x hx).1)
        (fun _ => Or.inr (by rw [lazyRegs_ofSure]; simp [flattenNeed, newRec])))
    (fun _ _ _ => VB), gb, ?_⟩
  -- (RUN)
  intro σ w subj rs fuel f Kont hW hN hRA' hO hF hR hS e1 e2
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct env.cod p q b key
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sa.g.re := fun l hl => (hN l hl).1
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
  -- the need of the subject has no sure part: it rides on every run
  have hrq : ∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (softLaz (s1.g.bo + 4) subNed) vp = true := fun vp _ => by
    simp [ridesOn, softLaz, hasParts_bunt]
  obtain ⟨fP, hE1⟩ := RUN w subj rs n f hWr hNr hRA' hO.pred hFp hFq hfol
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr'))
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr'))
    hrq (tbind_isSome2 _ _ _ hS)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | two x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) =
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
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | two x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | zero g =>
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key))) = some r := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w s3 (jmp0 (s1.g.bo + 3))
                  (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, vp, fP) :: rs))) := hE1
            rw [e2', hE1', hs3]
            have hbfit := hfit _ w.trace vp (nommA_prod hO hpv).choose_spec
            by_cases hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true
            · -- every rider has its parts: (BORN)
              rw [born_law0 hok1 out pro ⟨bo', hbo', hpo'⟩ hso hpc hre1 b pl subNed hpl hnlo hnl hnd hsc rin
                (env.sure b) aux ckey region (by rw [← hs3]; exact X0) w vp fP rs hW1 hN1 hRA'
                (fun y hy x hx => by
                  have := rlt y.1 (List.mem_map_of_mem hy) x hx
                  refine ⟨fun hx' => ?_, by omega⟩
                  have := (hreg x hx').1; omega)
                (fun hx' => by have := (hreg pro hx').2; omega)
                hH hO hneed hnb hbfit hcv
                (fun z a hz hza => hO.read hsr n b nb hnb vp hbfit z a hz hza w.trace r hcv)
                Kont (fun v mK hmK => e1 v mK hmK hH)]
              cases r <;> rfl
            · -- a rider lacks a part of its need: the head crashes; the call is not hinted, so the callee
              -- returns ((PURE)), and the rider crashes where the goal takes the product
              have hex : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false := by
                refine Classical.byContradiction fun hne => hH (fun y hy => ?_)
                cases hy' : hasParts y.1.sure y.2.1 with
                | true => rfl
                | false => exact (hne ⟨y, hy, hy'⟩).elim
              rw [born_riders_crash hok1 pl out pro b rin subNed (env.sure b) aux ckey region hnl w vp fP rs
                (fun y hy => by
                  simp only [ridersE, List.mem_flatMap] at hy
                  obtain ⟨r', hr', hy⟩ := hy
                  obtain ⟨q', hq', ho, _⟩ := entries_o hy
                  rw [← ho]; exact (hN1 r'.1 (List.mem_map_of_mem hr')).2 q' hq')
                (fun y hy => (hW1.frames y hy).1) hex]
              obtain ⟨y, hy, hyf⟩ := hex
              have hnh : hinted env.cod (Nomm.n2 p q (some (b, key))) = some false := by
                have := hR y hy
                simpa [ridesOn, hyf] using this
              obtain ⟨v, rfl⟩ := hO.pure hen.pure n b nb (Or.inr (hinted_direct_cod env.cod p q b key hnh)) hnb vp hbfit w.trace r hcv
              show _ = RunSpec.blur (Kont v)
              rw [e2 ⟨y, hy, hyf⟩ v]

/-- **Two stores that agree below `re-gen` run the same** from a block without parameters that is no block of a
bond, under riders whose registers are below `re-gen`. -/
theorem RunS_agree_riders {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (a' : Regs) (rs : List Rider) (hRA : RidersApart rs) (hAg : Agree s.g.re w.store a')
    (hreg : ∀ e ∈ ridersE rs ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    RunS (gul := gul) { w with store := a' } s (jmp0 t) (riders t rs) = RunS (gul := gul) w s (jmp0 t) (riders t rs) := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have n2 : HoonMap.get s.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have hl : labs s (riders t rs) = labs s (ridersS t rs ++ ridersE rs) := by
    rw [labs_append, labs_ridersS n2, labs_riders n2, List.nil_append]
  have eq : ∀ (w0 : World σ), RunS (gul := gul) w0 s (jmp0 t) (riders t rs) =
      RunS (gul := gul) w0 s (jmp0 t) (ridersS t rs ++ ridersE rs) :=
    fun w0 => RunS_reqEq (gul := gul) w0 _ (riders_split t rs hRA) hl
  rw [eq, eq]
  exact RunS_agreeW (gul := gul) hok t ⟨bt, hbt, hpt⟩ hso w a' (ridersS t rs) (ridersS t rs) (ridersE rs)
    (fun q hq => by simp only [ridersS, List.mem_map] at hq; obtain ⟨r, _, rfl⟩ := hq; rfl)
    (fun q hq => by simp only [ridersS, List.mem_map] at hq; obtain ⟨r, _, rfl⟩ := hq; rfl)
    (FRel.fills _ hAg) hreg

set_option maxHeartbeats 1600000 in
/-- **The direct call that is soft, kind 0, toward a goal with a need, `mono` `|`**, from the state `sa` before
`+need-ord-alloc-regs`: the registers of the need of the call up to `M`, `+kerf` from there (`KF`), then
`soft_mid`.  On a product, `+kerf` hands it to the goal's need; the store that the cut filled differs from the
world's only at the registers of the callee's need, which are new in `sa`. -/
theorem soft_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {sa s1 s4 s5 s6 sb : GenSf TM} {M : Nat}
    (hok : StOK sa) (hG : GoalN sa laz th)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hneed : env.need b = some (needToOrd subNed))
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) {out pro : Nat} (KF : KerfPostS (gul := gul) (rew sa M) s1 laz th out pro)
    (hun : ∀ r ∈ flattenNeed subNed, Unused s1 r)
    (pl : Pole) (hpl : CallOp pl b (flattenNeed subNed) pro false)
    (rin : Option Noun) (aux : Option (Nat × Noun)) (ckey : Option Noun)
    (hpl0 : ∀ c : SoftCall, c.b = b → c.rin = rin → c.key = ckey → pl = softCallP c (flattenNeed subNed) pro)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 (s1.g.bo + 3)⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 (s1.g.bo + 3))) region)
        (bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩
          (newRec s1.g.bo 0 b rin subNed (env.sure b) pro out aux ckey) region) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (softLaz (s1.g.bo + 4) subNed) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) (hp1 : EnvIf Ev env.need s1) :
    EnvIf Ev env.need sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code sup (Nomm.n2 p q (some (b, key))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  have hso : HoonMap.get s1.soft out = none := by
    rw [KF.o_eq]; exact KF.soft_keys _ ((StOK_rew hok hM).soft_none (Nat.le_refl _))
  obtain ⟨VS, hpb, PP, gb, RUN⟩ := soft_mid (gul := gul) env snd code hc hen hsr hE hEB rp rq p q b key sup hp hq region hok
    hM hnd hreg hneed hnn hnb (CallMid.of_kerf KF (StOK_rew hok hM) hok hG.regs) hso hun pl hpl rin aux ckey hpl0 h4 h5 h6 h7
    hp1
  refine ⟨hpb, kerf_then_rew hM KF PP VS, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hWs : WOld w sa (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  refine ⟨whole, ?_⟩
  refine RUN w subj rs fuel f (fun v => KS (gul := gul) w sa (CGoalL.next laz th) v whole rs) hWs hN hRA' hO hF hR hS
    (fun v mK hmK _ => ?_) (fun hex v => KS_rider_crash (gul := gul) hG w v whole rs hex)
  -- a product: `+kerf`, then the store that the cut filled is the world's below `re-gen` of `sa`
  have hW0 : WOld { w with store := mK } (rew sa M) (laz :: rs.map (·.1)) :=
    ⟨fun k x hk => by
      by_cases hkS : k ∈ flattenNeed subNed
      · exact (hreg k hkS).2
      · have hk' : HoonMap.get w.store k = some x := by rw [← hmK k hkS]; exact hk
        exact Nat.lt_of_lt_of_le (hW.store k x hk') hM,
     fun e he => by
      obtain ⟨heo, hrg⟩ := hW.frames e he
      exact ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, (hrg y hy).2⟩⟩, by wold_good⟩
  have hN0 : NeedsOK (rew sa M) (rs.map (·.1)) := fun l hl =>
    ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  have J := KF.run { w with store := mK } v whole rs hW0 hN0 hRA hLA
  rw [J, RunS_rew]
  have hta : th = jmp0 th.there := by
    cases th with
    | mk ta tt =>
      have : ta = [] := hG.th_args
      subst this; rfl
  show RunSpec.blur (RunS (gul := gul) { w with store := mK } sa th (riders th.there ((laz, v, whole) :: rs))) =
    RunSpec.blur (RunS (gul := gul) w sa th (about v th.there laz whole ++ riders th.there rs))
  rw [← riders_cons, hta]
  congr 1
  refine RunS_agree_riders hok _ hG.th_blk hG.th_soft w mK _
    (List.pairwise_cons.2 ⟨(List.pairwise_cons.1 hRA).1, hRA'⟩) (fun x hx => ?_) ?_
  · refine hmK x fun hxS => ?_
    have := (hreg x hxS).1; omega
  · intro e he y hy
    rcases List.mem_append.1 he with he | he
    · obtain ⟨r, hr, hrg⟩ := ridersE_regs he
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hG.regs y (hrg y hy)
      · exact (hN r.1 (List.mem_map_of_mem hr)).1 y (hrg y hy)
    · exact ((hW.frames e he).2 y hy).1

/-! ## The model: `callLS` at a soft direct call toward a goal with a need -/

/-- `+soft-bond` of a call whose callee needs nothing crashes (`+ent-ne` is `~`, the `need` fails). -/
theorem softBond_empty (s : GenSf TM) (hd : s.g.drop = false) (call : Nat) (c : SoftCall)
    (hc : HoonMap.get s.soft call = some c) (sur : Sure LS) (hne : sureEmpty sur = true) (region : List Nat) :
    softBond (⟨ofSure sur, jmp0 call⟩ : NextL LS) region s = none := by
  unfold softBond
  have hc' : HoonMap.get s.soft (jmp0 call).there = some c := hc
  have hne' : sureEmpty (ofSure sur).sure = true := hne
  simp [bind, StateT.bind, liftS, emit, oo, emir, setTag, softName, liftO, entNe, hne', hd, pure, StateT.pure,
    emitS, hc']

set_option maxHeartbeats 1600000 in
/-- **The direct call that is soft, toward a goal with a need, `mono` `|`** (the model `callLS` at no memo key,
when the call is not dropped and `sof` is true): `+soft-new` at the block of the call (kind 0), `+soft-bond`,
then `soft_core`.  The callee's need is not empty: the model crashes at `+ent-ne` otherwise. -/
theorem two_callS_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof (made p sup) p q b bNed = true)
    (hdrop : (env.pure b && noneEquivalentL laz) = false)
    (h : callLS env rp rq p q (some (b, none)) sup (CGoalL.next laz th) region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalN sa laz th) (hkeys : KeysOK laz) (hg : Ents E sa laz)
    (hnormA : NormA laz) (hnormB : NormB laz) :
    (EnvIf Ev env.need) sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code sup (Nomm.n2 p q (some (b, none))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hdrop, hbn, hsof, Bool.false_eq_true, if_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  obtain ⟨nx, s0', hsn, hcb⟩ := bind_some hcb
  have hsn' : some ((⟨laz, th⟩ : NextL LS), rew sa M) = some (nx, s0') := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := bind_some hcb
  have KF := kerf_lawS (gul := gul) hk (StOK_rew hok hM) (hG.rew hM) hkeys
    (fun q hq p hp c hc => hE.sh sa q (hg q hq) p hp c hc) hnormA hnormB
  obtain ⟨o, s2, he, hcb⟩ := bind_some hcb
  cases (emit_eq s1 _ KF.ok.nodrop).symm.trans he
  obtain ⟨u, s2', hn, hcb⟩ := bind_some hcb
  rw [softNew_eq] at hn
  cases hn
  have hcb' : some (s1.g.bo, newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
      Termin.hop (jmp0 out)⟩) s1.g.bo
        (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexArg, s3x, hw, h⟩ := bind_some h
  have hsoft : HoonMap.get (newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
      Termin.hop (jmp0 out)⟩) s1.g.bo
        (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)).soft s1.g.bo =
      some (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none) := by
    simp [newS, HoonMap.get_put]
  have hw2 : softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS) region
      (newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)) = some (nexArg, s3x) := by
    unfold withSoft at hw
    have hs : (newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)).isSoft s1.g.bo = true := by
      simp only [GenSf.isSoft, hsoft, Option.isSome_some]
    simp only [hs, ↓reduceIte] at hw
    exact hw
  cases hse : sureEmpty (⟨subNed, HoonSet.empty⟩ : Sure LS) with
  | true =>
    rw [softBond_empty (newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)) KF.ok.nodrop _ _ hsoft _ hse region] at hw2
    cases hw2
  | false =>
    rw [softBond_eq (newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)) KF.ok.nodrop _ _ hsoft _ hse region] at hw2
    cases hw2
    obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
    obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
    obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
    obtain ⟨hpb, PP, R, gb⟩ := soft_core (gul := gul) env snd code hc hen hsr hE hEB rp rq p q b none sup hp hq region hok hG hM
      hnd hreg (by rw [hord]; exact hbn) hnn hnb KF (fun r hr => kerf_unusedS hk (StOK_rew hok hM) (hG.rew hM) hkeys (x := r) (hreg r hr).2
        (fun hl => by have h1 := hG.regs r hl; have h2 := (hreg r hr).1; omega)
        (Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1)))
      (callOpR b (env.ring b) none none (flattenNeed subNed) pro)
      (callOpR_cases b (env.ring b) (flattenNeed subNed) pro) (env.ring b) none none
      (fun c hb hr hk => by simp only [softCallP, hk, hb, hr]) h4 h5 h6
      ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7)
      (PreOK.envIf sa s1 (RecK.of_reqOld (sa := rew sa M) hok.softTop KF.soft_keys KF.req_old) hps)
    exact ⟨hpb, PP, R, gb⟩

/-! ## Toward `%pick` -/

/-- **A goal without a need does the same on two stores that agree below `re-gen`.** -/
theorem KS_flat_agree {s : GenSf TM} (hok : StOK s) {goal : CGoalL LS} (hflat : Flat goal) (hG : GoalOK s goal)
    (w : World σ) (a' : Regs) (v : Noun) (f f' : Form) (rs : List Rider) (hRA : RidersApart rs)
    (hAg : Agree s.g.re w.store a')
    (hreg : ∀ e ∈ ridersE rs ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    KS (gul := gul) { w with store := a' } s goal v f rs = KS (gul := gul) w s goal v f' rs := by
  cases goal with
  | next laz th => exact hflat.elim
  | done => rfl
  | pick z o =>
    obtain ⟨hz, ho, hzb, hob, hzs, hos, _, _⟩ := hG
    have ez : z = jmp0 z.there := by
      cases z with
      | mk ta tt => have : ta = [] := hz; subst this; rfl
    have eo : o = jmp0 o.there := by
      cases o with
      | mk ta tt => have : ta = [] := ho; subst this; rfl
    have e1 : RunS (gul := gul) { w with store := a' } s z (riders z.there rs) = RunS (gul := gul) w s z (riders z.there rs) := by
      rw [ez]; exact RunS_agree_riders (gul := gul) hok _ hzb hzs w a' rs hRA hAg hreg
    have e2 : RunS (gul := gul) { w with store := a' } s o (riders o.there rs) = RunS (gul := gul) w s o (riders o.there rs) := by
      rw [eo]; exact RunS_agree_riders (gul := gul) hok _ hob hos w a' rs hRA hAg hreg
    simp only [KS, e1, e2]
    rfl

/-- **What follows the block of a soft call in the model** (`callEnd` of `RunCallN.lean`, from the state after
`+soft-new`): `+soft-bond`, which hands back the callee's need as one entry at the main label, then the
formula part, `+past`, the subject part toward that need, `+copy`.  The callee's need is not empty. -/
theorem born_end (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (subNed : Need)
    (region : List Nat) (s1 : GenSf TM) (hd : s1.g.drop = false) (B : Blob) (c : SoftCall) {nex : NextL LS}
    {sb : GenSf TM}
    (h : callEnd env rp rq p q subNed region s1.g.bo (newS (emitS s1 B) s1.g.bo c) = some (nex, sb)) :
    ∃ nexFol0 s4 nexFol s5 nexSub s6,
      (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 (s1.g.bo + 3)⟩ : CMS TM (NextL LS))
        else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 (s1.g.bo + 3))) region) (bornS s1 B c region) =
          some (nexFol0, s4) ∧
      liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5) ∧
      rp (CGoalL.next (softLaz (s1.g.bo + 4) subNed) nexFol.th) region s5 = some (nexSub, s6) ∧
      liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb) := by
  unfold callEnd at h
  obtain ⟨nexArg, s3x, hw, h⟩ := bind_some h
  have hsoft : HoonMap.get (newS (emitS s1 B) s1.g.bo c).soft s1.g.bo = some c := by
    simp [newS, HoonMap.get_put]
  have hw2 : softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS) region
      (newS (emitS s1 B) s1.g.bo c) = some (nexArg, s3x) := by
    unfold withSoft at hw
    have hs : (newS (emitS s1 B) s1.g.bo c).isSoft s1.g.bo = true := by
      simp only [GenSf.isSoft, hsoft, Option.isSome_some]
    simp only [hs, ↓reduceIte] at hw
    exact hw
  cases hse : sureEmpty (⟨subNed, HoonSet.empty⟩ : Sure LS) with
  | true =>
    rw [softBond_empty (newS (emitS s1 B) s1.g.bo c) hd _ _ hsoft _ hse region] at hw2
    cases hw2
  | false =>
    rw [softBond_eq (newS (emitS s1 B) s1.g.bo c) hd _ _ hsoft _ hse region] at hw2
    cases hw2
    obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
    obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
    obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
    exact ⟨nexFol0, s4, nexFol, s5, nexSub, s6, h4, h5, h6,
      (twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7⟩

set_option maxHeartbeats 3200000 in
/-- **A soft direct call made by a call op, toward a goal without a need, `mono` `|`**, with or without a memo
key (`soft_flat`): `+simple-next` toward the goal as the case `[%0 1]`, `+kerf`, the block of the call,
`+soft-new` (kind 0), `+soft-bond`, then `soft_mid`; as `call_flat`.  The call toward `%pick` with no key and
the call with an atom key toward `%pick` or `%done` (never a tail call) are its instances. -/
theorem soft_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {goal : CGoalL LS} (hflat : Flat goal) {region : List Nat} {sa s3 sb : GenSf TM} {nex : NextL LS}
    {subNed : Need} {M : Nat} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hneed : env.need b = some (needToOrd subNed))
    (hnn : NoPNN subNed) (hnb : NoBNN subNed) (plf : Nat → Pole) (hpl : ∀ pro, CallOp (plf pro) b (flattenNeed subNed) pro false)
    (rin : Option Noun) (aux : Option (Nat × Noun)) (ckey : Option Noun)
    (hpl0 : ∀ pro (c : SoftCall), c.b = b → c.rin = rin → c.key = ckey →
      plf pro = softCallP c (flattenNeed subNed) pro) {callBlock : Nat}
    (hblk : (liftS (simpleNextL goal) >>= fun nx => kerfS nx >>= fun (out, pro) =>
      liftS (emit ⟨[], [plf pro], Termin.hop (jmp0 out)⟩) >>= fun o =>
        softNew o 0 b rin subNed (env.sure b) pro out aux ckey >>= fun _ => pure o : CMS TM Nat) (rew sa M) =
          some (callBlock, s3))
    (hrest : callEnd env rp rq p q subNed region callBlock s3 = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb goal region nex ∧
      RunEqA ans gul env code sup (Nomm.n2 p q (some (b, key))) goal sa sb nex ∧ Ents E sb nex.laz := by
  have hcb := hblk
  have h := hrest
  obtain ⟨nz, sx, hsn, hcb⟩ := bind_some hcb
  have hz : zeroRun 1 goal (rew sa M) = some (nz, sx) := by
    unfold zeroRun
    rw [if_neg (by decide), cms_bind_some _ hsn, if_pos rfl]
    rfl
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hG0 : GoalOK (rew sa M) goal := by cases goal <;> exact hG
  obtain ⟨hpx, Pq, Eq, gz⟩ := zero_flat (gul := gul) (sup := none) (G := Ents E) (fun s sur => Ents.ofSure E s sur) PreOK.envIf env
    code 1 goal region (rew sa M) sx nz hz hflat (PreOK.envIf.same (s := sa) rfl hps) hok0 hG0
    ⟨hst.norm, hst.keys, hst.laxB⟩
  have hGz : GoalN sx nz.laz nz.th := Pq.goalN hok0 hG0
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := bind_some hcb
  have KF := kerf_lawS (gul := gul) hk Pq.ok hGz Pq.keys (fun q hq => hE.sh _ _ (gz q hq)) Pq.norm Pq.normB
  obtain ⟨o', s2, he, hcb⟩ := bind_some hcb
  cases (emit_eq s1 _ KF.ok.nodrop).symm.trans he
  obtain ⟨u, s2', hn, hcb⟩ := bind_some hcb
  rw [softNew_eq] at hn
  cases hn
  have hcb' : some (s1.g.bo, newS (emitS s1 ⟨[], [plf pro],
      Termin.hop (jmp0 out)⟩) s1.g.bo
        (newRec s1.g.bo 0 b rin subNed (env.sure b) pro out aux ckey)) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexFol0, s4, nexFol, s5, nexSub, s6, h4, h5, h6, h7⟩ :=
    born_end env rp rq p q subNed region s1 KF.ok.nodrop _ _ h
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
      cel_o := KF.cel_o
      pro_ge := by omega
      pro_lt := by omega
      ncond := KF.ncond
      cond_old := fun k hk => by
        rw [KF.cond_old k (by omega)]
        exact Pq.cond_old k hk
      nsoft := by rw [KF.o_eq]; exact KF.soft_keys _ (Pq.ok.soft_none (Nat.le_refl _)) }
  have hso : HoonMap.get s1.soft out = none := by
    rw [KF.o_eq]; exact KF.soft_keys _ (Pq.ok.soft_none (Nat.le_refl _))
  obtain ⟨VS, hpb, PP, gb, RUN⟩ := soft_mid (gul := gul) env snd code hc hen hsr hE hEB rp rq p q b key sup hp hq region hok
    hM hnd hreg hneed hnn hnb MID hso (fun r hr => kerf_unusedS hk Pq.ok hGz Pq.keys (x := r) (Nat.lt_of_lt_of_le (hreg r hr).2 Pq.re_le)
      (fun hl => by have h1 : M ≤ r := (Pq.regs r hl).1; have h2 := (hreg r hr).2; omega)
      (simple_flat_unused hflat hok0 hG0 hsn (hreg r hr).2 (Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1))))
    (plf pro) (hpl pro) rin aux ckey (hpl0 pro) h4 h5 h6 h7
    (PreOK.envIf sx s1 (RecK.of_reqOld Pq.ok.softTop KF.soft_keys KF.req_old) hpx)
  have Pk : PostN (rew sx sa.g.re) sb nz.laz nz.th region nex := by
    exact kerf_then_rew (gul := gul) (sa := rew sx sa.g.re) (M := sx.g.re) (Nat.le_trans hM hrex) KF PP VS
  -- the view of `+kerf` and the case from the set-back base (`kerf_then_vw` of track W; `Pk.vw` is vacuous there)
  refine ⟨hpb, Post.then_rew hM Pq Pk (fun hT =>
    kerf_then_vw (gul := gul) (sa := rew sx sa.g.re) (s := sx) (s1' := rew s1 sa.g.re) KF Pq.ok hGz (VS hT)
      rfl rfl rfl rfl rfl (Nat.le_trans hM hrex) rfl rfl rfl rfl (by show sx.g.bo ≤ s1.g.bo; omega)
      (Nat.le_refl _)), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  refine ⟨whole, ?_⟩
  refine RUN w subj rs fuel f (fun v => KS (gul := gul) w sa goal v whole rs) hW hN hRA hO hF hR hS
    (fun v mK hmK _ => ?_) (fun hex v => KS_flat_crash (gul := gul) hflat hG w v whole rs hD hex)
  have hAg : Agree sa.g.re w.store mK := fun x hx => hmK x (fun hxS => by have := (hreg x hxS).1; omega)
  have hstK : ∀ k x, HoonMap.get mK k = some x → k < M := fun k x hk => by
    by_cases hkS : k ∈ flattenNeed subNed
    · exact (hreg k hkS).2
    · have hk' : HoonMap.get w.store k = some x := by rw [← hmK k hkS]; exact hk
      exact Nat.lt_of_lt_of_le (hW.store k x hk') hM
  have hW0 : WOld { w with store := mK } (rew sa M) (rs.map (·.1)) :=
    ⟨hstK, fun e he => by
      obtain ⟨heo, hrg⟩ := hW.frames e he
      exact ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, (hrg y hy).2⟩⟩, by wold_good⟩
  have hN0 : NeedsOK (rew sa M) (rs.map (·.1)) := fun l hl =>
    ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  -- `+kerf` hands the product to the register of `+simple-next`
  have hW1 : WOld { w with store := mK } sx (nz.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hstK k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW0.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have h1 : M ≤ r := (Pq.regs r hx).1; have h2 : r < M := hlt; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK sx (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN0 l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN0 l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nz.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun y hy x hx hx' => by
      have a : x < M := (hN0 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)).1 x hx'
      have c : M ≤ x := (Pq.regs x hx).1
      omega, hRA⟩
  have hL1 : LabApart sx nz.laz (ridersE rs ++ w.frames) :=
    fun e he _ x hx hxe => by
      have h1 : sa.g.bo ≤ e.o := (Pq.ent e he).1
      rcases List.mem_append.1 hx with hx | hx
      · have h2 : x.o < sa.g.bo := hN0.ridersE_lt hok0 x hx
        omega
      · have h2 : x.o < sa.g.bo := (hW0.frames x hx).1
        omega
  have J : RunS (gul := gul) { w with store := mK } s1 (jmp0 out)
        (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) :: rs)) =
      RunNexS (gul := gul) { w with store := mK } sx nz v whole (riders nz.th.there rs) := by
    have J0 := KF.run { w with store := mK } v whole rs hW1 hN1 hA1 hL1
    rw [riders_cons nz.th.there nz.laz] at J0
    exact J0
  -- the block of `+simple-next` hands it to the `%pick`
  have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
    nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
  obtain ⟨f', hqE0⟩ := Eq { w with store := mK } v rs 1 whole hW0 hN0 hRA hD (hO.oneS hS) (FitsS.simple code 1 v)
    (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
  have hqE : RunSpec.blur (RunNexS (gul := gul) { w with store := mK } sx nz v whole (riders nz.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
        | some (Tone.zero u) => KS (gul := gul) { w with store := mK } (rew sa M) goal u f' rs
        | r => r) := hqE0
  rw [hz1] at hqE
  rw [J, hqE]
  have hd : KS (gul := gul) { w with store := mK } (rew sa M) goal v f' rs = KS (gul := gul) w sa goal v whole rs :=
    (KS_rew (gul := gul) _ sa M _ v f' rs).trans (KS_flat_agree hok hflat hG w mK v f' whole rs hRA hAg (fun e he y hy => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨r, hr, hrg⟩ := ridersE_regs he
        exact (hN r.1 (List.mem_map_of_mem hr)).1 y (hrg y hy)
      · exact ((hW.frames e he).2 y hy).1))
  exact congrArg RunSpec.blur hd

set_option maxHeartbeats 3200000 in
/-- **The direct call that is soft, toward `%pick`, `mono` `|`** (the model `callLS` at no memo key and `sof`
true): `+simple-next` toward the `%pick` as the case `[%0 1]`, `+kerf`, the block of the call, `+soft-new` (kind
0), `+soft-bond`, then `soft_mid`; as `call_flat`. -/
theorem two_callS_pick_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {z o : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof (made p sup) p q b bNed = true)
    (h : callLS env rp rq p q (some (b, none)) sup (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o))
    (hst : StatPre sa (CGoalL.pick z o) region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n2 p q (some (b, none))) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  have hflat : Flat (CGoalL.pick z o) := trivial
  unfold callLS at h
  simp only [hbn, hsof, Bool.false_eq_true, if_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  obtain ⟨nz, sx, hsn, hcb⟩ := bind_some hcb
  have hz : zeroRun 1 (CGoalL.pick z o) (rew sa M) = some (nz, sx) := by
    unfold zeroRun
    rw [if_neg (by decide), cms_bind_some _ hsn, if_pos rfl]
    rfl
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hG0 : GoalOK (rew sa M) (CGoalL.pick z o) := hG
  obtain ⟨hpx, Pq, Eq, gz⟩ := zero_flat (gul := gul) (sup := none) (G := Ents E) (fun s sur => Ents.ofSure E s sur) PreOK.envIf env
    code 1 (CGoalL.pick z o) region (rew sa M) sx nz hz hflat (PreOK.envIf.same (s := sa) rfl hps) hok0 hG0
    ⟨hst.norm, hst.keys, hst.laxB⟩
  have hGz : GoalN sx nz.laz nz.th := Pq.goalN hok0 hG0
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := bind_some hcb
  have KF := kerf_lawS (gul := gul) hk Pq.ok hGz Pq.keys (fun q hq => hE.sh _ _ (gz q hq)) Pq.norm Pq.normB
  obtain ⟨o', s2, he, hcb⟩ := bind_some hcb
  cases (emit_eq s1 _ KF.ok.nodrop).symm.trans he
  obtain ⟨u, s2', hn, hcb⟩ := bind_some hcb
  rw [softNew_eq] at hn
  cases hn
  have hcb' : some (s1.g.bo, newS (emitS s1 ⟨[], [callOpR b (env.ring b) none none (flattenNeed subNed) pro],
      Termin.hop (jmp0 out)⟩) s1.g.bo
        (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none none)) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexFol0, s4, nexFol, s5, nexSub, s6, h4, h5, h6, h7⟩ :=
    born_end env rp rq p q subNed region s1 KF.ok.nodrop _ _ h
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
      cel_o := KF.cel_o
      pro_ge := by omega
      pro_lt := by omega
      ncond := KF.ncond
      cond_old := fun k hk => by
        rw [KF.cond_old k (by omega)]
        exact Pq.cond_old k hk
      nsoft := by rw [KF.o_eq]; exact KF.soft_keys _ (Pq.ok.soft_none (Nat.le_refl _)) }
  have hso : HoonMap.get s1.soft out = none := by
    rw [KF.o_eq]; exact KF.soft_keys _ (Pq.ok.soft_none (Nat.le_refl _))
  obtain ⟨VS, hpb, PP, gb, RUN⟩ := soft_mid (gul := gul) env snd code hc hen hsr hE hEB rp rq p q b none sup hp hq region hok
    hM hnd hreg (by rw [hord]; exact hbn) hnn hnb MID hso (fun r hr => kerf_unusedS hk Pq.ok hGz Pq.keys (x := r) (Nat.lt_of_lt_of_le (hreg r hr).2 Pq.re_le)
      (fun hl => by have h1 : M ≤ r := (Pq.regs r hl).1; have h2 := (hreg r hr).2; omega)
      (simple_flat_unused hflat hok0 hG0 hsn (hreg r hr).2 (Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1))))
    (callOpR b (env.ring b) none none (flattenNeed subNed) pro)
    (callOpR_cases b (env.ring b) (flattenNeed subNed) pro) (env.ring b) none none
    (fun c hb hr hk => by simp only [softCallP, hk, hb, hr]) h4 h5 h6 h7
    (PreOK.envIf sx s1 (RecK.of_reqOld Pq.ok.softTop KF.soft_keys KF.req_old) hpx)
  have Pk : PostN (rew sx sa.g.re) sb nz.laz nz.th region nex := by
    exact kerf_then_rew (gul := gul) (sa := rew sx sa.g.re) (M := sx.g.re) (Nat.le_trans hM hrex) KF PP VS
  -- the view of `+kerf` and the case from the set-back base (`kerf_then_vw` of track W; `Pk.vw` is vacuous there)
  refine ⟨hpb, Post.then_rew hM Pq Pk (fun hT =>
    kerf_then_vw (gul := gul) (sa := rew sx sa.g.re) (s := sx) (s1' := rew s1 sa.g.re) KF Pq.ok hGz (VS hT)
      rfl rfl rfl rfl rfl (Nat.le_trans hM hrex) rfl rfl rfl rfl (by show sx.g.bo ≤ s1.g.bo; omega)
      (Nat.le_refl _)), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  refine ⟨whole, ?_⟩
  refine RUN w subj rs fuel f (fun v => KS (gul := gul) w sa (CGoalL.pick z o) v whole rs) hW hN hRA hO hF hR hS
    (fun v mK hmK _ => ?_) (fun hex v => KS_flat_crash (gul := gul) hflat hG w v whole rs hD hex)
  have hAg : Agree sa.g.re w.store mK := fun x hx => hmK x (fun hxS => by have := (hreg x hxS).1; omega)
  have hstK : ∀ k x, HoonMap.get mK k = some x → k < M := fun k x hk => by
    by_cases hkS : k ∈ flattenNeed subNed
    · exact (hreg k hkS).2
    · have hk' : HoonMap.get w.store k = some x := by rw [← hmK k hkS]; exact hk
      exact Nat.lt_of_lt_of_le (hW.store k x hk') hM
  have hW0 : WOld { w with store := mK } (rew sa M) (rs.map (·.1)) :=
    ⟨hstK, fun e he => by
      obtain ⟨heo, hrg⟩ := hW.frames e he
      exact ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, (hrg y hy).2⟩⟩, by wold_good⟩
  have hN0 : NeedsOK (rew sa M) (rs.map (·.1)) := fun l hl =>
    ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  -- `+kerf` hands the product to the register of `+simple-next`
  have hW1 : WOld { w with store := mK } sx (nz.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hstK k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW0.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have h1 : M ≤ r := (Pq.regs r hx).1; have h2 : r < M := hlt; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK sx (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN0 l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN0 l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nz.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun y hy x hx hx' => by
      have a : x < M := (hN0 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)).1 x hx'
      have c : M ≤ x := (Pq.regs x hx).1
      omega, hRA⟩
  have hL1 : LabApart sx nz.laz (ridersE rs ++ w.frames) :=
    fun e he _ x hx hxe => by
      have h1 : sa.g.bo ≤ e.o := (Pq.ent e he).1
      rcases List.mem_append.1 hx with hx | hx
      · have h2 : x.o < sa.g.bo := hN0.ridersE_lt hok0 x hx
        omega
      · have h2 : x.o < sa.g.bo := (hW0.frames x hx).1
        omega
  have J : RunS (gul := gul) { w with store := mK } s1 (jmp0 out)
        (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) :: rs)) =
      RunNexS (gul := gul) { w with store := mK } sx nz v whole (riders nz.th.there rs) := by
    have J0 := KF.run { w with store := mK } v whole rs hW1 hN1 hA1 hL1
    rw [riders_cons nz.th.there nz.laz] at J0
    exact J0
  -- the block of `+simple-next` hands it to the `%pick`
  have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
    nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
  obtain ⟨f', hqE0⟩ := Eq { w with store := mK } v rs 1 whole hW0 hN0 hRA hD (hO.oneS hS) (FitsS.simple code 1 v)
    (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
  have hqE : RunSpec.blur (RunNexS (gul := gul) { w with store := mK } sx nz v whole (riders nz.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
        | some (Tone.zero u) => KS (gul := gul) { w with store := mK } (rew sa M) (CGoalL.pick z o) u f' rs
        | r => r) := hqE0
  rw [hz1] at hqE
  rw [J, hqE]
  have hd : KS (gul := gul) { w with store := mK } (rew sa M) (CGoalL.pick z o) v f' rs = KS (gul := gul) w sa (CGoalL.pick z o) v whole rs :=
    (KS_rew (gul := gul) _ sa M _ v f' rs).trans (KS_flat_agree hok hflat hG w mK v f' whole rs hRA hAg (fun e he y hy => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨r, hr, hrg⟩ := ridersE_regs he
        exact (hN r.1 (List.mem_map_of_mem hr)).1 y (hrg y hy)
      · exact ((hW.frames e he).2 y hy).1))
  exact congrArg RunSpec.blur hd

/-! ## The tail call: toward `%done` (kind 1) -/

section bornRunEq1
variable {s1 : GenSf TM}

set_option maxHeartbeats 1600000 in
/-- **`born_run_eq` for a tail call (kind 1)**: the block of the call is the jump op `fin` alone.  With tries the
callee is called in its subject version on `subjectOf`, and its answer is the outcome of the run. -/
theorem born_run_eq1 (hok : StOK s1) (fin : Termin) (bl : Bell) (rin : Option Noun) (subNed : Need)
    (sur : NeedOrd) (aux : Option (Nat × Noun)) (key : Option Noun) (region : List Nat)
    (hnl : noLax subNed = true) (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo) (hF : ∀ q ∈ w.frames, q.o < s1.g.bo)
    {s3 : GenSf TM} (hs3 : s3 = bornS s1 ⟨[], [], fin⟩
      (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) region)
    {LL : List Req} (hLL : LL = riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames) :
    RunS (gul := gul) w s3 (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
      match fills w.store (ridersS (s1.g.bo + 3) rs) with
      | none => some (Tone.two w.trace)
      | some m1 => match softCut sur bl.less subNed x 1 1 with
        | none => some (Tone.two w.trace)
        | some ct =>
          if ct.tries = [] then
            (runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st
              (fillTries ct.tries (fillOwn ct.own m1)) w.trace ⟨[], s1.g.bo⟩).map (·.1)
          else
            (((subjectOf (ct.tries.map fun t => (t.1, t.2.1))
                (fillTries ct.tries (fillOwn ct.own m1)) subNed 1 bl.less).bind fun S =>
              w.O.call w.st bl true [S] w.trace gul).map (·.1)) := by
  -- the blocks and the hooks of the born state
  have hb3 : HoonMap.get (unpM s3.g) (s1.g.bo + 3) = some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 2))⟩ := by
    rw [hs3, bornS_unpM, if_pos rfl]; rfl
  have hb2 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) = some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 1))⟩ := by
    rw [hs3, bornS_unpM, if_neg (by omega), if_pos rfl]; rfl
  have hb1 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 s1.g.bo)⟩ := by
    rw [hs3, bornS_unpM, if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
  have hso3 : HoonMap.get s3.soft (s1.g.bo + 3) = none := by
    rw [hs3, bornS_soft, if_neg (by omega), if_neg (by omega)]; exact hok.soft_none (by omega)
  have hso1 : HoonMap.get s3.soft (s1.g.bo + 1) = none := by
    rw [hs3, bornS_soft, if_neg (by omega), if_neg (by omega)]; exact hok.soft_none (by omega)
  have hso2 : HoonMap.get s3.soft (s1.g.bo + 2) =
      some (bornRec (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) s1.g.bo) := by
    rw [hs3, bornS_soft, if_pos rfl]
  -- where the requests are
  have hR : ∀ q ∈ riders (s1.g.bo + 3) rs, q.o = s1.g.bo + 3 ∨ q.o < s1.g.bo := fun q hq => by
    rcases mem_riders hq with h | h
    · exact Or.inl h
    · exact Or.inr (hE q h)
  have hLL' : LL = (⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ : Req) :: (⟨s1.g.bo + 4, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) ::
      (riders (s1.g.bo + 3) rs ++ w.frames) := by
    rw [hLL, riders_cons]; rfl
  have hrest : ∀ q ∈ riders (s1.g.bo + 3) rs ++ w.frames, q.o = s1.g.bo + 3 ∨ q.o < s1.g.bo := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hR q hq
    · exact Or.inr (hF q hq)
  have f3 : LL.filter (·.o == s1.g.bo + 3) = ⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ :: ridersS (s1.g.bo + 3) rs := by
    rw [hLL', List.filter_cons, List.filter_cons, List.filter_append, riders_at_self _ rs
      (fun q hq => by have := hE q hq; omega), filter_o_nil (fun q hq => by have := hF q hq; omega)]
    simp
  have fN : ∀ k, k ≠ s1.g.bo + 3 → k ≠ s1.g.bo + 4 → s1.g.bo ≤ k → LL.filter (·.o == k) = [] := by
    intro k h3 h4 hk
    rw [hLL', List.filter_cons, List.filter_cons, filter_o_nil (fun q hq => by
      rcases hrest q hq with h | h <;> omega)]
    simp only [beq_iff_eq]
    rw [if_neg (by intro e; exact h3 e.symm), if_neg (by intro e; exact h4 e.symm)]
  have fill_bunt : ∀ m, fillReq m (⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ : Req) = some m := fun m => by
    show fillReq m ⟨s1.g.bo + 3, ⟨Need.none, HoonSet.empty⟩, x, fP⟩ = some m
    rw [fillReq_nolook]; rfl
  -- the head
  rw [RunS_eq, ← hLL]
  show (runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st w.store w.trace ⟨[], s1.g.bo + 3⟩).map _ = _
  rw [runSoft_hookHop (s1.g.bo + 3) _ hb3, f3, fills_cons, fill_bunt, Option.bind_some]
  cases hm1 : fills w.store (ridersS (s1.g.bo + 3) rs) with
  | none => rfl
  | some m1 =>
  simp only [(softX_inert hso3).1, (softX_inert hso3).2, Option.bind_some]
  -- the block of the bond
  rw [show jmp0 (s1.g.bo + 2) = ⟨[], s1.g.bo + 2⟩ from rfl]
  rw [runSoft_hookHop (s1.g.bo + 2) _ hb2, fN _ (by omega) (by omega) (by omega)]
  have hpend : pend s3 LL (s1.g.bo + 2) = some [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] := by
    rw [hLL', hs3]
    exact pend_born _ _ region hok [_] _ _ rfl (fun q hq => by rw [List.mem_singleton.1 hq]; simp)
      (fun q hq => by rcases hrest q hq with h | h <;> omega) hnl
  have htk : ∀ m, takenAt s3 LL (s1.g.bo + 2) (bornRec (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) s1.g.bo) m =
      some [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] := fun m => by
    rw [takenAt_eq, hpend]; rfl
  have hcut : cutAll sur bl.less [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] =
      (softCut sur bl.less subNed x 1 1).map fun c => ⟨c.own ++ [], c.tries ++ []⟩ := by
    rw [cutAll_one]
    unfold cutOne
    rw [if_pos (by rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a))]
  have hfill : (softX w.O gul s3 LL).fill (s1.g.bo + 2) m1 =
      some ((softCut sur bl.less subNed x 1 1).map fun c =>
        fillTries (c.tries ++ []) (fillOwn (c.own ++ []) m1)) := by
    simp only [softX, hso2, softFill, htk, Option.map_some]
    show some ((cutAll sur bl.less _).map _) = _
    rw [hcut, Option.map_map]
    rfl
  rw [show fills m1 ([] : List Req) = some m1 from rfl]
  dsimp only
  rw [hfill, Option.bind_some]
  cases hct : softCut sur bl.less subNed x 1 1 with
  | none => rfl
  | some ct =>
  simp only [Option.map_some, List.append_nil]
  have hjump : ∀ st m tr, (softX w.O gul s3 LL).jump (s1.g.bo + 2) st m tr =
      softJump w.O gul s3 LL (s1.g.bo + 2)
        (bornRec (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) s1.g.bo) st m tr := fun st m tr => by
    simp only [softX, hso2]
  rw [hjump]
  unfold softJump
  rw [htk, Option.bind_some]
  show ((Option.bind (cutAll sur bl.less _) _).bind _).map _ = _
  rw [hcut, hct, Option.map_some, Option.bind_some]
  simp only [List.append_nil, filter_tryFails hct]
  by_cases hnil : ct.tries = []
  · rw [if_pos hnil]
    rw [if_pos (by rw [hnil]; rfl), Option.bind_some]
    rw [show jmp0 (s1.g.bo + 1) = ⟨[], s1.g.bo + 1⟩ from rfl]
    rw [runSoft_hop_block (s1.g.bo + 1) _ hb1 (softX_inert hso1), fN _ (by omega) (by omega) (by omega)]
    rfl
  · rw [if_neg hnil]
    rw [if_neg (by intro e; exact hnil (List.map_eq_nil_iff.1 e))]
    simp only [newRec, bornRec, softKno_mk1]
    cases hS : subjectOf (ct.tries.map fun t => (t.1, t.2.1))
        (fillTries ct.tries (fillOwn ct.own m1)) subNed 1 bl.less with
    | none => rfl
    | some S =>
      simp only [Option.bind_some, if_true, ite_true]
      cases hc : w.O.call w.st bl true [S] w.trace gul with
      | none => rfl
      | some r => rfl

end bornRunEq1

set_option maxHeartbeats 3200000 in
/-- **(BORN), a tail call (kind 1)**: the run from the head of a born tail call, every rider having its parts, is
what the callee does on the product `x` of the subject part, up to the content of mean frames: a cut that
crashes is (SURE-READ) (`hsure`); no try is the jump op on the parts, which the oracle answers as the code table
does (`OracleOK`, first clause); tries are the subject version on `subjectOf` ((BLIND), (ORACLE-S)). -/
theorem born_law1 {s1 : GenSf TM} (hok : StOK s1) (fin : Termin) (bl : Bell) (subNed : Need)
    (hfin : fin = Termin.jmp bl (flattenNeed subNed) ∨ ∃ n, fin = Termin.jmf bl (flattenNeed subNed) n)
    (hnlo : ordNoLax (needToOrd subNed) = true) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (rin : Option Noun) (sur : NeedOrd) (aux : Option (Nat × Noun)) (key : Option Noun) (region : List Nat)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) {code : Bell → Option Nomm} {env : CallEnv}
    {n : Nat} (hO : OracleAtA w.O ans gul code env (n + 1) 0) (hneed : env.need bl = some (needToOrd subNed)) {nb : Nomm} (hnb : code bl = some nb)
    (hfit : SkaModel.Fits bl.less x) {r : Tone} (hr : ans.ask n w.trace x bl = some r)
    (hsure : ∀ z a, sureAt z sur bl.less = some true → slot? z x = some (Noun.atom a) → r = Tone.two w.trace) :
    RunSpec.blur (RunS (gul := gul) w (bornS s1 ⟨[], [], fin⟩ (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) region)
      (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs))) =
      RunSpec.blur (some r) := by
  have hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hF : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  rw [born_run_eq1 hok fin bl rin subNed sur aux key region hnl w x fP rs hE hF rfl rfl]
  obtain ⟨m1, hm1⟩ := Option.isSome_iff_exists.1 (fills_ridersS_isSome (s1.g.bo + 3) rs w.store hH)
  rw [hm1]
  dsimp only
  have hx1 : slot? 1 x = some x := slot?_one x
  cases hct : softCut sur bl.less subNed x 1 1 with
  | none =>
    obtain ⟨z, a, hz, hza⟩ := softCut_none_sure sur bl.less x subNed x 1 (by omega) hx1 hct
    obtain rfl := hsure z a hz hza
    rfl
  | some ct =>
  dsimp only
  by_cases hnil : ct.tries = []
  · rw [if_pos hnil]
    -- no try: the noun fits, and the jump op asks the oracle on the parts
    have hfx : fits subNed x = true := softCut_nil_fits sur bl.less subNed x 1 1 ct hct hnil
    obtain ⟨m0, hm0⟩ : ∃ m0, fillNeed whole subNed x HoonMap.empty = some m0 := by
      have := fillNeed_isSome whole subNed x HoonMap.empty
      rw [hfx] at this
      exact Option.isSome_iff_exists.1 this
    obtain ⟨vals, hvals, hrd0⟩ := fill_split whole subNed x HoonMap.empty m0 hnlo hnd hm0
    obtain ⟨ct', hct', _, hget⟩ := softCut_holds (flattenNeed subNed) sur bl.less subNed x 1 1 m0 hnl
      (holds_fill whole subNed x HoonMap.empty m0 hm0 hnd) hnd
    rw [hct] at hct'
    cases hct'
    have hrd : (flattenNeed subNed).mapM (fun y => read y (fillTries ct.tries (fillOwn ct.own m1)))
        = some vals := by
      rw [← hrd0]
      exact mapM_congr_mem (fun y hy => by
        unfold read
        rw [← fillOwnC_all (flattenNeed subNed) ct.own m1 (softCut_regs sur bl.less subNed x 1 1 ct hct).1,
          hget m1 y hy hy])
    obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
      (hO.args w.st bl nb x vals w.trace r n (Nat.lt_succ_self n) hnb hfit (by rw [hneed]; exact hvals) hr (by wold_good))
    -- the block of the call
    have hblk0 := jump_blk (s0 := s1) bl fin subNed hfin hsc
    rw [get_unpM_emitS, if_pos rfl] at hblk0
    have hbc : HoonMap.get (unpM (bornS s1 ⟨[], [], fin⟩
        (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) region).g) s1.g.bo = some ⟨[], [], fin⟩ := by
      rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      exact hblk0
    have hsoc : HoonMap.get (bornS s1 ⟨[], [], fin⟩
        (newRec s1.g.bo 1 bl rin subNed sur 0 0 aux key) region).soft s1.g.bo = none := by
      rw [bornS_soft, if_neg (by omega), if_pos rfl]
    have hfc : (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames).filter
        (·.o == s1.g.bo) = [] := by
      refine filter_o_nil (fun q hq => ?_)
      rcases List.mem_append.1 hq with hq | hq
      · rw [riders_cons] at hq
        rcases List.mem_append.1 hq with hq | hq
        · simp only [about_eq, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp
          · simp only [entries, softLaz, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
              or_false] at hq
            rw [hq]; simp
        · rcases mem_riders hq with h | h
          · omega
          · have := hE q h; omega
      · have := hF q hq; omega
    have hst := blockStep_jump w.O gul fin bl (flattenNeed subNed) s1.g.bo [] w.st w.st
      (fillTries ct.tries (fillOwn ct.own m1))
      (fillTries ct.tries (fillOwn ct.own m1)) w.trace vals ton hfin rfl hrd hcall
    rw [runSoft_eq]
    show RunSpec.blur (Option.map _ ((HoonMap.get _ s1.g.bo).bind _)) = _
    rw [hbc, Option.bind_some, stepX_inert (softX_inert hsoc), hfc, hst]
    exact hbl
  · rw [if_neg hnil]
    -- tries: the subject version on `subjectOf`
    obtain ⟨S, hS, hreb⟩ := subjectOf_reb sur bl.less x (ct.tries.map fun t => (t.1, t.2.1))
      (fillTries ct.tries (fillOwn ct.own m1))
      (fun p hp => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        exact softCut_slot sur bl.less x subNed x 1 ct (by omega) hx1 hct t ht)
      subNed x 1 bl.less ct (by omega) hx1 hct hnl hfit
      (fun t ht => List.mem_map.2 ⟨t, ht, rfl⟩)
      (fun o ho => by
        rw [(fillTries_loc ct.tries).out _ o.1 (fun ⟨t, ht, hin⟩ =>
          softCut_own_tries sur bl.less subNed x 1 1 ct hct hnd o ho t ht hin)]
        exact fillOwn_get_mem ct.own m1 o ho (softCut_own_nodup sur bl.less subNed x 1 1 ct hct hnd))
    rw [hS, Option.bind_some]
    obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
      (hO.soft w.st bl nb (needToOrd subNed) x S w.trace r n (by omega) hnb hneed hfit hreb hr (by wold_good))
    rw [hcall]
    exact hbl

/-- **The need that a born call hands to its subject part is new** (`NewNeed`) for the state `s0` before the
registers of the call, when the block of the call is emitted in `s1`, at the `bo-gen` of `s0`. -/
theorem born_newNeed {need : Bell → Option NeedOrd} {E : GenSf TM → Req → Prop} (hEB : BornIn need E)
    {s0 s1 : GenSf TM} (hok1 : StOK s1) (h01 : s0.g.bo = s1.g.bo) (B : Blob) (c : SoftCall) (region : List Nat)
    (subNed : Need) (hreg : ∀ r ∈ flattenNeed subNed, s0.g.re ≤ r ∧ r < s1.g.re) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none) (hnn : NoPNN subNed) (hnb : NoBNN subNed)
    (hnlo : ordNoLax (needToOrd subNed) = true) (hcq : c.req = []) (hcn : c.ned = subNed)
    (hcb : need c.b = some (needToOrd subNed))
    (hno : ∀ r ∈ flattenNeed subNed, NoDef (bornS s1 B c region) r) (hpl : c.plain = s1.g.bo)
    (hep : c.kin = 2 → ∀ ep body, c.aux = some (ep, body) → ep < s1.g.bo) :
    NewNeed E s0 (bornS s1 B c region) region (softLaz (s1.g.bo + 4) subNed) := by
  have hnl : noLax subNed = true := by rw [noLax_ord]; exact hnlo
  have hsp3 : HoonMap.get (bornS s1 B c region).sofp (s1.g.bo + 4) = some ⟨s1.g.bo + 2, 1, 1⟩ := by
    rw [bornS_sofp, if_pos rfl]
  have hsf3 : HoonMap.get (bornS s1 B c region).soft (s1.g.bo + 2) = some (bornRec c s1.g.bo) := by
    rw [bornS_soft, if_pos rfl]
  have htg3 : HoonMap.get (bornS s1 B c region).g.tags (s1.g.bo + 2) = some region := by
    rw [bornS_tags, if_pos rfl]
  have htg4 : HoonMap.get (bornS s1 B c region).g.tags (s1.g.bo + 4) = none := by
    rw [bornS_tags, if_neg (by omega)]
    cases ht : HoonMap.get s1.g.tags (s1.g.bo + 4) with
    | none => rfl
    | some t => have := hok1.tagl _ t ht; omega
  exact
    { once := fun r hr => by rw [lazyRegs_softLaz] at hr; exact hno r hr
      regs := fun r hr => by
        rw [lazyRegs_softLaz] at hr
        exact ⟨(hreg r hr).1, (hreg r hr).2⟩
      nodup := by rw [lazyRegs_softLaz]; exact hnd
      ncond := fun r hr => by rw [lazyRegs_softLaz] at hr; rw [bornS_cond]; exact hsc r hr
      norm := ⟨trivial, fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        rw [hq]; exact hnn⟩
      normB := ⟨trivial, fun e he => by
        rw [show (softLaz _ subNed).ents = [⟨_, [], ⟨subNed, HoonSet.empty⟩⟩] from rfl, List.mem_singleton] at he
        rw [he]; exact hnb⟩
      keys := by
        show ((entries (A 0) (softLaz (s1.g.bo + 4) subNed) whole).map (·.o)).Nodup
        rw [entries_softLaz]
        exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
      lax := by
        have hlax : laxIn false subNed = true := by
          rw [laxIn_ord]; exact laxInO_noLax _ hnlo
        simp [laxOK, softLaz, Sure.bunt, laxIn, hlax]
      cls := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact hEB _ _ _ _ hsp3 hsf3 hcq hnl (fun r hr => by
          show r ∈ flattenNeed c.ned
          rw [hcn]; exact hr) ⟨hcn.symm, rfl, rfl⟩
          (by show need c.b = some (needToOrd c.ned); rw [hcn]; exact hcb)
      cel := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact celLab_bornS_ge hok1 B c region (Nat.le_refl _)
      par := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact noPar_bornS_ge hok1 B c region (Nat.le_refl _)
      ent := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact ⟨by show s0.g.bo ≤ s1.g.bo + 4; omega, Or.inr (by rw [hsp3]; rfl)⟩
      own := fun q hq => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        exact own_bornS hok1 B c region hpl hep (by show s1.g.bo + 2 ≤ s1.g.bo + 4; omega)
      sofp := fun q hq p' hp' => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rw [hsp3] at hp'; cases hp'
        refine ⟨by show s0.g.bo ≤ s1.g.bo + 2; omega, fun e he => ?_⟩
        rw [hsf3] at he; cases he
        exact ⟨by show s0.g.bo ≤ s1.g.bo + 3; omega, by show s1.g.bo + 3 < s1.g.bo + 5; omega⟩
      tag := fun q hq t ht => by
        rw [entries_softLaz, List.mem_singleton] at hq
        subst hq
        rcases ht with ht | ⟨p', hp', ht⟩
        · rw [htg4] at ht; cases ht
        · rw [hsp3] at hp'; cases hp'
          rw [htg3] at ht; cases ht
          exact List.suffix_refl _ }

set_option maxHeartbeats 3200000 in
/-- **The direct call that is soft, toward `%done`, `mono` `|`** (the model `callLS` at no memo key and `sof`
true; Hoon lines 4035 to 4045): the tail call, `+soft-new` of kind 1 at its block, `+soft-bond`, then the ending
shared by the paths of a direct call toward the callee's need at the main label.  The riders of a run toward
`%done` have their parts (`DoneRiders`), and (BORN) of a tail call (`born_law1`) is the outcome. -/
theorem two_callS_done_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof (made p sup) p q b bNed = true)
    (h : callLS env rp rq p q (some (b, none)) sup CGoalL.done region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) :
    (EnvIf Ev env.need) sb ∧ Post sa sb CGoalL.done region nex ∧
      RunEqA ans gul env code sup (Nomm.n2 p q (some (b, none))) CGoalL.done sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hbn, hsof, Bool.false_eq_true, if_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  obtain ⟨o', s3', he, hcb⟩ := bind_some hcb
  cases (emit_eq (rew sa M) _ hok.nodrop).symm.trans he
  obtain ⟨u, s2', hn, hcb⟩ := bind_some hcb
  rw [softNew_eq] at hn
  cases hn
  have hcb' : some (sa.g.bo, newS (emitS (rew sa M) ⟨[], [], jumpOpR b (env.ring b) none (flattenNeed subNed)⟩)
      sa.g.bo (newRec sa.g.bo 1 b (env.ring b) subNed (env.sure b) 0 0 none none)) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexFol0, s4, nexFol, s5, nexSub, s6, h4, h5, h6, h7⟩ :=
    born_end env rp rq p q subNed region (rew sa M) hok.nodrop _ _ h
  have hfin := jumpOpR_cases b (env.ring b) (flattenNeed subNed)
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get (rew sa M).g.cond r = none := fun r hr' =>
    cond_none_of_ge hok (hreg r hr').1
  have hnlo : ordNoLax (needToOrd subNed) = true := by rw [hord]; exact hen.nolax b bNed hbn
  have hnl : noLax subNed = true := by rw [noLax_ord]; exact hnlo
  have hneed : env.need b = some (needToOrd subNed) := by rw [hord]; exact hbn
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 = bornS (rew sa M) ⟨[], [], jumpOpR b (env.ring b) none (flattenNeed subNed)⟩
      (newRec sa.g.bo 1 b (env.ring b) subNed (env.sure b) 0 0 none none) region := ⟨_, rfl⟩
  have X0 : CallExt (rew sa M) s3 region := by
    rw [hs3]
    refine born_ext hok0 _ ?_ ?_ ?_ _ (fun h1 => absurd rfl h1) (fun x hx => (hreg x hx).2)
      (fun h0 => by simp [newRec] at h0) rfl region
      (by intro t ht; rcases hfin with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht) rfl hnd hsc
      (hen.surNoLax b _ hneed) (hen.bell b _ hneed) (fun hk => by cases hk) (fun hk => by cases hk)
      (Nat.le_succ 1) (fun hk => by cases hk) (fun _ => rfl) (fun h1 => absurd rfl h1)
      (fun h0 => by simp [newRec] at h0)
    · intro t ht
      rcases hfin with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht
    · intro x hx
      simp [Opt.blockDefs] at hx
    · intro x hx
      rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hx <;> simp [Opt.finRegs] at hx <;> exact (hreg x hx).2
  have X : CallExt sa s3 region := X0.rew (N := sa.g.re) hM
  rw [← hs3] at h4
  have NP : NewNeed E sa s3 region (softLaz (sa.g.bo + 4) subNed) := by
    rw [hs3]
    exact born_newNeed (s0 := sa) (s1 := rew sa M) hEB hok0 rfl _ _ region subNed (fun r hr => hreg r hr) hnd hsc hnn hnb
      hnlo rfl rfl hneed
      (fun r hr => (NoDef.same (s' := rew sa M) (NoDef.of_ge hok (hreg r hr).1) rfl rfl rfl).born _ _ _
        (by simp [Opt.blockDefs]) (fun h0 => by simp [newRec] at h0) rfl) rfl (fun hk => by cases hk)
  have htb3 : ∃ bk, HoonMap.get (unpM s3.g) (jmp0 (sa.g.bo + 3)).there = some bk ∧ bk.par = [] := by
    refine ⟨hopB (sa.g.bo + 2), ?_, rfl⟩
    show HoonMap.get (unpM s3.g) ((rew sa M).g.bo + 3) = _
    rw [hs3, bornS_unpM, if_pos rfl]
    rfl
  have hts3 : HoonMap.get s3.soft (jmp0 (sa.g.bo + 3)).there = none := by
    show HoonMap.get s3.soft ((rew sa M).g.bo + 3) = none
    rw [hs3, bornS_soft, if_neg (by omega), if_neg (by omega)]
    exact hok0.soft_none (by omega)
  obtain ⟨VT, hpb, PP, gb, RUN⟩ := direct_tailG_core (gul := gul) env code PreOK.envIf hE rp rq p q hp hq region
    (s1 := sa) (fun o h => unpM_lt hok h) X
    (by rw [hs3]; exact EnvIf.born _ _ region (PreOK.envIf.same (s := sa) (s' := rew sa M) rfl hps) (fun _ => hneed))
    (thA := jmp0 (sa.g.bo + 3)) rfl htb3 hts3 (by rw [hs3]; exact celLab_bornS_head _ _ _ region) NP h4 h5 h6 h7
    (fun h => absurd (show sa.g.bo + 3 < sa.g.bo from h) (by omega))
    (fun _ h => Bool.noConfusion (show true = false from h))
    (fun _ => by
      rw [hs3]
      exact own_bornS hok0 _ _ region rfl (fun hk => by cases hk) (Nat.le_succ _))
    (fun _ => by
      have ok3 := X.ok
      rw [hs3] at ok3 ⊢
      exact ChainN.born (rew sa M) _ _ region hok0 ok3
        (fun t ht => by rcases hfin with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht)
        (fun h1 => absurd rfl h1))
    (by
      rw [hs3]
      exact bornS_noJmp (rew sa M) _ _ region
        (NoJmp.of_ge hok0 (show (rew sa M).g.bo ≤ sa.g.bo + 3 from Nat.le_add_right _ _))
        (Or.inr (Nat.le_refl _))
        (fun hm => by rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hm <;> simp [finTargets] at hm)
        (fun h1 => absurd rfl h1))
  -- the flat view of the blocks of the birth, from no head: `VwG.born` at a label that is no block (`bo-gen`),
  -- read from the flat side (`VwG.toHG`); the block of the jump op reads the registers of the born entry
  have VB : Total.VwHG sa s3 [] (softLaz (sa.g.bo + 4) subNed).ents (sa.g.bo + 3) [] := by
    have ok3 := X.ok
    rw [hs3] at ok3 ⊢
    have hb := Total.VwG.born (s1 := rew sa M) (out := sa.g.bo) (E := [])
      (eb := ⟨sa.g.bo + 4, [], ⟨subNed, HoonSet.empty⟩⟩) (ga := []) (gb := []) hok0 ok3
      (fun j hj => by rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hj <;> simp [Opt.getJmps] at hj)
      rfl (fun e he => nomatch he) rfl
      (fun r hr => by
        rcases hr with ⟨op, hop, _⟩ | hr
        · cases hop
        · rw [finRegs_renFin] at hr
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
          have hy' : y ∈ flattenNeed subNed := by
            rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hy <;> simpa [Opt.finRegs] using hy
          rw [unproxy_fix (hsc y hy')]
          exact Or.inr hy')
      (fun r hr => nomatch hr)
    refine Total.VwG.toHG (Total.VwG.rewBase (sa := sa) hb rfl rfl rfl rfl rfl hM) ?_
      (NoJmp.of_ge hok (Nat.le_refl _)).blk (hok.soft_none (Nat.le_refl _))
    cases hbk : HoonMap.get sa.g.blocks sa.g.bo with
    | none => rfl
    | some b0 => exact absurd (hok.lab _ _ hbk).1 (Nat.lt_irrefl _)
  refine ⟨hpb, PostN.toFlat CGoalL.done (PP Sure.bunt ⟨[], sa.g.bo⟩ (by
    rw [hs3]
    exact (bornS_jmps (rew sa M) _ _ region (T := fun t => t = sa.g.bo)
      (fun t ht => by rcases hfin with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht)
      (fun h1 => absurd rfl h1)).base (sa := sa) (Nat.le_refl _) rfl rfl)
    (fun x hx _ hN => by
      rw [hs3]
      exact (NoDef.same (s' := rew sa M) hN rfl rfl rfl).born _ _ _
        (by simp [Opt.blockDefs]) (fun h0 => by simp [newRec] at h0) rfl)
    (fun h => absurd (show sa.g.bo + 3 < sa.g.bo from h) (by omega))
    (by
      rw [hs3]
      exact (EJ.born (rew sa M) _ _ region hok0 (T := fun t => t = sa.g.bo)
        (fun t ht => by rcases hfin with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht)
        (fun h1 => absurd rfl h1)).base (sa := sa) rfl rfl)
    (fun _ => by
      rw [hs3]
      exact bornS_noJmp (rew sa M) _ _ region
        (NoJmp.of_ge hok0 (show (rew sa M).g.bo ≤ sa.g.bo + 3 from Nat.le_add_right _ _))
        (Or.inr (Nat.le_refl _))
        (fun hm => by rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hm <;> simp [finTargets] at hm)
        (fun h1 => absurd rfl h1))
    (fun hs => by
      rw [hs3]; exact BornP.bornK (rew sa M) _ _ region hs (by show (1 : Nat) ≠ 2; decide) _)
    (by
      rw [hs3]
      exact FamXL.born (s1 := rew sa M) (R := sa.g.re) hok0 hM _ _ region (laz := ofSure Sure.bunt) rfl rfl
        (by show (1 : Nat) ≠ 2; decide)
        (fun x hx => Or.inr (by
          have hx' : x ∈ Opt.finRegs (renFin (unproxy (rew sa M).g.cond)
              (jumpOpR b (env.ring b) none (flattenNeed subNed))) := by
            simpa [bregs, renBlob] using hx
          rw [finRegs_renFin] at hx'
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
          have hy' : y ∈ flattenNeed subNed := by
            rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hy <;> simpa [Opt.finRegs] using hy
          rw [unproxy_fix (hsc y hy')]; exact hy'))
        (fun r hr => Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1)) (fun x hx => (hreg x hx).1)
        (fun h0 => by simp [newRec] at h0))
    (by
      rw [hs3]
      exact Names.born (Names.sameU (sa := sa) (sb := rew sa M) rfl (fun _ => rfl) rfl _ _) hok0
        (Nat.le_refl _) _ _ region rfl
        (fun x hx => Or.inl (by
          have hx' : x ∈ Opt.finRegs (renFin (unproxy (rew sa M).g.cond)
              (jumpOpR b (env.ring b) none (flattenNeed subNed))) := by
            simpa [bregs, renBlob] using hx
          rw [finRegs_renFin] at hx'
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
          have hy' : y ∈ flattenNeed subNed := by
            rcases hfin with e | ⟨n, e⟩ <;> rw [e] at hy <;> simpa [Opt.finRegs] using hy
          rw [unproxy_fix (hsc y hy')]; exact (hreg y hy').1))
        (fun x hx => Or.inl (hreg x hx).1)
        (fun h0 => by simp [newRec] at h0)) (fun _ hok' hG' => (GoalN.no_fake hok' hG' rfl).elim))
    (fun hT => Total.VwHG.toF (VB.then (VT hT) X.bo_le X.re_le (fun q hq => by
        rcases List.mem_singleton.1 hq with rfl
        exact Nat.le_add_right _ _)
      (fun r hr => by
        have hr' : r ∈ flattenNeed subNed := by
          simpa [Total.sideRegs, softLaz, ofSure] using hr
        exact (hreg r hr').1))), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := hD rfl
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct env.cod p q b none
  have hW0 : WOld w (rew sa M) (rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hM, fun e he =>
      ⟨(hW.frames e he).1, fun r hr' =>
        ⟨Nat.lt_of_lt_of_le ((hW.frames e he).2 r hr').1 hM, ((hW.frames e he).2 r hr').2⟩⟩, by wold_good⟩
  have hN0 : NeedsOK (rew sa M) (rs.map (·.1)) := fun l hl =>
    ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  have hrq : ∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (softLaz (sa.g.bo + 4) subNed) vp = true := fun vp _ => by
    simp [ridesOn, softLaz, hasParts_bunt]
  obtain ⟨fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp hFq hfol
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr'))
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr'))
    hrq (tbind_isSome2 _ _ _ hS)
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) with
      | some (Tone.zero u) => KS (gul := gul) w sa CGoalL.done u whole rs
      | r => r)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | two x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) =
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
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | two x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | zero g =>
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none))) = some r := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w s3 (jmp0 (sa.g.bo + 3))
                  (riders (sa.g.bo + 3) ((softLaz (sa.g.bo + 4) subNed, vp, fP) :: rs))) := hE1
            rw [e2', hE1', hs3]
            have hbfit := hfit _ w.trace vp (nommA_prod hO hpv).choose_spec
            refine (born_law1 (s1 := rew sa M) hok0 _ b subNed hfin hnlo hnl hnd hsc (env.ring b) (env.sure b) none
              none region w vp fP rs hW0 hN0 hH hO hneed hnb hbfit hcv
              (fun z a hz hza => hO.read hsr n b nb hnb vp hbfit z a hz hza w.trace r hcv)).trans ?_
            cases r <;> rfl

/-! ## The law of the soft direct call -/

/-- **The law of the direct call that is soft, without a memo key, `mono` `|`** (`[%2 p q ~ b ~]` when `sof` of
Hoon line 4019 is true), whatever soft calls are open, in every class of needs given entry by entry that holds
the born entry (`BornIn`): from the laws of `p` and `q`, `CodeOK`, `EnvOK` and (SURE-READ).  Toward a goal
with a need the call is dropped when the callee is pure and the need asks nothing (`two_dropS`, as when not
soft), and made otherwise (`two_callS_soft`); toward `%pick` it is made (`two_callS_pick_soft`); toward `%done`
it is the tail call (`two_callS_done_soft`). -/
theorem law_two_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) (sup : Option Nomm) (p q : Nomm)
    (b : Bell) {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof (made p sup) p q b bNed = true)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n2 p q (some (b, none)))) env code sup
      (Nomm.n2 p q (some (b, none))) := by
  have e : (runLCS2 env snd sup (Nomm.n2 p q (some (b, none))) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q (some (b, none)) sup := by
    funext goal region
    rw [runLCS2]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · cases goal with
    | next laz th => exact hflat.elim
    | done => exact two_callS_done_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b sup hp.next hq.next hbn hsof hr hps hok
    | pick z o =>
      exact two_callS_pick_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b sup hp.next hq.next hbn hsof hr hps hok hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b none sup hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_callS_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b sup hp.next hq.next hbn hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

/-! ## The soft call with a memo key that is an atom

The need of the call is the callee's need (`b-ned`, Hoon lines 3956 to 3960), its block is `+key-block` of the
call op `%cam` under every goal, and when the call is soft that block gets `+soft-new` of kind 0 with the key in
its record (`keyBlockS`): the call is never a tail call, so toward `%done` it is `soft_flat` as toward `%pick`. -/

set_option maxHeartbeats 1600000 in
/-- **The soft direct call with an atom memo key, toward a goal with a need, `mono` `|`**: as `two_callS_soft`,
with `%cam` for `%cal` and the key in the record of `+soft-new`. -/
theorem two_camS_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (a : Nat) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof (made p sup) p q b bNed = true)
    (hdrop : (env.pure b && noneEquivalentL laz) = false)
    (h : callLS env rp rq p q (some (b, some (Noun.atom a))) sup (CGoalL.next laz th) region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalN sa laz th) (hkeys : KeysOK laz) (hg : Ents E sa laz)
    (hnormA : NormA laz) (hnormB : NormB laz) :
    (EnvIf Ev env.need) sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code sup (Nomm.n2 p q (some (b, some (Noun.atom a)))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hdrop, hbn, memoNeed, hsof, Bool.false_eq_true, if_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
  unfold keyBlockS at hcb
  obtain ⟨nx, s0', hsn, hcb⟩ := bind_some hcb
  have hsn' : some ((⟨laz, th⟩ : NextL LS), rew sa M) = some (nx, s0') := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := bind_some hcb
  have KF := kerf_lawS (gul := gul) hk (StOK_rew hok hM) (hG.rew hM) hkeys
    (fun q hq p hp c hc => hE.sh sa q (hg q hq) p hp c hc) hnormA hnormB
  obtain ⟨o, s2, he, hcb⟩ := bind_some hcb
  cases (emit_eq s1 _ KF.ok.nodrop).symm.trans he
  obtain ⟨u, s2', hn, hcb⟩ := bind_some hcb
  rw [softNew_eq] at hn
  cases hn
  have hcb' : some (s1.g.bo, newS (emitS s1 ⟨[], [Pole.cam b (flattenNeed subNed) pro (Noun.atom a)],
      Termin.hop (jmp0 out)⟩) s1.g.bo
        (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a)))) = some (callBlock, s3) := hcb
  cases hcb'
  obtain ⟨nexArg, s3x, hw, h⟩ := bind_some h
  have hsoft : HoonMap.get (newS (emitS s1 ⟨[], [Pole.cam b (flattenNeed subNed) pro (Noun.atom a)],
      Termin.hop (jmp0 out)⟩) s1.g.bo
        (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a)))).soft s1.g.bo =
      some (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a))) := by
    simp [newS, HoonMap.get_put]
  have hw2 : softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 s1.g.bo⟩ : NextL LS) region
      (newS (emitS s1 ⟨[], [Pole.cam b (flattenNeed subNed) pro (Noun.atom a)],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a)))) = some (nexArg, s3x) := by
    unfold withSoft at hw
    have hs : (newS (emitS s1 ⟨[], [Pole.cam b (flattenNeed subNed) pro (Noun.atom a)],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a)))).isSoft s1.g.bo = true := by
      simp only [GenSf.isSoft, hsoft, Option.isSome_some]
    simp only [hs, ↓reduceIte] at hw
    exact hw
  cases hse : sureEmpty (⟨subNed, HoonSet.empty⟩ : Sure LS) with
  | true =>
    rw [softBond_empty (newS (emitS s1 ⟨[], [Pole.cam b (flattenNeed subNed) pro (Noun.atom a)],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a)))) KF.ok.nodrop _ _ hsoft _ hse region] at hw2
    cases hw2
  | false =>
    rw [softBond_eq (newS (emitS s1 ⟨[], [Pole.cam b (flattenNeed subNed) pro (Noun.atom a)],
        Termin.hop (jmp0 out)⟩) s1.g.bo
          (newRec s1.g.bo 0 b (env.ring b) subNed (env.sure b) pro out none (some (Noun.atom a)))) KF.ok.nodrop _ _ hsoft _ hse region] at hw2
    cases hw2
    obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
    obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
    obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
    obtain ⟨hpb, PP, R, gb⟩ := soft_core (gul := gul) env snd code hc hen hsr hE hEB rp rq p q b _ sup hp hq region hok hG hM
      hnd hreg (by rw [hord]; exact hbn) hnn hnb KF (fun r hr => kerf_unusedS hk (StOK_rew hok hM) (hG.rew hM) hkeys (x := r) (hreg r hr).2
        (fun hl => by have h1 := hG.regs r hl; have h2 := (hreg r hr).1; omega)
        (Unused.reSet.1 (Unused.of_ge hok (hreg r hr).1)))
      (Pole.cam b (flattenNeed subNed) pro (Noun.atom a))
      (Or.inr (Or.inr ⟨_, rfl⟩)) (env.ring b) none (some (Noun.atom a))
      (fun c hb hr hk => by simp only [softCallP, hk, hb]) h4 h5 h6
      ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7)
      (PreOK.envIf sa s1 (RecK.of_reqOld (sa := rew sa M) hok.softTop KF.soft_keys KF.req_old) hps)
    exact ⟨hpb, PP, R, gb⟩

set_option maxHeartbeats 1600000 in
/-- **The soft direct call with an atom memo key, toward a goal without a need (`%pick` or `%done`), `mono` `|`**
(`soft_flat` at `%cam`). -/
theorem two_camS_soft_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (a : Nat) (sup : Option Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {goal : CGoalL LS} (hflat : Flat goal) {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof (made p sup) p q b bNed = true)
    (h : callLS env rp rq p q (some (b, some (Noun.atom a))) sup goal region sa = some (nex, sb))
    (hps : EnvIf Ev env.need sa) (hok : StOK sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region) :
    (EnvIf Ev env.need) sb ∧ Post sa sb goal region nex ∧
      RunEqA ans gul env code sup (Nomm.n2 p q (some (b, some (Noun.atom a)))) goal sa sb nex ∧ Ents E sb nex.laz := by
  cases goal
  case next laz th => exact hflat.elim
  all_goals
    unfold callLS at h
    simp only [hbn, memoNeed, hsof] at h
    obtain ⟨subNed, s0, ha, h⟩ := bind_some h
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
    obtain ⟨callBlock, s3, hcb, h⟩ := bind_some h
    unfold keyBlockS at hcb
    exact soft_flat (gul := gul) env snd code hc hen hsr hE hEB rp rq p q b _ sup hp hq hflat hM hnd hreg
      (by rw [hord]; exact hbn) hnn hnb (fun pro => Pole.cam b (flattenNeed subNed) pro (Noun.atom a))
      (fun _ => Or.inr (Or.inr ⟨_, rfl⟩)) (env.ring b) none (some (Noun.atom a))
      (fun pro c hb hr hk => by simp only [softCallP, hk, hb]) hcb h hps hok hG hst

/-- **The law of the soft direct call `[%2 p q ~ b ~ k]` with a memo key `k` that is an atom, `mono` `|`** (`sof`
of Hoon line 4019 is true), whatever soft calls are open, in a class of needs given entry by entry that holds the
entry a soft call is born with (`BornIn`): from the laws of `p` and `q`, `CodeOK`, `EnvOK` and `SureRead`.  The
call is dropped as `two_dropS`, or made by `%cam` toward every goal, never as a tail call. -/
theorem law_two_cam_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) (sup : Option Nomm) (p q : Nomm)
    (b : Bell) (a : Nat) {bNed : NeedOrd} (hbn : env.need b = some bNed)
    (hsof : env.sof (made p sup) p q b bNed = true)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n2 p q (some (b, some (Noun.atom a))))) env code sup
      (Nomm.n2 p q (some (b, some (Noun.atom a)))) := by
  have e : (runLCS2 env snd sup (Nomm.n2 p q (some (b, some (Noun.atom a)))) :
        CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q (some (b, some (Noun.atom a))) sup := by
    funext goal region
    rw [runLCS2]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · exact two_camS_soft_flat (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b a sup hp.next hq.next hflat hbn hsof hr hps hok
      hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b _ sup hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_camS_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b a sup hp.next hq.next hbn hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

end Formalization.SkaModel.RunSpec
