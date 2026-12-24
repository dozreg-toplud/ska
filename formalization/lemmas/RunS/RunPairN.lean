import lemmas.RunS.RunPairGoal
import lemmas.RunS.RunSplitSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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

`pair_tailN` is `pair_tailGoal` for a part toward a need `lazP` with entries, at blocks and at soft labels, in
a class of needs with (PIECE) at the states of the run (`hEP`): the entries of `lazP` are at new blocks or at blocks of entries of the
goal's need (`hPe`), its registers are new or the goal's (`hPr`), and the tag at an entry of it, or at the
block of the bond of its call, is one that the goal allows (`hPt`); the blocks of the bonds and the heads of
the calls of its labels are new or those of the goal's need (`hPb`, `hPl`), and an old label of it was a label
(`hPo`).  The need that rides and `lazP` may hold entries AT THE SAME BLOCKS (the two halves of one entry of the
goal, SPEC-CASES section 7.4 (a)): `+copy` merges them (`mergeOK_of_tidy`), and a block that holds an entry of
both is no soft label (`hAp`).

Since 2026-12-16 (it was stated with no entry at a soft label, `hNS`): the two needs may hold entries at
DIFFERENT labels of ONE soft call (the pieces that `+soft-split` makes of one entry).  The run of `p` then
gives requests to a call that a label of the need that rides names: the class of that need after the run is
`EntClass.grow` with the clause of SPEC-CASES section 7.4 (b) (`PostN.req_old`), the fields `blk` and `ent_tag`
read that the record keeps its head (`ReqOld`), and the two needs change places among the requests by (PERM)
(`RunS_swapN`, from `RunS_perm`) in place of `riders_swap`.  The run takes `LabApart` of the goal's need.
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

/-- The requests of one need about a noun meet `SoftReqs`: the need has each label once and each register once,
below `re-gen`, and is in the class (PIECE). -/
theorem softReqs_about {s : GenSf TM} {l : Lazy LS} {t : Nat} (ht : HoonMap.get s.sofp t = none) (hk : KeysOK l)
    (hnd : (lazyRegs l).Nodup) (hlt : ∀ r ∈ lazyRegs l, r < s.g.re) (hP : SoftPiece s l) (v : Noun) (f : Form) :
    SoftReqs s (about v t l f) := by
  have hsub : (labs s (about v t l f)).Sublist (about v t l f) := List.filter_sublist
  refine ⟨?_, (sublist_regsOf hsub).nodup (by rw [regsOf_about]; exact hnd),
    fun q hq r hr => hlt r (about_regs (mem_labs hq) r hr), fun q hq p c hp hc z hz r hr => ?_⟩
  · rw [labs_about ht]
    have hsub2 : (labs s (entries v l f)).Sublist (entries v l f) := List.filter_sublist
    refine (hsub2.map _).nodup ?_
    rw [entries_reV, List.map_map]
    exact hk
  · rw [labs_about ht] at hq
    obtain ⟨q', hq', ho', hs'⟩ := entries_o (mem_labs hq)
    rw [← ho'] at hp
    rw [← hs'] at hr
    exact (hP q' hq' p hp c hc).2 z hz r hr

/-- **Two needs about two nouns change places among the requests of a run** ((PERM)): each need has each label
and each register once and is in the class (PIECE), the two are apart in registers, and an entry of one and an
entry of the other at one block are at no soft label. -/
theorem RunS_swapN (w : World σ) {s : GenSf TM} (hok : StOK s) {j : Jmp} (hja : j.args = [])
    (hnl : HoonMap.get s.sofp j.there = none) (hlt : j.there < s.g.bo) (hso : HoonMap.get s.soft j.there = none)
    {l1 l2 : Lazy LS} (k1 : KeysOK l1) (k2 : KeysOK l2) (n1 : (lazyRegs l1).Nodup) (n2 : (lazyRegs l2).Nodup)
    (r1 : ∀ r ∈ lazyRegs l1, r < s.g.re) (r2 : ∀ r ∈ lazyRegs l2, r < s.g.re)
    (P1 : SoftPiece s l1) (P2 : SoftPiece s l2)
    (hap : ∀ a ∈ entries (A 0) l1 whole, ∀ b ∈ entries (A 0) l2 whole, a.o = b.o → HoonMap.get s.sofp a.o = none)
    (rs : List Rider) {va vb : Noun} {fa fb : Form}
    (hW : WOld w s (l1 :: l2 :: rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hRA : RidersApart ((l1, va, fa) :: (l2, vb, fb) :: rs)) (v1 : Noun) (f1 : Form) (v2 : Noun) (f2 : Form) :
    RunS (gul := gul) w s j (about v1 j.there l1 f1 ++ riders j.there ((l2, v2, f2) :: rs)) =
      RunS (gul := gul) w s j (about v2 j.there l2 f2 ++ riders j.there ((l1, v1, f1) :: rs)) := by
  have dPF : ∀ x, x ∈ lazyRegs l1 → x ∈ lazyRegs l2 → False := fun x h1 h2 =>
    (List.pairwise_cons.1 hRA).1 (l2, vb, fb) List.mem_cons_self x h1 h2
  have hSP : SoftReqs s (about v1 j.there l1 f1) := softReqs_about hnl k1 n1 r1 P1 v1 f1
  have hSF : SoftReqs s (about v2 j.there l2 f2) := softReqs_about hnl k2 n2 r2 P2 v2 f2
  have hSS : SoftReqs s (about v1 j.there l1 f1 ++ about v2 j.there l2 f2) := by
    refine hSP.append hSF (fun a ha b hb heq => ?_)
      (fun a ha b hb r hr hr' => dPF r (about_regs (mem_labs ha) r hr) (about_regs (mem_labs hb) r hr'))
    rw [labs_about hnl] at ha hb
    obtain ⟨a', ha', hoa, _⟩ := entries_o (mem_labs ha)
    obtain ⟨b', hb', hob, _⟩ := entries_o (mem_labs hb)
    have hsa : (HoonMap.get s.sofp a.o).isSome = true := (List.mem_filter.1 ha).2
    have hn := hap a' ha' b' hb' (hoa.trans (heq.trans hob.symm))
    rw [hoa] at hn
    rw [hn] at hsa; cases hsa
  have hreg : ∀ r, r ∈ regsOf (labs s (about v1 j.there l1 f1 ++ about v2 j.there l2 f2)) →
      r ∈ lazyRegs l1 ∨ r ∈ lazyRegs l2 := fun r hr => by
    obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 hr
    rcases List.mem_append.1 (mem_labs ha) with h | h
    · exact Or.inl (about_regs h r hra)
    · exact Or.inr (about_regs h r hra)
  have hTT : ∀ q ∈ labs s (riders j.there rs ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned,
      r < s.g.re ∧ r ∉ regsOf (labs s (about v1 j.there l1 f1 ++ about v2 j.there l2 f2)) := by
    intro q hq r hr
    rcases List.mem_append.1 (mem_labs hq) with hq1 | hq1
    · simp only [riders, List.mem_flatMap] at hq1
      obtain ⟨x, hx, hqx⟩ := hq1
      have hrx : r ∈ lazyRegs x.1 := about_regs hqx r hr
      refine ⟨(hN x.1 (List.mem_map.2 ⟨x, hx, rfl⟩)).1 r hrx, fun hm => ?_⟩
      rcases hreg r hm with h | h
      · exact (List.pairwise_cons.1 hRA).1 x (List.mem_cons_of_mem _ hx) r h hrx
      · exact (List.pairwise_cons.1 (List.pairwise_cons.1 hRA).2).1 x hx r h hrx
    · obtain ⟨_, hfr⟩ := hW.frames q hq1
      refine ⟨(hfr r hr).1, fun hm => ?_⟩
      rcases hreg r hm with h | h
      · exact (hfr r hr).2 l1 List.mem_cons_self h
      · exact (hfr r hr).2 l2 (List.mem_cons_of_mem _ List.mem_cons_self) h
  have hAA : (about v1 j.there l1 f1 ++ about v2 j.there l2 f2).Pairwise ApartR := pairwise_of_nodup (by
    rw [regsOf_append, regsOf_about, regsOf_about]
    exact List.nodup_append.2 ⟨n1, n2, fun a ha b hb e => dPF a ha (by rw [e]; exact hb)⟩)
  have key : ∀ j' : Jmp, j' = jmp0 j.there →
      RunS (gul := gul) w s j' (about v1 j.there l1 f1 ++ (about v2 j.there l2 f2 ++ riders j.there rs)) =
      RunS (gul := gul) w s j' (about v2 j.there l2 f2 ++ (about v1 j.there l1 f1 ++ riders j.there rs)) := by
    intro j' hj
    subst hj
    rw [← List.append_assoc, ← List.append_assoc]
    exact (RunS_perm (gul := gul) w hok (riders j.there rs) List.perm_append_comm hAA hSS hTT j.there hlt hso).symm
  rw [riders_cons, riders_cons]
  refine key j ?_
  cases hth : j with
  | mk ta tt =>
    rw [hth] at hja
    have hta' : ta = [] := hja
    subst hta'; rfl

set_option maxHeartbeats 3200000 in
/-- **The run of a part `p` toward a need `lazP` with entries, with the need `nexFol` of what came before
riding, and `+copy`**, in a class of needs with (PIECE), when what came before was a call
toward a goal `[%next lazG thG]` from the state `s1` (`PQ`). -/
theorem pair_tailN (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEP : ∀ s q, pre s → StOK s → E s q → PieceQ s q)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s5 s6 s7 : GenSf TM} {lazG : Lazy LS} {thG : Jmp} {lazP : Lazy LS}
    {nexFol : NextL LS} (PQ : PostNH s1 s5 lazG thG region nexFol)
    (hQ : Total.VwTodo → StOK s1 → GoalN s1 lazG thG →
      Total.VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned) (nexFol.laz.ents ++ lazP.ents)
        nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned))
    (hNJf : NoJmp s5 nexFol.th.there)
    (hPr : ∀ r ∈ lazyRegs lazP, (s1.g.re ≤ r ∨ r ∈ lazyRegs lazG) ∧ r < s5.g.re)
    (hPn : (lazyRegs lazP).Nodup)
    (hPc : ∀ r ∈ lazyRegs lazP, HoonMap.get s5.g.cond r = none) (hPon : Once s5 lazP)
    (hPF : ∀ r ∈ lazyRegs lazP, r ∉ lazyRegs nexFol.laz)
    (hPe : ∀ q ∈ entries (A 0) lazP whole,
      (s1.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) lazG whole, e.o = q.o) ∧ EntAt s5 q.o)
    (hPt : ∀ q ∈ entries (A 0) lazP whole, ∀ t, (HoonMap.get s5.g.tags q.o = some t ∨
        ∃ p, HoonMap.get s5.sofp q.o = some p ∧ HoonMap.get s5.g.tags p.o = some t) →
      region <:+ t ∨ ∃ q' ∈ entries (A 0) lazG whole, HoonMap.get s1.g.tags q'.o = some t ∨
        ∃ p', HoonMap.get s1.sofp q'.o = some p' ∧ HoonMap.get s1.g.tags p'.o = some t)
    (hPb : ∀ o, o < s1.g.bo → SoftBlk s5 lazP o → SoftBlk s1 lazG o)
    (hPl : ∀ q ∈ entries (A 0) lazP whole, ∀ p, HoonMap.get s5.sofp q.o = some p →
      s1.g.bo ≤ p.o ∨ ∃ e ∈ entries (A 0) lazG whole, ∃ p', HoonMap.get s1.sofp e.o = some p' ∧ p'.o = p.o)
    (hPo : ∀ q ∈ entries (A 0) lazP whole, q.o < s1.g.bo → (HoonMap.get s5.sofp q.o).isSome = true →
      (HoonMap.get s1.sofp q.o).isSome = true)
    (hAp : ∀ q ∈ entries (A 0) lazP whole, ∀ e ∈ entries (A 0) nexFol.laz whole, q.o = e.o →
      HoonMap.get s5.sofp q.o = none)
    (hPnorm : NormA lazP) (hPk : KeysOK lazP) (hPlax : laxOK lazP = true) (hPnormB : NormB lazP)
    (gPE : Ents E s5 lazP) (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next lazP nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hPlx : nexFol.th.there < s1.g.bo → noLax lazG.sure.ned = true → noLax lazP.sure.ned = true)
    (hOwE : ∀ q ∈ entries (A 0) lazP whole, Own s5 q.o)
    (hPC : ∀ q ∈ entries (A 0) lazP whole, CelLab s5 q.o)
    (hPP : ∀ q ∈ entries (A 0) lazP whole, NoPar s5 q.o) (hPR : EntReg s1 lazG lazP)
    (hOwT : nexFol.th.there < s1.g.bo → noLax lazP.sure.ned = false → Own s5 nexFol.th.there)
    (hPN : FamG s1 lazG → GFree s5 lazP ∧ PendFam s5 lazP) :
    pre s7 ∧ PostN s1 s7 lazG thG region nex ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (lazG :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart ((lazG, A 0, whole) :: rs) →
      LabApart s1 lazG (ridersE rs ++ w.frames) →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero vp) =>
              RunNexS (gul := gul) w s5 nexFol subj fc (riders nexFol.th.there ((lazP, vp, fP) :: rs))
          | x => x)) := by
  have b35 := PQ.bo_le
  have r35 := PQ.re_le
  -- the run of `p`
  have hG5 : GoalN s5 lazP nexFol.th :=
    ⟨PQ.th_args, PQ.th_blk, PQ.th_soft, fun q hq => (hPe q hq).2, fun r hr => (hPr r hr).2, hPn, hPc, hPon,
      ⟨fun h => (by
        by_cases hc : s1.g.bo ≤ nexFol.th.there
        · exact PQ.own.th hc
        · exact hOwT (Nat.lt_of_not_le hc) h), hOwE⟩, ⟨PQ.celG.thC, hPC, hPP⟩⟩
  obtain ⟨hp6, PP, EP, gP⟩ := hp lazP nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5 gPE
    ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact hPnorm),
      fun l h => (by rw [List.mem_singleton.1 h]; exact hPk),
      fun l h => (by rw [List.mem_singleton.1 h]; exact ⟨hPlax, hPnormB⟩)⟩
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
  have blk5 : ∀ q ∈ entries (A 0) lazP whole, HoonMap.get s5.sofp q.o = none →
      HoonMap.get s6.sofp q.o = none := fun q hq hn => (up56 _ (hPe q hq).2 hn).2
  -- a label of the need that rides is no entry of `lazP`: the run of `p` leaves it
  have sp56F : ∀ e ∈ entries (A 0) nexFol.laz whole,
      ((HoonMap.get s6.sofp e.o).isSome = true ∨ (HoonMap.get s5.sofp e.o).isSome = true) →
      HoonMap.get s6.sofp e.o = HoonMap.get s5.sofp e.o := fun e he hs => by
    refine PP.sofp_old e.o (eF e he).2 (fun q hq heq => ?_)
    have h5 := hAp q hq e he heq
    have h6 := blk5 q hq h5
    rw [heq] at h5 h6
    rw [h5, h6] at hs
    rcases hs with hs | hs <;> cases hs
  have hspF : ∀ e ∈ nexFol.laz.ents, HoonMap.get s6.sofp e.o = HoonMap.get s5.sofp e.o := fun e he => by
    by_cases hs : (HoonMap.get s6.sofp e.o).isSome = true ∨ (HoonMap.get s5.sofp e.o).isSome = true
    · exact sp56F ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) hs
    · have a : HoonMap.get s6.sofp e.o = none := by
        cases h : HoonMap.get s6.sofp e.o with
        | none => rfl
        | some v => exact absurd (Or.inl (by rw [h]; rfl)) hs
      have b : HoonMap.get s5.sofp e.o = none := by
        cases h : HoonMap.get s5.sofp e.o with
        | none => rfl
        | some v => exact absurd (Or.inr (by rw [h]; rfl)) hs
      rw [a, b]
  -- the last step
  have CP : CopyPre s6 nexSub nexFol.laz :=
    { goal := PP.goalN
      cel2 := fun q hq => PP.celKeep _ (eF q hq).2 (PQ.celG.entC q hq)
      par2 := fun q hq => PP.parKeep _ (eF q hq).2 (PQ.celG.entP q hq)
      own2 := fun q hq => PP.own.old.1 _ (eF q hq).2 (PQ.own.g.ent q hq)
      once2 := fun x hx => PP.defs x (PQ.regs x hx).2 (fun h => hPF x h hx) (PQ.once x hx)
      ent := fun q hq => by
        cases hn : HoonMap.get s5.sofp q.o with
        | none => exact (up56 _ (PQ.ent q hq).2 hn).1
        | some p0 => exact Or.inr (by rw [sp56F q hq (Or.inr (by rw [hn]; rfl)), hn]; rfl)
      apart := fun e he m hm hem => by
        have hm' : (⟨m.o, m.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nexFol.laz whole :=
          List.mem_map.2 ⟨m, hm, rfl⟩
        have he' : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nexSub.laz whole :=
          List.mem_map.2 ⟨e, he, rfl⟩
        rcases (PP.ent _ he').1 with h | ⟨e1, he1, h1⟩
        · have h' : s5.g.bo ≤ e.o := h
          have h2 : m.o < s5.g.bo := (eF _ hm').2
          omega
        · have h1' : e1.o = e.o := h1
          have h6 := blk5 e1 he1 (hAp e1 he1 _ hm' (h1'.trans hem))
          rw [h1'] at h6; exact h6
      regs := fun x hx => by have := (rFol x hx).2; omega
      nodup := List.nodup_append.2 ⟨PP.nodup, PQ.nodup, fun a ha b hb e => dSF a ha (by rw [e]; exact hb)⟩
      ncond := fun x hx => by rw [PP.cond_old x (rFol x hx).2]; exact PQ.ncond x hx
      merge := mergeOK_of_tidy PP.keys PQ.keys PQ.norm PP.lax PQ.lax }
  have L := copy_law (gul := gul) h7 PP.ok CP
  have TY := copyPost_tidy h7 ⟨PP.keys, PP.norm⟩ ⟨PQ.keys, PQ.norm⟩ PP.lax PQ.lax
  have b67 := L.bo_le
  have r67 := L.re_le
  have hth7 := L.th_new
  have oldP : ∀ q ∈ entries (A 0) lazP whole, ∀ o, o < s1.g.bo →
      (∀ e ∈ entries (A 0) lazG whole, e.o ≠ o) → q.o ≠ o := fun q hq o ho hne => by
    rcases (hPe q hq).1 with h | ⟨e, he, heq⟩
    · omega
    · exact fun e' => hne e he (heq.trans e')
  refine ⟨hpre.same L.soft hp6, ?_, ?_, ?_⟩
  · exact
      { ok := L.ok
        shape := fun hS => L.shape (PP.shape (PQ.shape hS))
        celKeep := (PQ.celKeep.trans PP.celKeep b35).trans L.celKeep (by omega)
        parKeep := (PQ.parKeep.trans PP.parKeep b35).trans L.parKeep (by omega)
        entReg := L.entRegOf (by omega) (by omega)
          (EntReg.trans hPR PP.entReg (by omega) (by omega)) PQ.entReg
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
        defs := (PQ.defs.trans PP.defs r35 (fun x hx h => (hPr x h).1.resolve_left (by omega))).trans L.defs
          (by omega) (fun x hx h => by
            rcases h with h | h
            · rcases (PP.regs x h).1 with a | a
              · omega
              · exact (hPr x a).1.resolve_left (by omega)
            · exact (PQ.regs x h).1.resolve_left (by omega))
        once := L.once
        bo_le := by omega
        re_le := by omega
        frame := fun o ho hl hne hnb => by
          rw [L.frame o (by omega) (fun q hq => by
              rcases (PQ.ent q hq).1 with h | ⟨e, he, heq⟩
              · omega
              · exact fun e' => hne e he (heq.trans e')),
            PP.frame o (by omega) (fun h => by
              have h2 : nexFol.th.there = thG.there := PQ.th_new.resolve_left (by omega)
              exact hPlx (h ▸ ho) (hl (h.trans h2)))
              (fun q hq => oldP q hq o ho hne) (fun hb => hnb (hPb o ho hb)), PQ.frame o ho hl hne hnb]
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
        soft_old := fun o ho hc => by
          rw [L.soft, PP.soft_old o (by omega) (fun q hq p hp => by
              rcases hPl q hq p hp with h | ⟨e, he, p', hp', hpo⟩
              · omega
              · rw [← hpo]; exact hc e he p' hp'), PQ.soft_old o ho hc]
        req_old := PQ.req_old.trans (R2 := lazyRegs lazP)
          (fun o ho c' hc' => PP.req_old o ho c' (by rw [← L.soft]; exact hc')) PQ.bo_le PQ.re_le
          (fun r hr => Or.inr hr) (fun r hr => (hPr r hr).1)
        sofp_old := fun l hl hc => by
          rw [L.sofp, PP.sofp_old l (by omega) (fun q hq => oldP q hq l hl hc), PQ.sofp_old l hl hc]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k hk]
        keep := fun o b hb => by
          obtain ⟨b5, hb5, hpar5⟩ := PQ.keep o b hb
          obtain ⟨b6, hb6, hpar6⟩ := PP.keep o b5 hb5
          obtain ⟨b7, hb7, hpar7⟩ := L.keep o b6 hb6
          exact ⟨b7, hb7, hpar7.trans (hpar6.trans hpar5)⟩
        vw := fun _ hT hok1 hG1 =>
          Total.VwN.pairTail (hQ hT hok1 hG1) (PP.vw trivial hT PQ.ok hG5) (Total.VwG.copy PP.ok CP h7)
            b35 r35 PQ.entL
            (fun q hq => by
              rcases (hPe ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1 with h | ⟨e, he, heo⟩
              · exact Or.inl h
              · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
                exact Or.inr ⟨e0, he0, heo⟩)
            (PQ.softWas hG1) (fun r hr => (PQ.regs r hr).1) (fun r hr => (hPr r hr).1)
            (fun e he => (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2)
            (fun q hq hs e he heq => by
              have h5 := hAp ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)
                ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) heq.symm
              have h5' : HoonMap.get s5.sofp q.o = none := h5
              rw [h5'] at hs; cases hs)
            (fun r hr => ⟨(PQ.regs r hr).2, fun hm => hPF r hm hr⟩)
            b56 r56 PP.entL (PP.softWas hG5) (fun r hr => (PP.regs r hr).1)
            (fun F _ => Total.EntFar.of_noJmp PP.ok.sofp
              (PP.th_nojmp (PP.th_new.elim (fun h => NoJmp.of_ge PQ.ok h) (fun h => by rw [h]; exact hNJf))).blk
              PP.th_soft _)
        front := fun o b ho hb hne => by
          obtain ⟨K1, h1⟩ := PQ.front o b ho hb hne
          obtain ⟨K2, h2⟩ := PP.front o _ (by omega) h1 (fun q hq => oldP q hq o ho hne)
          refine front_trans h1 ⟨K2, ?_⟩
          rw [L.frame o (by omega) (fun q hq => by
              rcases (PQ.ent q hq).1 with h | ⟨e, he, heq⟩
              · omega
              · exact fun e' => hne e he (heq.trans e'))]
          exact h2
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
              · rcases hPt q hq e.2 h with h | h
                · exact Or.inr ⟨by omega, Or.inl h⟩
                · exact Or.inr ⟨by omega, Or.inr h⟩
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
            · exact hPt q' hq' t h
          · have hlt := (eF e he).2
            have ht5 : HoonMap.get s5.g.tags e.o = some t ∨
                ∃ p, HoonMap.get s5.sofp e.o = some p ∧ HoonMap.get s5.g.tags p.o = some t := by
              rcases ht with ht | ⟨p, hp, ht⟩
              · exact Or.inl (by rw [← T56 _ hlt]; exact ht)
              · rw [sp56F e he (Or.inl (by rw [hp]; rfl))] at hp
                exact Or.inr ⟨p, hp, by rw [← T56 _ (PQ.ok.lab_lt hp)]; exact ht⟩
            exact PQ.ent_tag e he t ht5
        blk := fun o ho hb => by
          obtain ⟨x, hx, p, hp, hb⟩ := hb
          have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
          rw [L.sofp] at hp
          rw [L.soft] at hb
          rcases copy_softs h7 PP.ok CP x hx hs with he | he
          · exact hPb o ho (PP.blk o (by omega) ⟨x, he, p, hp, hb⟩)
          · rw [sp56F x he (Or.inl hs)] at hp
            rcases hb with hb | ⟨c', hc', hd⟩
            · exact PQ.blk o ho ⟨x, he, p, hp, Or.inl hb⟩
            · obtain ⟨c, hc, _, _, _, hh, _⟩ := PP.req_old p.o (PQ.ok.lab_lt hp) c' hc'
              exact PQ.blk o ho ⟨x, he, p, hp, Or.inr ⟨c, hc, by rw [← hh]; exact hd⟩⟩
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
            · rw [← hpo]; exact hPl e he' p' hp'
          · rw [sp56F x he (Or.inl hs)] at hp
            exact PQ.lab_new x he p hp
        names := ((PQ.names).trans (PP.names) r35 b35
            (fun x hx h => (hPr x h).1.resolve_left (by omega))
            (fun ep hep ⟨q, hq, e⟩ => by
              rcases (hPe q hq).1 with h | ⟨e', he', heq⟩
              · omega
              · exact ⟨e', he', heq.trans e⟩)).trans (copy_names h7 PP.ok CP (fun _ => False))
            (by omega) (by omega)
            (fun x hx h => by
              rcases h with h | h
              · exact (rSub x h).1.resolve_left (by omega)
              · exact (rFol x h).1.resolve_left (by omega))
            (fun _ _ h => h.elim)
        fam := fun hG => copy_tail_fam (PQ.fam) (PP.fam) (fun _ _ => hPN hG) h7 PP.ok CP r35 r56
          (fun x hx => (rFol x hx).2) hspF hG }
  · -- the class of the need handed back: an entry at a label is an entry of one of the two needs; the class of
    -- an entry of the need that rides, after the run of `p`, by the clause of SPEC-CASES 7.4 (b)
    intro x hx
    cases hs : HoonMap.get s7.sofp x.o with
    | none => exact hE.blk _ _ hs
    | some p0 =>
      have hs6 : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hs]; rfl
      rcases copy_softs h7 PP.ok CP x hx hs6 with he | he
      · exact hE.mono s6 s7 x (gP x he) (by rw [L.sofp]) (fun p _ => by rw [L.soft])
      · have e65 := sp56F x he (Or.inl hs6)
        refine hE.mono s6 s7 x (hE.grow s5 s6 x (gQ x he) e65 (fun p hp c' hc' => ?_)) (by rw [L.sofp])
          (fun p _ => by rw [L.soft])
        obtain ⟨c, hc, hb, hn, hk, _, _, _, hr⟩ := PP.req_old p.o (PQ.ok.lab_lt hp) c' hc'
        refine ⟨c, hc, hb, hn, hk, fun y hy => (hr y hy).imp id (fun h r hr1 hr2 => ?_)⟩
        have hrF : r ∈ lazyRegs nexFol.laz := entries_regs he r hr2
        rcases h r hr1 with h | h
        · have := (rFol r hrF).2; omega
        · exact dPF r h hrF
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hLA1 hO hF hR hS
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
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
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
    have hLA5 : LabApart s5 lazP (ridersE ((nexFol.laz, subj, fc) :: rs) ++ w.frames) := by
      intro q hq hs e he heq
      have he' : e ∈ entries subj nexFol.laz fc ++ (ridersE rs ++ w.frames) := by
        have h0 : ridersE ((nexFol.laz, subj, fc) :: rs) = entries subj nexFol.laz fc ++ ridersE rs := by
          simp [ridersE]
        rw [h0, List.append_assoc] at he; exact he
      rcases List.mem_append.1 he' with he1 | he1
      · obtain ⟨q', hq', ho', _⟩ := entries_o he1
        rw [hAp q hq q' hq' (heq.symm.trans ho'.symm)] at hs; cases hs
      · have hlt : e.o < s1.g.bo := by
          rcases List.mem_append.1 he1 with he2 | he2
          · obtain ⟨r, hr, hre⟩ := List.mem_flatMap.1 he2
            obtain ⟨q', hq', ho', _⟩ := entries_o hre
            have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
            omega
          · exact (hW.frames e he2).1
        rcases (hPe q hq).1 with h | ⟨e0, he0, h0⟩
        · omega
        · have hs1 := hPo q hq (by omega) hs
          rw [← h0] at hs1
          exact hLA1 e0 he0 hs1 e he1 (heq.trans h0.symm)
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS (gul := gul) w s6 nexSub subj fc
          (riders nexSub.th.there ((nexFol.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
          | x => x) :=
      EP w subj ((nexFol.laz, subj, fc) :: rs) fuel fc hW5 hN5 hA5 hLA5 hO hF hRp hS
    refine ⟨fc, fp, ?_⟩
    have lhsE : RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.next lazP nexFol.th) v fp ((nexFol.laz, subj, fc) :: rs)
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
        show RunSpec.blur (RunS (gul := gul) w s5 nexFol.th (about vp nexFol.th.there lazP fp ++
            riders nexFol.th.there ((nexFol.laz, subj, fc) :: rs))) =
          RunSpec.blur (RunS (gul := gul) w s5 nexFol.th (about subj nexFol.th.there nexFol.laz fc ++
            riders nexFol.th.there ((lazP, vp, fp) :: rs)))
        congr 1
        -- the two needs change places: (PERM), the requests at the labels of one call in either order
        have hnl : HoonMap.get s5.sofp nexFol.th.there = none := PQ.ok.not_label (by rw [hbk]; rfl)
        have hSP : SoftReqs s5 (about vp nexFol.th.there lazP fp) :=
          softReqs_about hnl hPk hPn (fun r hr => (hPr r hr).2) (fun q hq => hEP _ _ hp5 PQ.ok (gPE q hq)) vp fp
        have hSF : SoftReqs s5 (about subj nexFol.th.there nexFol.laz fc) :=
          softReqs_about hnl PQ.keys PQ.nodup (fun r hr => (rFol r hr).2) (fun q hq => hEP _ _ hp5 PQ.ok (gQ q hq)) subj fc
        have hSS : SoftReqs s5 (about vp nexFol.th.there lazP fp ++ about subj nexFol.th.there nexFol.laz fc) := by
          refine hSP.append hSF (fun a ha b hb heq => ?_)
            (fun a ha b hb r hr hr' => dPF r (about_regs (mem_labs ha) r hr) (about_regs (mem_labs hb) r hr'))
          rw [labs_about hnl] at ha hb
          obtain ⟨a', ha', hoa, _⟩ := entries_o (mem_labs ha)
          obtain ⟨b', hb', hob, _⟩ := entries_o (mem_labs hb)
          have hsa : (HoonMap.get s5.sofp a.o).isSome = true := (List.mem_filter.1 ha).2
          have hn := hAp a' ha' b' hb' (hoa.trans (heq.trans hob.symm))
          rw [hoa] at hn
          rw [hn] at hsa; cases hsa
        have hreg : ∀ r, r ∈ regsOf (labs s5 (about vp nexFol.th.there lazP fp ++
            about subj nexFol.th.there nexFol.laz fc)) → r ∈ lazyRegs lazP ∨ r ∈ lazyRegs nexFol.laz := fun r hr => by
          obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 hr
          rcases List.mem_append.1 (mem_labs ha) with h | h
          · exact Or.inl (about_regs h r hra)
          · exact Or.inr (about_regs h r hra)
        have hTT : ∀ q ∈ labs s5 (riders nexFol.th.there rs ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned,
            r < s5.g.re ∧ r ∉ regsOf (labs s5 (about vp nexFol.th.there lazP fp ++
              about subj nexFol.th.there nexFol.laz fc)) := by
          intro q hq r hr
          rcases List.mem_append.1 (mem_labs hq) with hq1 | hq1
          · simp only [riders, List.mem_flatMap] at hq1
            obtain ⟨x, hx, hqx⟩ := hq1
            have hrx : r ∈ lazyRegs x.1 := about_regs hqx r hr
            have hlt := rlt x.1 (List.mem_map.2 ⟨x, hx, rfl⟩) r hrx
            refine ⟨by omega, fun hm => ?_⟩
            rcases hreg r hm with h | h
            · rcases (hPr r h).1 with h1 | h1
              · omega
              · exact (List.pairwise_cons.1 hRA).1 x hx r h1 hrx
            · rcases (rFol r h).1 with h1 | h1
              · omega
              · exact (List.pairwise_cons.1 hRA).1 x hx r h1 hrx
          · obtain ⟨_, hfr⟩ := hW5.frames q hq1
            refine ⟨(hfr r hr).1, fun hm => ?_⟩
            rcases hreg r hm with h | h
            · exact (hfr r hr).2 lazP List.mem_cons_self h
            · exact (hfr r hr).2 nexFol.laz (List.mem_cons_of_mem _ List.mem_cons_self) h
        have hAA : (about vp nexFol.th.there lazP fp ++ about subj nexFol.th.there nexFol.laz fc).Pairwise
            ApartR := pairwise_of_nodup (by
          rw [regsOf_append, regsOf_about, regsOf_about]
          exact List.nodup_append.2 ⟨hPn, PQ.nodup, fun a ha b hb e => dPF a ha (by rw [e]; exact hb)⟩)
        have key : ∀ j : Jmp, j = jmp0 nexFol.th.there →
            RunS (gul := gul) w s5 j (about vp nexFol.th.there lazP fp ++
              (about subj nexFol.th.there nexFol.laz fc ++ riders nexFol.th.there rs)) =
            RunS (gul := gul) w s5 j (about subj nexFol.th.there nexFol.laz fc ++
              (about vp nexFol.th.there lazP fp ++ riders nexFol.th.there rs)) := by
          intro j hj
          subst hj
          rw [← List.append_assoc, ← List.append_assoc]
          exact (RunS_perm (gul := gul) w PQ.ok (riders nexFol.th.there rs) List.perm_append_comm hAA hSS hTT
            nexFol.th.there (unpM_lt PQ.ok (by rw [hbk]; rfl)) PQ.th_soft).symm
        rw [riders_cons, riders_cons]
        refine key nexFol.th ?_
        have hta := PQ.th_args
        cases hth : nexFol.th with
        | mk ta tt =>
          rw [hth] at hta
          have hta' : ta = [] := hta
          subst hta'; rfl
      | _ => rfl

end Formalization.SkaModel.RunSpec
