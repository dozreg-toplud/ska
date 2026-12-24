import lemmas.RunS.RunPast
import lemmas.RunS.RunVwCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The ending shared by every path of `[%2 p q info]` (and by the cons)

Track RN1, round of 2026-12-16, Stage 4 (SPEC-CASES section 5.10).

Every path of the case `%2` ends in the same four steps (Hoon lines 3976 to 3981 for the indirect call, 3989 to
3993 for the dropped call, 4098 to 4106 for the direct call):

```
=^  nex-fol  gen  $(nomm q.nomm, goal [%next <need of the formula> <the blocks of the call>])
=^  nex-fol  gen  (past nex-fol p.nomm)
=^  nex-sub  gen  $(nomm p.nomm, goal [%next <need of the subject> then.nex-fol])
(copy nex-sub laz.nex-fol)
```

At run time the code of `p` runs first, then the code of `q`, then the blocks of the call: so the need that `q`
handed back RIDES on the run of `p` (it is asked of the same subject, and `+copy` merges the two needs), and the
product of `p` rides on the run of `q` in the registers of the need of the subject.

`pair_tail` is the last two steps: from what the run of `q` and `+past` handed back (`PostN`, the class), the law
of `p`, and `+copy`, it gives the frame facts of the whole from the state `s1` before the blocks of the call were
emitted (`CallExt`), and the equation

    the code from the need handed back, on `subj`
      =  the reference of `p` on `subj`, then (for a product `vp`) the code from `nex-fol` on `subj` with `vp`
         riding in the need of the subject.

The needs of the two goals have a sure part only (`ofSure`): this is every path of `%2` but the soft call, whose
need of the subject is the entry that `+soft-bond` hands back.

Contents: `hasParts_of_crashFree`, `ridesOn_of_rides`, `CallExt`, `past_run`, `pair_tail`.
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

/-- A sure part that cannot crash is met by every noun. -/
theorem hasParts_of_crashFree {sur : Sure LS} (h : crashFree sur = true) (v : Noun) : hasParts sur v = true := by
  unfold crashFree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hl : (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true] at h2 ⊢
    intro a ha
    have := h2 a ha
    simp only [beq_iff_eq] at this
    rw [this, slot?_one]; rfl
  unfold hasParts fillReq
  simp only [hl, if_true]
  cases hn : sur.ned with
  | none => simp [fillNeed]
  | this r => simp [fillNeed]
  | pair a b => rw [hn] at h1; simp at h1
  | both r a b => rw [hn] at h1; simp at h1
  | lax g r a b => rw [hn] at h1; simp at h1

/-- A need that may ride on the run of a nomm rides on it with every noun. -/
theorem ridesOn_of_rides (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) (v : Noun)
    (h : rides cod nm l = true) : ridesOn cod nm l v = true := by
  simp only [rides, ridesOn, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (hasParts_of_crashFree h v)
  · exact Or.inr h

/-- **The state `s3` after the blocks of a call were emitted from the state `s1`**: well formed, and nothing old
is changed.  A new proxy has a tag that ends in the region. -/
structure CallExt (s1 s3 : GenSf TM) (region : List Nat) : Prop where
  ok : StOK s3
  bo_le : s1.g.bo ≤ s3.g.bo
  re_le : s1.g.re ≤ s3.g.re
  frame : ∀ o, o < s1.g.bo → HoonMap.get (unpM s3.g) o = HoonMap.get (unpM s1.g) o
  soft_old : ∀ o, o < s1.g.bo → HoonMap.get s3.soft o = HoonMap.get s1.soft o
  sofp_old : ∀ l, l < s1.g.bo → HoonMap.get s3.sofp l = HoonMap.get s1.sofp l
  cond_old : ∀ k, k < s1.g.re → HoonMap.get s3.g.cond k = HoonMap.get s1.g.cond k
  cond : ∀ k e, HoonMap.get s3.g.cond k = some e →
    HoonMap.get s1.g.cond k = some e ∨ (s1.g.re ≤ k ∧ region <:+ e.2)
  tags : ∀ o, o < s1.g.bo → HoonMap.get s3.g.tags o = HoonMap.get s1.g.tags o
  /-- (OWN), since 2026-12-20: the frame.  A call that the blocks open has `last` and `plain` at new blocks. -/
  owns : Owns s1 s3
  /-- (BLK-SHAPE), since 2026-12-23 (run 43): the blocks of the step keep the shape of the blocks -/
  shape : BlkShape s1 → BlkShape s3
  /-- (CEL-KEEP), since 2026-12-23 (run 46): an old block that is guarded in its own body stays so -/
  celKeep : CelKeep s1 s3
  parKeep : ParKeep s1 s3

/-- **`CallExt` but for the labels `ex` in the frame of (OWN)** (since 2026-12-21, run 34): what the birth of a
call changes.  The record of a deferred `%mean` names an old block, its epilogue, so the frame of (OWN) across
its birth holds for every old label but that one. -/
structure CallExtX (ex : Nat → Prop) (s1 s3 : GenSf TM) (region : List Nat) : Prop where
  ok : StOK s3
  bo_le : s1.g.bo ≤ s3.g.bo
  re_le : s1.g.re ≤ s3.g.re
  frame : ∀ o, o < s1.g.bo → HoonMap.get (unpM s3.g) o = HoonMap.get (unpM s1.g) o
  soft_old : ∀ o, o < s1.g.bo → HoonMap.get s3.soft o = HoonMap.get s1.soft o
  sofp_old : ∀ l, l < s1.g.bo → HoonMap.get s3.sofp l = HoonMap.get s1.sofp l
  cond_old : ∀ k, k < s1.g.re → HoonMap.get s3.g.cond k = HoonMap.get s1.g.cond k
  cond : ∀ k e, HoonMap.get s3.g.cond k = some e →
    HoonMap.get s1.g.cond k = some e ∨ (s1.g.re ≤ k ∧ region <:+ e.2)
  tags : ∀ o, o < s1.g.bo → HoonMap.get s3.g.tags o = HoonMap.get s1.g.tags o
  owns : OwnsX ex s1 s3
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s1 → BlkShape s3
  /-- (CEL-KEEP), since 2026-12-23 (run 46) -/
  celKeep : CelKeep s1 s3
  parKeep : ParKeep s1 s3

/-- **(ENT-REG-OLD) behind `+copy`** (run 47): when the entries of the two needs that `+copy` merges are, at
the blocks below `bo-gen` of an earlier state `sa`, new against `sa` or entries of a goal `laz`, so are the
entries of the merged need. -/
theorem CopyPost.entRegOf {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (L : CopyPost (gul := gul) s s' first second nex) {sa : GenSf TM} {laz : Lazy LS}
    (hbo : sa.g.bo ≤ s.g.bo) (hre : sa.g.re ≤ s.g.re)
    (h1 : EntReg sa laz first.laz) (h2 : EntReg sa laz second) : EntReg sa laz nex.laz := by
  intro q hq hlt r hr
  rcases L.entReg ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩) (Nat.lt_of_lt_of_le hlt hbo) r hr with
    h | ⟨e, he, heo, her⟩
  · exact Or.inl (Nat.le_trans hre h)
  · have heo' : e.o = q.o := heo
    rcases he with he | he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (h1 e' he' (by rw [show e'.o = q.o from heo']; exact hlt) r her).imp id
        (fun ⟨e0, h0, ho, hr0⟩ => ⟨e0, h0, ho.trans heo', hr0⟩)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (h2 e' he' (by rw [show e'.o = q.o from heo']; exact hlt) r her).imp id
        (fun ⟨e0, h0, ho, hr0⟩ => ⟨e0, h0, ho.trans heo', hr0⟩)

theorem CallExt.toX {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) (ex : Nat → Prop) :
    CallExtX ex s1 s3 region :=
  ⟨X.ok, X.bo_le, X.re_le, X.frame, X.soft_old, X.sofp_old, X.cond_old, X.cond, X.tags, X.owns.toX ex, X.shape, X.celKeep, X.parKeep⟩

theorem CallExtX.mono {ex ex' : Nat → Prop} {s1 s3 : GenSf TM} {region : List Nat}
    (h : ∀ o, ex o → ex' o) (X : CallExtX ex s1 s3 region) : CallExtX ex' s1 s3 region :=
  ⟨X.ok, X.bo_le, X.re_le, X.frame, X.soft_old, X.sofp_old, X.cond_old, X.cond, X.tags,
    ⟨fun o ho hx ha => X.owns.1 o ho (fun hx' => hx (h o hx')) ha, X.owns.2⟩, X.shape, X.celKeep, X.parKeep⟩

/-- No old label is taken: the plain frame. -/
theorem CallExtX.ext {ex : Nat → Prop} {s1 s3 : GenSf TM} {region : List Nat} (X : CallExtX ex s1 s3 region)
    (hex : ∀ o, o < s1.g.bo → ¬ ex o) : CallExt s1 s3 region :=
  ⟨X.ok, X.bo_le, X.re_le, X.frame, X.soft_old, X.sofp_old, X.cond_old, X.cond, X.tags, X.owns.owns hex, X.shape, X.celKeep, X.parKeep⟩

/-- **(PAST) at one run**: after `+past`, the code from the need handed back does what the code from the need
before `+past` does, for riders and frames that are old for the state `sa` in which the run toward the goal's
need began. -/
theorem past_run {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s4 s5 : GenSf TM} {nex0 nex : NextL LS}
    {cod : Bell → Option Bool} (nom : Nomm) (hoka : StOK sa)
    (P : PostN sa s4 laz th region nex0)
    (h : liftS (pastL cod nex0 nom region) s4 = some (nex, s5))
    (w : World σ) (subj : Noun) (f : Form) (rs : List Rider)
    (hW : WOld w sa (laz :: rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1)))
    (hRA : RidersApart ((laz, A 0, whole) :: rs)) :
    RunNexS (gul := gul) w s5 nex subj f (riders nex.th.there rs) = RunNexS (gul := gul) w s4 nex0 subj f (riders nex0.th.there rs) := by
  rcases pastL_cases _ _ _ _ _ _ _ P.ok.nodrop h with ⟨rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩
  · rfl
  · obtain ⟨bk, hbk, hpar⟩ := P.th_blk
    have hbo := P.bo_le
    have hre := P.re_le
    have eo : ∀ q ∈ entries (A 0) nex0.laz whole, q.o < s4.g.bo := fun q hq => (P.ent q hq).2.lt P.ok
    have bR := hN.ridersE_lt hoka
    have rR := hN.sure_lt
    exact RunNexS_past (gul := gul) P.ok nex0 region P.th_args hbk hpar w subj f rs eo
      (fun q hq => by have := bR q hq; omega) (fun q hq => by have := (hW.frames q hq).1; omega)
      (List.pairwise_cons.1 hRA).2
      (fun r hr x hx hx' => by
        have a := rR r hr x hx
        rcases (P.regs x hx').1 with b | b
        · omega
        · exact (List.pairwise_cons.1 hRA).1 r hr x b (mem_lazyRegs.2 (Or.inl hx)))

set_option maxHeartbeats 1600000 in
/-- **(NAMES) of a step that makes registers and emits one block** whose registers, as written, are new or
registers of the sure need of the goal that are no proxies: what a case with two parts owes for the step in
front of its parts (the twin of `FamX.ofEmit`). -/
theorem Names.ofEmitNC {sa s : GenSf TM} {sur : Sure LS} (hoks : StOK s)
    (hso : s.soft = sa.soft) (hU : ∀ x, HoonMap.get (unpM s.g) x = HoonMap.get (unpM sa.g) x)
    (hcond : s.g.cond = sa.g.cond) (hbo : sa.g.bo ≤ s.g.bo) (b : Blob)
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin,
      HoonMap.get sa.g.cond x = none ∧ (sa.g.re ≤ x ∨ x ∈ flattenNeed sur.ned)) :
    Names sa (emitS s b) (fun x => x ∈ lazyRegs (ofSure sur)) (fun _ => False) := by
  intro x ep hx hr hep _ hq
  have h1 : Quiet s ep x := hq.sameU hso hU hcond
  refine h1.emit hoks (Nat.lt_of_lt_of_le hep hbo) b (fun hm => ?_)
  obtain ⟨y, hy, rfl⟩ := mem_regs_ren hm
  rw [hcond] at hx hr
  obtain ⟨hc, hy'⟩ := hb y hy
  have e : unproxy sa.g.cond y = y := by simp [unproxy, hc]
  rw [e] at hx hr
  rcases hy' with h | h
  · omega
  · exact hr (by rw [lazyRegs_ofSure]; exact h)

/-- The same from a state `sa` that is well formed (a register at or above `re-gen` is no proxy). -/
theorem Names.ofEmit {sa s : GenSf TM} {sur : Sure LS} (hok : StOK sa) (hoks : StOK s)
    (hso : s.soft = sa.soft) (hU : ∀ x, HoonMap.get (unpM s.g) x = HoonMap.get (unpM sa.g) x)
    (hcond : s.g.cond = sa.g.cond) (hbo : sa.g.bo ≤ s.g.bo) (b : Blob)
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin,
      sa.g.re ≤ x ∨ (HoonMap.get sa.g.cond x = none ∧ x ∈ flattenNeed sur.ned)) :
    Names sa (emitS s b) (fun x => x ∈ lazyRegs (ofSure sur)) (fun _ => False) :=
  Names.emitRe hok hoks hso hU hcond hbo b (fun x hx => (hb x hx).imp id (fun ⟨hc, hm⟩ => by
    have e : unproxy sa.g.cond x = x := by simp [unproxy, hc]
    rw [e, lazyRegs_ofSure]; exact hm))

/-- No goal of a well formed state has its target at `bo-gen`: there is no block there.  (A caller toward a
goal without a need takes a pair tail at such a target, `PostN0.toFlat`: the premise on the view of its blocks
is discharged by this, and its view is the flat one, from `pair_tail`'s last conjunct.) -/
theorem GoalN.no_fake {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hok : StOK s) (hG : GoalN s laz th)
    (hth : th.there = s.g.bo) : False := by
  obtain ⟨b, hb, _⟩ := hG.th_blk
  have h := unpM_lt hok (o := th.there) (by rw [hb]; rfl)
  omega

/-- **A call toward a sure need keeps the terminator of every old block** (2026-12-24, for (ENT-FAR) of the
riders of a pair tail, `EntFar.back` of `RunVwRide.lean`): the goal's need has no entry, so every old block
other than the goal's target has the same open code (`frame`), and the target gets ops only in front
(`front`). -/
theorem PostN0.finBackSure {sa sb : GenSf TM} {sur : Sure LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN0 sa sb (ofSure sur) th region nex W)
    (hth : ∃ b, HoonMap.get (unpM sa.g) th.there = some b ∧ b.par = []) :
    ∀ x b', x < sa.g.bo → HoonMap.get (unpM sb.g) x = some b' →
      ∃ b, HoonMap.get (unpM sa.g) x = some b ∧ b.fin = b'.fin := by
  intro x b' hx hb'
  have noE : ∀ {y : Req}, y ∈ entries (A 0) (ofSure sur) whole → False := fun hy => by cases hy
  by_cases hxt : x = th.there
  · obtain ⟨b, hb, _⟩ := hth
    obtain ⟨K, hK⟩ := P.front x b hx (by rw [hxt]; exact hb) (fun q hq => (noE hq).elim)
    rw [hK] at hb'
    cases hb'
    exact ⟨b, by rw [hxt]; exact hb, rfl⟩
  · rw [P.frame x hx (fun h => absurd h hxt) (fun q hq => (noE hq).elim) (fun ⟨_, hy, _⟩ => noE hy)] at hb'
    exact ⟨b', hb', rfl⟩

/-- **The run of `p` toward the need of the subject, with the need of `q` riding, and `+copy`.**  `s1` is the
state before the blocks of the call, `s3` the state after them (`CallExt`), `s5` the state after the run of `q` and
`+past` with `nexFol` handed back.  The registers of the two goals' needs are new for `s1`.  Of `s1` itself the theorem takes
only that its blocks are below `bo-gen` (`hlt1`), so that `s1` may be a state whose `re-gen` is set back to before
the registers of the need of the subject (the direct call makes them before `+kerf`). -/
theorem pair_tail (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (region : List Nat)
    {s1 s3 s5 s6 s7 : GenSf TM} (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region)
    {surQ surP : Sure LS} {thQ : Jmp}
    (hQr : ∀ r ∈ flattenNeed surQ.ned, s1.g.re ≤ r)
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re)
    (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPQ : ∀ r ∈ flattenNeed surP.ned, r ∉ flattenNeed surQ.ned)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    {nexFol : NextL LS} (PQ : PostN s3 s5 (ofSure surQ) thQ region nexFol) (hGQ : GoalN s3 (ofSure surQ) thQ)
    (gQ : Ents E s5 nexFol.laz)
    (hride : rides env.cod p nexFol.laz = true) (hp5 : pre s5)
    {nexSub : NextL LS} (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    {nex : NextL LS} (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7))
    (hQl : thQ.there < s1.g.bo → noLax surQ.ned = true ∧ noLax surP.ned = true)
    (hXo : s1.g.bo ≤ thQ.there → noLax surP.ned = false → Own s3 thQ.there)
    (hXo' : s1.g.bo ≤ thQ.there → Own s3 thQ.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    pre s7 ∧ (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (thQ.there < s1.g.bo → thQ.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thQ.there → NoJmp s3 thQ.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thQ.there) →
      (FamX s1 s3 (ofSure surG) (ofSure surQ) surP) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] thQ.there
          (flattenNeed surQ.ned ++ flattenNeed surP.ned)) →
      PostN s1 s7 (ofSure surG) thG region nex) ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup p subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj p).isSome = true →
      ∃ fc fP, RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj p with
          | some (Tone.zero vp) =>
              RunNexS (gul := gul) w s5 nexFol subj fc (riders nexFol.th.there ((ofSure surP, vp, fP) :: rs))
          | x => x)) ∧
    (∀ (surG : Sure LS) (thG : Jmp), Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] thQ.there
          (flattenNeed surQ.ned ++ flattenNeed surP.ned)) →
      PostN0 s1 s7 (ofSure surG) thG region nex) ∧
    (∀ T : Nat → Prop, Jmps s1 s3 T → (thQ.there < s1.g.bo → T thQ.there) → Jmps s1 s7 T) ∧
    NoJmp s7 nex.th.there ∧
    (∀ T : Nat → Prop, EJ s1.g.bo s1 s3 T → TgtOK s1.g.bo s3 T thQ.there → EJ s1.g.bo s1 s7 T) ∧
    (BornP s1.g.bo s3 thQ.there → BornP s1.g.bo s7 nex.th.there) ∧
    (∀ surG : Sure LS, FamX s1 s3 (ofSure surG) (ofSure surQ) surP → FamP s1 s7 (ofSure surG) nex.laz) ∧
    (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (thQ.there < s1.g.bo → thQ.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thQ.there → NoJmp s3 thQ.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thQ.there) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] thQ.there
          (flattenNeed surQ.ned ++ flattenNeed surP.ned)) →
      PostN1 s1 s7 (ofSure surG) thG region nex) ∧
    (∀ surG : Sure LS, Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False) →
      Names s1 s7 (fun x => x ∈ lazyRegs (ofSure surG))
        (fun o => ∃ q ∈ entries (A 0) (ofSure surG) whole, q.o = o)) ∧
    (SoftTop s1 → ChainN s1.g.bo s7) ∧ (BlkShape s1 → BlkShape s7) ∧ CelKeep s1 s7 ∧ ParKeep s1 s7 ∧
    CelG s7 nex.laz nex.th ∧
    (Total.VwTodo → Total.VwG s3 s7 [] thQ.there (flattenNeed surQ.ned ++ flattenNeed surP.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned)) := by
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
          · rw [h']; exact PQ.own.old.1 _ (by omega) (hXo (by omega) h)), fun q hq => (noE hq).elim⟩, CelG.ofSure _ PQ.celG.thC⟩
  obtain ⟨hp6, PP, EP, gP⟩ := hp (ofSure surP) nexFol.th region s5 s6 nexSub h6 hp5 PQ.ok hG5
    (Ents.ofSure E s5 surP) (StatPre.of_sure hPnorm hPlax hPnormB)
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
      cel2 := fun q hq => PP.celKeep _ (eF q hq).2 (PQ.celG.entC q hq)
      par2 := fun q hq => PP.parKeep _ (eF q hq).2 (PQ.celG.entP q hq)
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
  have L := copy_law (gul := gul) h7 PP.ok CP
  have TY := copyPost_tidy h7 ⟨PP.keys, PP.norm⟩ ⟨PQ.keys, PQ.norm⟩ PP.lax PQ.lax
  have b67 := L.bo_le
  have r67 := L.re_le
  have hth7 := L.th_new
  have JT : ∀ T : Nat → Prop, Jmps s1 s3 T → (thQ.there < s1.g.bo → T thQ.there) → Jmps s1 s7 T :=
    fun T hJ hG' => ((hJ.trans PQ.jumps b13 (fun t ht h => by
      have h' : t = thQ.there := h
      rw [h']; exact hG' (h' ▸ ht))).trans PP.jumps (by omega) (fun t ht h => by
      have h' : t = nexFol.th.there := h
      have h1 : nexFol.th.there < s1.g.bo := h' ▸ ht
      have h2 : nexFol.th.there = thQ.there := PQ.th_new.resolve_left (by omega)
      rw [h', h2]; exact hG' (h2 ▸ h1))).trans L.jumps (by omega) (fun t ht h => by
      have h' : t = nexSub.th.there := h
      have h0 : nexSub.th.there = nexFol.th.there := PP.th_new.resolve_left (by omega)
      have h1 : nexFol.th.there < s1.g.bo := by omega
      have h2 : nexFol.th.there = thQ.there := PQ.th_new.resolve_left (by omega)
      rw [h', h0, h2]; exact hG' (h2 ▸ h1))
  have ET : ∀ T : Nat → Prop, EJ s1.g.bo s1 s3 T → TgtOK s1.g.bo s3 T thQ.there → EJ s1.g.bo s1 s7 T :=
    fun T hE hT =>
      have t5 := PQ.tgt X.ok.elt b13 hT
      ((hE.seqT (PQ.edges X.ok.elt) b13 hT).seqT (PP.edges PQ.ok.elt) (by omega) t5).seqT L.edges (by omega)
        (PP.tgt PQ.ok.elt (by omega) t5)
  -- the view of the tail from behind the blocks of `X`, with no goal in it (the last conjunct): the run of `q`
  -- with the need of `p` riding, the run of `p` with the need handed back riding, `+copy`
  have VT : Total.VwTodo → Total.VwG s3 s7 [] thQ.there (flattenNeed surQ.ned ++ flattenNeed surP.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) := fun hT =>
    have hQ5 : Total.VwG s3 s5 [] thQ.there (flattenNeed surQ.ned ++ flattenNeed surP.ned)
        (nexFol.laz.ents ++ (ofSure surP).ents) nexFol.th.there
        (flattenNeed nexFol.laz.sure.ned ++ flattenNeed (ofSure surP).sure.ned) :=
      (PQ.vw trivial hT X.ok hGQ).toG.frame [] (flattenNeed surP.ned) (fun e he => by cases he)
        (fun q _ _ e he => by cases he) (fun e he => by cases he)
        (fun r hr => ⟨(hPr r hr).2, fun hm => hPQ r hr (by
          have h' := Total.mem_sideRegs_lazy.1 hm
          rw [lazyRegs_ofSure] at h'
          exact h')⟩)
        (fun _ _ => Total.EntFar.nil _ _ _)
    Total.VwG.pairTail (lazP := ofSure surP) hQ5 (PP.vw trivial hT PQ.ok hG5) (Total.VwG.copy PP.ok CP h7)
      b35 r35
      (fun q hq => Or.inl (eF ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1)
      (fun q hq => by cases hq)
      (fun l hl h => by rw [sp35 l hl] at h; exact h)
      (fun r hr => (PQ.regs r hr).1.imp id (fun h => Total.mem_sideRegs_nil.2 (List.mem_append_left _ (by
        rw [lazyRegs_ofSure] at h; exact h))))
      (fun r hr => Or.inr (Total.mem_sideRegs_nil.2 (List.mem_append_right _ (by
        rw [lazyRegs_ofSure] at hr; exact hr))))
      (fun e he => (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2)
      (fun q hq => by cases hq)
      (fun r hr => ⟨(rFol r hr).2, fun hm => dPF r (by rw [lazyRegs_ofSure] at hm; exact hm) hr⟩)
      b56 r56 PP.entL (PP.softWas hG5) (fun r hr => (PP.regs r hr).1)
      (fun F hfar5 => Total.EntFar.back PQ.ok (PostN0.finBackSure PP.toPostN0 PQ.th_blk)
        (fun e he p hp => by
          rw [sp56 e.o (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2] at hp
          exact hp)
        PP.th_new.symm hfar5)
  have PN0 : ∀ (surG : Sure LS) (thG : Jmp), Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] thQ.there
          (flattenNeed surQ.ned ++ flattenNeed surP.ned)) →
      PostN0 s1 s7 (ofSure surG) thG region nex := fun surG thG hXd hXv =>
      { ok := L.ok
        defs := (((hXd.trans PQ.defs r13 (fun x hx h => by
            rw [lazyRegs_ofSure] at h; have := hQr x h; omega)).trans PP.defs (by omega) (fun x hx h => by
            rw [lazyRegs_ofSure] at h; have := (hPr x h).1; omega)).trans L.defs (by omega) (fun x hx h => by
            rcases h with h | h
            · rcases (PP.regs x h).1 with a | a
              · omega
              · rw [lazyRegs_ofSure] at a; have := (hPr x a).1; omega
            · rcases (PQ.regs x h).1 with a | a
              · omega
              · rw [lazyRegs_ofSure] at a; have := hQr x a; omega))
        once := L.once
        own := ⟨((X.owns.trans PQ.own.old b13).trans PP.own.old (by omega)).trans (Owns.sameF L.soft (L.bfr PP.ok CP) L.sofp) (by omega),
          fun _ => (Own.of_ge PP.ok hth7).same L.soft, L.ownG PP.ok CP⟩
        bo_le := by omega
        re_le := by omega
        frame := fun o ho _ _ _ => by
          rw [L.frame o (by omega) (fun q hq => by have := (eF q hq).1; omega),
            U56 o (by omega) (lP o ho), U35 o (by omega) (lQ o ho), X.frame o ho]
        th_lax := fun h _ => absurd h (by omega)
        soft_keys := fun o ho h => by
          rw [L.soft]
          exact PP.soft_keys o (by omega) (PQ.soft_keys o (by omega) (by rw [X.soft_old o ho]; exact h))
        soft_old := fun o ho _ => by rw [L.soft, so56 o (by omega), so35 o (by omega), X.soft_old o ho]
        req_old := ReqOld.of_eq (fun o ho => by rw [L.soft, so56 o (by omega), so35 o (by omega), X.soft_old o ho])
        sofp_old := fun l hl _ => by rw [L.sofp, sp56 l (by omega), sp35 l (by omega), X.sofp_old l hl]
        cond_old := fun k hk => by
          rw [L.cond_eq, PP.cond_old k (by omega), PQ.cond_old k (by omega), X.cond_old k hk]
        keep := fun o b hb => by
          have ho := hlt1 _ (by rw [hb]; rfl)
          exact L.keep o b (by
            rw [U56 o (by omega) (lP o ho), U35 o (by omega) (lQ o ho), X.frame o ho]
            exact hb)
        vw := fun _ hT hok1 hG1 =>
          -- the form of the blocks of `X` (the caller's, `hXv`), then the view of the tail (`VT`)
          Total.VwG.toN (laz := ofSure surG) (th := thG) ((hXv hT hok1 hG1).then (VT hT) b13 r13
            (fun q hq => by cases hq) (fun l hl h => by rw [X.sofp_old l hl] at h; exact h)
            (fun r hr => Or.inl (by
              rcases List.mem_append.1 (Total.mem_sideRegs_nil.1 hr) with h | h
              · exact hQr r h
              · exact (hPr r h).1)))
        front := fun o b _ hb _ => by
          have ho := hlt1 _ (by rw [hb]; rfl)
          exact front_of_eq (by rw [L.frame o (by omega) (fun q hq => by have := (eF q hq).1; omega),
            U56 o (by omega) (lP o ho), U35 o (by omega) (lQ o ho), X.frame o ho]) hb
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
            · rcases h with h | ⟨q, hq, _⟩
              · exact Or.inr ⟨by omega, Or.inl h⟩
              · exact (noE hq).elim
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
          · rcases PP.ent_tag e he t ht with h | ⟨q', hq', _⟩
            · exact h
            · exact (noE hq').elim
          · have hlt := (eF e he).2
            have ht5 : HoonMap.get s5.g.tags e.o = some t ∨
                ∃ p, HoonMap.get s5.sofp e.o = some p ∧ HoonMap.get s5.g.tags p.o = some t := by
              rcases ht with ht | ⟨p, hp, ht⟩
              · exact Or.inl (by rw [← T56 _ hlt]; exact ht)
              · rw [sp56 _ hlt] at hp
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
          · exact noB (PP.blk o (by omega) ⟨x, he, p, hp, hb⟩)
          · have hlt := (eF x he).2
            rw [sp56 _ hlt] at hp
            rw [so56 _ (PQ.ok.lab_lt hp)] at hb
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
          · rcases PP.lab_new x he p hp with h | ⟨e, he', _⟩
            · omega
            · exact (noE he').elim
          · rw [sp56 _ (eF x he).2] at hp
            rcases PQ.lab_new x he p hp with h | ⟨e, he', _⟩
            · omega
            · exact (noE he').elim }
  have BT : BornP s1.g.bo s3 thQ.there → BornP s1.g.bo s7 nex.th.there := fun hB =>
    BornP.gateS PP.ok (by omega) (PP.bornAfter PQ.ok.lite (by omega) (PQ.bornAfter X.ok.lite b13 hB)) L.soft
      L.edges (Or.inl hth7) (fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7))
  -- (CHAIN): the step in front, the two parts toward blocks that belong to no call, `+copy`
  have CT : SoftTop s1 → ChainN s1.g.bo s7 := fun hs =>
    have o5 : s1.g.bo ≤ nexFol.th.there → Own s5 nexFol.th.there := fun hn => PQ.toPostN0.ownTh hXo' hn
    have o6 : s1.g.bo ≤ nexSub.th.there → Own s6 nexSub.th.there := fun hn => PP.toPostN0.ownTh o5 hn
    (PP.chainAfter PQ.ok (by omega) (PQ.chainAfter X.ok b13 (hC3 hs) (fun hn _ => (hXo' hn).lp))
      (fun hn _ => (o5 hn).lp)).then L.edges PP.ok L.ok (by omega) L.soft (fun t ht hn _ => by
        have e : t = _ := ht
        subst e
        exact (o6 hn).lp)
  -- the pass of (HOME): the step in front, the two parts, `+copy`
  have FX : ∀ surG : Sure LS, FamX s1 s3 (ofSure surG) (ofSure surQ) surP →
      FamP s1 s7 (ofSure surG) nex.laz := fun surG hFX hG => by
    obtain ⟨⟨g3, f3⟩, hn⟩ := hFX hG
    obtain ⟨g7, f7⟩ := copy_tail_fam (PQ.fam) (PP.fam)
      (fun _ f => famGoal_sure hn (fun r hr => (hPr r hr).2) f) h7 PP.ok CP r35 r56
      (fun x hx => (rFol x hx).2)
      (fun e he => sp56 _ (eF ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2) g3
    exact ⟨g7, f3.trans f7 r13⟩
  -- the pass of (NAMES): the step in front, the two parts, `+copy`; the registers of the needs of the two parts
  -- and of what they hand back are new for the state before the step in front
  have NX : ∀ surG : Sure LS, Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False) →
      Names s1 s7 (fun x => x ∈ lazyRegs (ofSure surG))
        (fun o => ∃ q ∈ entries (A 0) (ofSure surG) whole, q.o = o) := fun surG hNm =>
    (((hNm.trans (PQ.names) r13 b13
        (fun x hx h => by rw [lazyRegs_ofSure] at h; exact absurd (hQr x h) (by omega))
        (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)).trans (PP.names) (by omega) (by omega)
        (fun x hx h => by rw [lazyRegs_ofSure] at h; exact absurd (hPr x h).1 (by omega))
        (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)).trans (copy_names h7 PP.ok CP (fun _ => False)) (by omega) (by omega)
        (fun x hx h => by
          rcases h with h | h
          · exact absurd (rSub x h).1 (by omega)
          · exact absurd (rFol x h).1 (by omega))
        (fun _ _ h => h)).wide (fun _ _ h => h) (fun _ _ h => h.elim)
  have ST : BlkShape s1 → BlkShape s7 := fun hS => L.shape (PP.shape (PQ.shape (X.shape hS)))
  have KT : CelKeep s1 s7 :=
    ((X.celKeep.trans PQ.celKeep b13).trans PP.celKeep (by omega)).trans L.celKeep (by omega)
  have PT : ParKeep s1 s7 :=
    ((X.parKeep.trans PQ.parKeep b13).trans PP.parKeep (by omega)).trans L.parKeep (by omega)
  refine ⟨hpre.same L.soft hp6, fun surG thG hJ hD hG' hE hN hB hFX hNm hXv => ⟨⟨PN0 surG thG hD hXv, JT _ hJ hG', fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7),
      fun _ => ET _ hE ⟨(Nat.lt_or_ge thQ.there s1.g.bo).elim (fun a => Or.inr (hG' a)) Or.inl, hN⟩,
      fun hs => BT (hB hs), CT, ST, KT, PT, L.celG⟩, fun hG => FX surG (hFX) hG, NX surG (hNm)⟩, ?_, ?_, PN0, JT,
    L.th_nojmp (NoJmp.of_ge PP.ok hth7), ET, BT, FX,
    fun surG thG hJ hD hG' hE hN hB hXv => ⟨PN0 surG thG hD hXv, JT _ hJ hG', fun _ => L.th_nojmp (NoJmp.of_ge PP.ok hth7),
      fun _ => ET _ hE ⟨(Nat.lt_or_ge thQ.there s1.g.bo).elim (fun a => Or.inr (hG' a)) Or.inl, hN⟩,
      fun hs => BT (hB hs), CT, ST, KT, PT, L.celG⟩, NX, CT, ST, KT, PT, L.celG, VT⟩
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

end Formalization.SkaModel.RunSpec
