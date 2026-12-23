import lemmas.RunS.RunNeed
import lemmas.RunS.RunBlkCelCopy
import lemmas.RunS.RunEpiPath
import lemmas.RunS.RunNamesLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+copy` (track RN1, 2026-12-10; the merging `+copy-lazy` 2026-12-13; the flat need 2026-12-15)

`+copy` (Hoon line 6287) merges a second need into the need of a `next`: a new block that hops to the target of
the `next`, with the moves of `+copy-need-make-ops` in front.  `+copy-lazy` (line 6295) merges the entries that
the two needs have at the same blocks, with moves in front of those blocks (`RunMerge.lean`).

2. `CopyPre`, `CopyPost`: what `+copy` may assume (`MergeOK`: the two needs can be merged without loss; needs
   with no entry at a common block can, `MergeOK.of_apart`; tidy needs can, `mergeOK_of_tidy` of `RunNeed.lean`)
   and what it hands back.
3. `copy_mer`, `copy_law`: **the law of `+copy`** (law 6 of the specification): the run of the new code from the
   new block under the merged need in any form is the run of the old code from the target under both needs in
   the form `mergeForm`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 2. What `+copy` may assume and what it hands back -/

/-- **Needs with no entry at a common block can be merged**, when their sure needs meet `PairOK`: the case where
`+copy-lazy` merges the sure needs only. -/
theorem MergeOK.of_apart {first second : Lazy LS}
    (keys : ∀ q ∈ entries (A 0) first whole, ∀ e ∈ entries (A 0) second whole, q.o ≠ e.o)
    (pair : PairOK first.sure.ned second.sure.ned) (X1 : laxOK first = true) (X2 : laxOK second = true) :
    MergeOK first second :=
  ⟨pair, X1, X2,
    fun e he m hm hem => absurd hem (keys ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
      ⟨m.o, m.sure, A 0, whole⟩ (List.mem_map.2 ⟨m, hm, rfl⟩)),
    fun e he m hm hem => absurd hem (keys ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
      ⟨m.o, m.sure, A 0, whole⟩ (List.mem_map.2 ⟨m, hm, rfl⟩))⟩

theorem filter_at_cons (o : Nat) (sr : Sure LS) (v : Noun) (f : Form) (l : List Req) :
    ((⟨o, sr, v, f⟩ : Req) :: l).filter (·.o == o) = ⟨o, sr, v, f⟩ :: l.filter (·.o == o) :=
  filter_cons_eq ⟨o, sr, v, f⟩ l

/-- What `+copy` may assume of the `next` and of the second need in the state `s`: the `next` is a goal of the
state (`GoalN`), the blocks of the entries of the second need exist, its registers are below `re-gen`, none is
named twice or by the need of the `next`, none is a proxy; the two needs can be merged without loss (`MergeOK`;
`MergeOK.of_apart` when no block holds an entry of both). -/
structure CopyPre (s : GenSf TM) (first : NextL LS) (second : Lazy LS) : Prop where
  goal : GoalN s first.laz first.th
  ent : ∀ q ∈ entries (A 0) second whole, EntAt s q.o
  /-- a block that holds an entry of both needs is no soft label (`+copy-lazy` reading `sofp.gen` crashes on
  one: a soft label is in one need at a time) -/
  apart : ∀ e ∈ first.laz.ents, ∀ m ∈ second.ents, e.o = m.o → HoonMap.get s.sofp e.o = none
  regs : ∀ r ∈ lazyRegs second, r < s.g.re
  nodup : (lazyRegs first.laz ++ lazyRegs second).Nodup
  ncond : ∀ r ∈ lazyRegs second, HoonMap.get s.g.cond r = none
  merge : MergeOK first.laz second
  /-- (ONCE), since 2026-12-17 (finding F-M): nothing of the state writes a register of the second need -/
  once2 : Once s second
  /-- (OWN), since 2026-12-20: no entry of the second need is at `last` or `plain` of an open soft call -/
  own2 : ∀ q ∈ entries (A 0) second whole, Own s q.o
  /-- (CEL-G), since 2026-12-23 (run 46): the block of every entry of the second need is guarded in its own body
  (the first need has it in `goal`) -/
  cel2 : ∀ q ∈ entries (A 0) second whole, CelLab s q.o
  par2 : ∀ q ∈ entries (A 0) second whole, NoPar s q.o

/-- The goal of the second part when it is a sure need whose registers are in no family before the first. -/
theorem famGoal_sure {s3 s5 : GenSf TM} {surP : Sure LS} (hn : ∀ r ∈ flattenNeed surP.ned, NoFam s3 r)
    (hr : ∀ r ∈ flattenNeed surP.ned, r < s3.g.re) (f : FamFr s3 s5) :
    GFree s5 (ofSure surP) ∧ PendFam s5 (ofSure surP) :=
  ⟨fun x hx => hx.elim (fun h => f.noFam (hn x h) (hr x h)) (fun ⟨_, he, _⟩ => (by cases he)),
    fun _ he => (by cases he)⟩

/-- What `+copy` hands back, from the state `s` to `s'` with `nex`. -/
structure CopyPost (s s' : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) (gul : Noun := A 0) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  bo_le : s.g.bo ≤ s'.g.bo
  re_le : s.g.re ≤ s'.g.re
  tags : s'.g.tags = s.g.tags
  cond_eq : s'.g.cond = s.g.cond
  /-- frame: an old block that holds no entry of the second need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) second whole, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block stays, with its parameters -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  /-- `then.nex` is a new block without parameters, jumped to without arguments -/
  th_args : nex.th.args = []
  th_new : s.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s'.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at blocks of entries of the two needs -/
  ent : ∀ q ∈ entries (A 0) nex.laz whole, EntAt s' q.o ∧
    ∃ e, (e ∈ entries (A 0) first.laz whole ∨ e ∈ entries (A 0) second whole) ∧ e.o = q.o
  /-- its registers are new or those of the two needs, none twice, none a proxy -/
  regs : ∀ x ∈ lazyRegs nex.laz, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s'.g.cond x = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag is the tag of the block
  of an entry of the second need -/
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re ≤ k ∧ ∃ q ∈ entries (A 0) second whole, HoonMap.get s.g.tags q.o = some e.2)
  /-- (RUN): the new code from the new block under the need handed back, against the old code from the target
  of the `next` under both needs; the merged need in any form, the two needs in one form (`mergeForm`) -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider),
    WOld w s (first.laz :: second :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
    RidersApart ((first.laz, A 0, whole) :: (second, A 0, whole) :: rs) →
    ∃ f', RunS (gul := gul) w s' nex.th (riders nex.th.there ((nex.laz, v, f) :: rs)) =
      RunS (gul := gul) w s first.th (riders first.th.there ((first.laz, v, f') :: (second, v, f') :: rs))
  /-- (JUMPS), since 2026-12-17: the new block hops to the `then` of the `next`; the other blocks keep their
  jump targets -/
  jumps : Jmps s s' (fun t => t = first.th.there)
  /-- (EPI-DOM), since 2026-12-21 (run 34): the frame of the edges; the one new block hops to the `then` -/
  edges : EJ s.g.bo s s' (fun t => t = first.th.there)
  /-- (TH-NOJMP), since 2026-12-20: the new block is no jump target -/
  th_nojmp : NoJmp s nex.th.there → NoJmp s' nex.th.there
  /-- (DEFS) and (ONCE), since 2026-12-17 (finding F-M): the ops of the merges define registers of the two needs
  and no register of the need handed back -/
  defs : Defs s s' (fun x => x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second)
  once : Once s' nex.laz
  /-- (BLK-SHAPE), since 2026-12-23 (run 43): a hop block and ops in front of blocks -/
  shape : BlkShape s → BlkShape s'
  /-- (CEL-KEEP), (CEL-G), since 2026-12-23 (run 46): the ops of `+copy` are no `%hed` / `%tal`; the entries of
  the need handed back are at blocks of entries of the two needs -/
  celKeep : CelKeep s s'
  parKeep : ParKeep s s'
  celG : CelG s' nex.laz nex.th
  /-- (ENT-REG-OLD), since 2026-12-23 (run 47): a register of an entry of the need handed back at an old block is
  new, or a register of an entry of one of the two needs at that block (the merge is per label) -/
  entReg : ∀ q ∈ entries (A 0) nex.laz whole, q.o < s.g.bo → ∀ r ∈ flattenNeed q.sur.ned, s.g.re ≤ r ∨
    ∃ e, (e ∈ entries (A 0) first.laz whole ∨ e ∈ entries (A 0) second whole) ∧ e.o = q.o ∧
      r ∈ flattenNeed e.sur.ned

/-- `+copy` changes the open code of no block of a bond: its ops go in front of the blocks of the entries of the
second need, and the place of an entry is no block of a bond. -/
theorem CopyPost.bfr {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (L : CopyPost (gul := gul) s s' first second nex) (hok : StOK s) (CP : CopyPre s first second) : BFr s s' :=
  fun o c hc => L.frame o (hok.key_lt hc) (fun q hq e => by
    have := (CP.ent q hq).soft_none hok
    rw [e, hc] at this; cases this)

/-- (OWN) of the need that `+copy` hands back: its target is a new block, its entries are at the places of the
entries of the two needs, and `+copy` changes no soft call. -/
theorem CopyPost.ownG {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (L : CopyPost (gul := gul) s s' first second nex) (hok : StOK s) (C : CopyPre s first second) : OwnG s' nex.laz nex.th :=
  ⟨fun _ => (Own.of_ge hok L.th_new).same L.soft, fun q hq => (by
    obtain ⟨e, he, heo⟩ := (L.ent q hq).2
    rw [← heo]
    rcases he with he | he
    · exact (C.goal.own.ent e he).same L.soft
    · exact (C.own2 e he).same L.soft)⟩

/-- The entries of the two needs and of the riders are at old blocks. -/
theorem CopyPre.ridersE_lt {s : GenSf TM} {first : NextL LS} {second : Lazy LS} (C : CopyPre s first second)
    (hok : StOK s) {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) (v : Noun) (F : Form) :
    ∀ q ∈ ridersE ((first.laz, v, F) :: (second, v, F) :: rs), q.o < s.g.bo := by
  intro q hq
  rw [ridersE_cons, ridersE_cons] at hq
  rcases List.mem_append.1 hq with h | h
  · obtain ⟨q', hq', ho, _⟩ := entries_o h
    rw [← ho]; exact EntAt.lt hok (C.goal.ent q' hq')
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q', hq', ho, _⟩ := entries_o h
      rw [← ho]; exact EntAt.lt hok (C.ent q' hq')
    · exact hN.ridersE_lt hok q h

/-! ## 3. The law of `+copy` -/

/-- **The merges of one `+copy`**: the merges `T`, the first of the sure needs at the new block and the others at
blocks that hold an entry of each need, and the requests `U` of the entries that are not merged. -/
structure CopyMer (s : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) (g' : Gen TM)
    (T : List Tri) (U : List Req) : Prop where
  th : nex.th = jmp0 s.g.bo
  mer : Mer (hopS s first.th).g g' T
  blk : ∀ t ∈ T, t.o = s.g.bo ∨ (t.oldL (A 0) whole ∈ entries (A 0) first.laz whole ∧ t.oldR (A 0) whole ∈ entries (A 0) second whole)
  olds : (about (A 0) s.g.bo first.laz whole ++ about (A 0) s.g.bo second whole).Perm (triOldW (A 0) whole T ++ U)
  news : (about (A 0) s.g.bo nex.laz whole).Perm (T.map (Tri.new (A 0) whole) ++ U)
  stay : ∀ q ∈ U, q ∈ entries (A 0) first.laz whole ∨ q ∈ entries (A 0) second whole
  ent : ∀ q ∈ entries (A 0) nex.laz whole, ∃ e, (e ∈ entries (A 0) first.laz whole ∨ e ∈ entries (A 0) second whole) ∧ e.o = q.o
  /-- the entries at the blocks of `P`, in their order, when no block of `P` holds an entry of both needs -/
  labs : ∀ P : Nat → Bool, (∀ e ∈ first.laz.ents, ∀ m ∈ second.ents, e.o = m.o → P e.o = false) →
    nex.laz.ents.filter (fun e => P e.o) =
      first.laz.ents.filter (fun e => P e.o) ++ second.ents.filter (fun e => P e.o)

/-- **The steps of `+copy`**: a new block that hops to the `then` of the `next`, and the merges of `+copy-lazy`
at it. -/
theorem copy_mer {s : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} {g' : Gen TM}
    (h : copyL first second s.g = some (nex, g')) (hok : StOK s) (C : CopyPre s first second) :
    ∃ T U, CopyMer s first second nex g' T U := by
  unfold copyL at h
  obtain ⟨o, g1, he, h⟩ := bindC_some h
  rw [(liftS_soft (emit_eq s _ hok.nodrop)).2] at he
  cases he
  obtain ⟨laz, g2, hl, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := pureC_some h
  obtain ⟨n, K, T, e, M, S⟩ := copyLazyL_mer _ _ _ _ _ _ hl C.merge
  obtain ⟨U, pO, pN, hU, hT⟩ := S.both
  refine ⟨⟨s.g.bo, first.laz.sure, second.sure, n, K⟩ :: T, U, rfl, M, ?_, ?_, ?_, hU, ?_,
    fun P hP => copyLazyL_filter _ _ _ _ _ _ hl P hP⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (hT t ht)
  · rw [about_eq, about_eq]
    exact ((List.perm_middle (a := (⟨s.g.bo, second.sure, A 0, whole⟩ : Req)) (l₁ := entries (A 0) first.laz whole)
      (l₂ := entries (A 0) second whole)).trans (pO.cons _)).cons _
  · rw [about_eq, e]
    exact pN.cons _
  · intro q hq
    rcases List.mem_append.1 (pN.mem_iff.1 hq) with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
      exact ⟨_, Or.inl (hT t ht).1, rfl⟩
    · exact (hU q h1).elim (fun h2 => ⟨q, Or.inl h2, rfl⟩) (fun h2 => ⟨q, Or.inr h2, rfl⟩)

/-- The state after the hop block is well formed; the registers of the merges and of the requests that stay are
those of the two needs, none twice. -/
theorem CopyMer.pre {s : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} {g' : Gen TM}
    {T : List Tri} {U : List Req} (X : CopyMer s first second nex g' T U) (hok : StOK s)
    (C : CopyPre s first second) :
    StOK (hopS s first.th) ∧ (T.flatMap Tri.regs ++ regsOf U).Nodup ∧
    (∀ x, x ∈ T.flatMap Tri.regs ++ regsOf U ↔ x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second) := by
  obtain ⟨bt, hbt, hpar⟩ := C.goal.th_blk
  have ht : first.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s first.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, C.goal.th_args]) (by simp [finTargets]; exact C.goal.th_soft)
  have hP : (lazyRegs first.laz ++ lazyRegs second).Perm (T.flatMap Tri.regs ++ regsOf U) := by
    have := regsOf_perm X.olds
    rwa [regsOf_append, regsOf_about, regsOf_about, regsOf_append, regsOf_triOldW] at this
  exact ⟨hok1, hP.nodup C.nodup, fun x => by rw [← hP.mem_iff, List.mem_append]⟩

set_option maxHeartbeats 800000 in
/-- **The law of `+copy`** (Hoon line 6345), whatever soft calls are open: the run of the new code from the new
block under the merged need is the run of the old code from the target of the `next` under both needs.  The two
needs may have entries at the same blocks (`MergeOK`), and entries at soft labels, which stay as they are, in
their order. -/
theorem copy_law {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hok : StOK s)
    (C : CopyPre s first second) : CopyPost (gul := gul) s s' first second nex := by
  obtain ⟨gb, hc, rfl⟩ := liftS_some h
  clear h
  obtain ⟨bt, hbt, hpar⟩ := C.goal.th_blk
  obtain ⟨T, U, X⟩ := copy_mer hc hok C
  obtain ⟨hok1, hndTU, hmem⟩ := X.pre hok C
  obtain ⟨ndT, ndU, ndTU⟩ := List.nodup_append.1 hndTU
  have hin : ∀ x ∈ T.flatMap Tri.regs, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second := fun x hx =>
    (hmem x).1 (List.mem_append_left _ hx)
  have hlt : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → x < s.g.re := fun x hx =>
    hx.elim (C.goal.regs x) (C.regs x)
  have hnc : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → HoonMap.get s.g.cond x = none := fun x hx =>
    hx.elim (C.goal.ncond x) (C.ncond x)
  -- the block of a merge is no soft label and no block of a bond
  have hTo : ∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases X.blk t ht with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      obtain ⟨m, hm, hmm⟩ := List.mem_map.1 h2
      have heo : e.o = t.o := congrArg Req.o hee
      have hmo : m.o = t.o := congrArg Req.o hmm
      have hno : HoonMap.get s.sofp t.o = none := by
        rw [← heo]; exact C.apart e he m hm (heo.trans hmo.symm)
      refine ⟨hno, ?_⟩
      rcases C.goal.ent _ h1 with ⟨_, hs⟩ | hs
      · exact hs
      · have hs' : (HoonMap.get s.sofp t.o).isSome = true := hs
        rw [hno] at hs'; cases hs'
  have hTc : ∀ t ∈ T, CelLab (hopS s first.th) t.o := by
    intro t ht
    rcases X.blk t ht with h | ⟨h1, _⟩
    · rw [h]; exact CelLab.emitS_new s opsCel_nil
    · exact (C.goal.cel.entC _ h1).emitS_old (EntAt.lt hok (C.goal.ent _ h1)) _
  obtain ⟨hok', P, hunp, nN, rN, rK, cov, hrun⟩ := mer_law (gul := gul) T (s := hopS s first.th) X.mer hok1 ndT
    (fun x hx => hlt x (hin x hx)) (fun x hx => hnc x (hin x hx)) hTo
    (fun t ht o' c hc => by
      rcases X.blk t ht with h | ⟨h1, _⟩
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        rw [h]; omega
      · exact ⟨(C.goal.own.ent _ h1 o' c hc).2.1.symm, (C.goal.own.ent _ h1 o' c hc).1.symm⟩)
  have hbo : gb.bo = s.g.bo + 1 := congrArg (fun g : Gen TM => g.bo) P.rest
  have hKeep1 : CelKeep (hopS s first.th) (⟨gb, s.soft, s.sofp⟩ : GenSf TM) :=
    CelKeep.prep (K := triK T) (fun o => P.blocks o) (fun o _ => triK_opsCel X.mer o)
  have hKeep : CelKeep s (⟨gb, s.soft, s.sofp⟩ : GenSf TM) := (CelKeep.emitS s _).trans hKeep1 (Nat.le_succ _)
  have hPKeep : ParKeep s (⟨gb, s.soft, s.sofp⟩ : GenSf TM) :=
    (ParKeep.emitS s _).trans (ParKeep.prep (s := hopS s first.th) (K := triK T) (fun o => P.blocks o)) (Nat.le_succ _)
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  have htg : gb.tags = s.g.tags := by
    have e := congrArg (fun g : Gen TM => g.tags) P.rest; exact e
  have hre' : s.g.re ≤ gb.re := P.re_le
  have U1 : ∀ x, HoonMap.get (unpM (hopS s first.th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop first.th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have b1 : ∀ q ∈ entries (A 0) first.laz whole, q.o < s.g.bo := fun q hq => EntAt.lt hok (C.goal.ent q hq)
  have b2 : ∀ q ∈ entries (A 0) second whole, q.o < s.g.bo := fun q hq => EntAt.lt hok (C.ent q hq)
  have frm : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) second whole, q.o ≠ x) →
      HoonMap.get (unpM gb) x = HoonMap.get (unpM s.g) x := fun x hx hno => by
    rw [hunp x, U1, if_neg (Nat.ne_of_lt hx), triK_nil_of (fun t ht e => by
      rcases X.blk t ht with h | ⟨_, h⟩
      · omega
      · exact hno _ h e)]
    cases HoonMap.get (unpM s.g) x <;> rfl
  have keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM gb) x = some b' ∧ b'.par = b.par := fun x b hb => by
    have hx := unpM_lt hok (by rw [hb]; rfl)
    refine ⟨⟨b.par, triK T x ++ b.body, b.fin⟩, ?_, rfl⟩
    rw [hunp x, U1, if_neg (Nat.ne_of_lt hx), hb]; rfl
  have hPN : (lazyRegs nex.laz).Perm ((T.flatMap fun t => flattenNeed t.n) ++ regsOf U) := by
    have := regsOf_perm X.news
    rwa [regsOf_about, regsOf_append, regsOf_triNew] at this
  have hregs : ∀ x ∈ lazyRegs nex.laz, x < gb.re ∧
      (s.g.re ≤ x ∨ x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second) := fun x hx => by
    rcases List.mem_append.1 (hPN.mem_iff.1 hx) with h | h
    · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 h
      obtain ⟨h1, h2⟩ := rN t ht x hxt
      exact ⟨h1, h2.imp_right (fun h3 => hin x (List.mem_flatMap.2 ⟨t, ht, h3⟩))⟩
    · have h' := (hmem x).1 (List.mem_append_right _ h)
      exact ⟨by have := hlt x h'; omega, Or.inr h'⟩
  have hndN : (lazyRegs nex.laz).Nodup := hPN.symm.nodup (List.nodup_append.2 ⟨nN, ndU, fun x hx y hy e => by
    subst e
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hx
    rcases (rN t ht x hxt).2 with h | h
    · have := hlt x ((hmem x).1 (List.mem_append_right _ hy))
      have h' : s.g.re ≤ x := h
      omega
    · exact ndTU x (List.mem_flatMap.2 ⟨t, ht, h⟩) x hy rfl⟩)
  have hEntReg : ∀ q ∈ entries (A 0) nex.laz whole, q.o < s.g.bo → ∀ r ∈ flattenNeed q.sur.ned, s.g.re ≤ r ∨
      ∃ e, (e ∈ entries (A 0) first.laz whole ∨ e ∈ entries (A 0) second whole) ∧ e.o = q.o ∧
        r ∈ flattenNeed e.sur.ned := by
    intro q hq hlt r hr
    have hq' : q ∈ about (A 0) s.g.bo nex.laz whole := List.mem_cons_of_mem _ hq
    rcases List.mem_append.1 (X.news.mem_iff.1 hq') with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      have hlt' : t.o < s.g.bo := hlt
      have hr' : r ∈ flattenNeed t.n := hr
      rcases (rN t ht r hr').2 with h1 | h1
      · exact Or.inl h1
      · rcases X.blk t ht with hb | ⟨hl, hrr⟩
        · omega
        · rcases List.mem_append.1 h1 with h2 | h2
          · exact Or.inr ⟨_, Or.inl hl, rfl, h2⟩
          · exact Or.inr ⟨_, Or.inr hrr, rfl, h2⟩
    · exact Or.inr ⟨q, X.stay q h, rfl, hr⟩
  rw [show nex = ⟨nex.laz, jmp0 s.g.bo⟩ from by rw [← X.th]]
  refine ⟨hok', rfl, rfl, by show s.g.bo ≤ gb.bo; omega, hre', htg, hcd, frm, keep, rfl, Nat.le_refl _,
    ⟨_, by show HoonMap.get (unpM gb) s.g.bo = _; rw [hunp, U1, if_pos rfl]; rfl, rfl⟩, ?_, hregs, hndN, ?_,
    fun k e hke => Or.inl (by rw [← hcd]; exact hke), ?_,
    (Jmps.emit s (T := fun t => t = first.th.there) ⟨[], [], Termin.hop first.th⟩ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht)).trans (T' := NoT)
      (Jmps.prepU (s := hopS s first.th) (s' := ⟨gb, s.soft, s.sofp⟩) rfl _ hunp) (Nat.le_succ _)
      (fun _ _ h => h.elim),
    (EJ.emit hok (T := fun t => t = first.th.there) ⟨[], [], Termin.hop first.th⟩ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht)).trans
      (EJ.prepU (s := hopS s first.th) (s' := ⟨gb, s.soft, s.sofp⟩) hok1.elt (fun _ => False) rfl _ hunp)
      (Nat.le_succ _) (fun _ hf => hf.elim),
    fun h => (h.emit ⟨[], [], Termin.hop first.th⟩ (fun hm => by
      have e : s.g.bo = first.th.there := List.mem_singleton.1 hm
      have := unpM_lt hok (show (HoonMap.get (unpM s.g) first.th.there).isSome = true by rw [hbt]; rfl)
      omega)).prepU (s := hopS s first.th) (s' := ⟨gb, s.soft, s.sofp⟩) rfl _ hunp,
    (Defs.emit hok (R := fun x => x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second) ⟨[], [], Termin.hop first.th⟩
      (by simp [Opt.blockDefs])).trans
      (Defs.prepU (s := hopS s first.th) (s' := ⟨gb, s.soft, s.sofp⟩) rfl _ hunp (fun x p hp d hd => by
        obtain ⟨t, ht, _, hpt⟩ := mem_triK.1 hp
        exact ((rK t ht p hpt d (aliasDst_mem hd)).2).imp id (fun h => hin d (List.mem_flatMap.2 ⟨t, ht, h⟩))))
      (Nat.le_refl _) (fun _ _ h => h),
    fun x hx => by
      have hD := mer_dsts X.mer hok1.nodrop ndT (fun x hx => hlt x (hin x hx))
      have base : NoDef (hopS s first.th) x := by
        by_cases hge : s.g.re ≤ x
        · exact NoDef.of_ge hok1 hge
        · rcases (hregs x hx).2 with h | h | h
          · exact absurd h hge
          · exact (C.goal.once x h).emit _ (by simp [Opt.blockDefs])
          · exact (C.once2 x h).emit _ (by simp [Opt.blockDefs])
      refine NoDef.prepU (s' := ⟨gb, s.soft, s.sofp⟩) base rfl _ hunp (fun o p hp d hd e => ?_)
      obtain ⟨t', ht', _, hpt⟩ := mem_triK.1 hp
      obtain ⟨d1, d2⟩ := hD.2 t' ht' d (List.mem_filterMap.2 ⟨p, hpt, hd⟩)
      subst e
      rcases List.mem_append.1 (hPN.mem_iff.1 hx) with h | h
      · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 h
        exact d2 t ht hxt
      · exact ndTU d (List.mem_flatMap.2 ⟨t', ht', d1⟩) d h rfl, fun h => (h.emitHop hok.toLab [] C.goal.th_args (unpM_lt hok (by rw [hbt]; rfl)) (par_nil_of_unp C.goal.th_blk) C.goal.cel.thC).prep P
        (fun o _ => ⟨triK_opsCel X.mer o, fun d hd => by
          obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
          obtain ⟨t', ht', _, hpt⟩ := mem_triK.1 hp
          have hD := mer_dsts X.mer hok1.nodrop ndT (fun x hx => hlt x (hin x hx))
          exact hnc d (hin d (List.mem_flatMap.2 ⟨t', ht', (hD.2 t' ht' d (List.mem_filterMap.2 ⟨p, hpt, hpd⟩)).1⟩))⟩)
        (fun o => by
          by_cases hx : ∃ t ∈ T, t.o = o
          · obtain ⟨t, ht, rfl⟩ := hx; exact Or.inr (hTc t ht)
          · exact Or.inl (triK_nil_of (fun t ht e => hx ⟨t, ht, e⟩)))
        (by
          have hD := mer_dsts X.mer hok1.nodrop ndT (fun x hx => hlt x (hin x hx))
          have hN := mer_dnd X.mer hok1.nodrop ndT (fun x hx => hlt x (hin x hx))
          have hT := triK_once ndT hN (fun t ht d hd => (hD.2 t ht d hd).1)
          have hO1 : RawOnceB (hopS s first.th) := h.once.emitS (blkOnceB_nil _ _) (by def_fresh)
          have hF : ∀ o, DefFresh (hopS s first.th) (opDsts (triK T o)) := fun o =>
            (DefFresh.of_noDef (s := s) (fun r hr => by
              obtain ⟨t', ht', _, hr'⟩ := triK_dst hr
              have hi := hin r (List.mem_flatMap.2 ⟨t', ht', (hD.2 t' ht' r hr').1⟩)
              exact ⟨hi.elim (C.goal.once r) (C.once2 r), hnc r hi⟩)).emitS
              (fun r _ hm => by simp [Opt.blockDefs] at hm)
          exact hO1.ofPrep P rfl (fun o _ => ⟨hT.1 o, hF o⟩) (fun o o' r _ _ => hT.2 o o' r)),
      hKeep, hPKeep, ?celG, hEntReg⟩
  case celG =>
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
    · exact hKeep1 s.g.bo (Nat.lt_succ_self _) (CelLab.emitS_new s opsCel_nil)
    · obtain ⟨e, he, heo⟩ := X.ent q hq
      rw [← heo]
      have hlt' : e.o < s.g.bo := EntAt.lt hok (he.elim (C.goal.ent e) (C.ent e))
      exact hKeep e.o hlt' (he.elim (C.goal.cel.entC e) (C.cel2 e))
    · obtain ⟨e, he, heo⟩ := X.ent q hq
      rw [← heo]
      have hlt' : e.o < s.g.bo := EntAt.lt hok (he.elim (C.goal.ent e) (C.ent e))
      exact hPKeep e.o hlt' (he.elim (C.goal.cel.entP e) (C.par2 e))
  · -- the entries of the need handed back
    intro q hq
    obtain ⟨e, he, heo⟩ := X.ent q hq
    refine ⟨?_, e, he, heo⟩
    have hex : EntAt s q.o := by
      rw [← heo]; exact he.elim (C.goal.ent e) (C.ent e)
    rcases hex with ⟨hex, hs⟩ | hs
    · refine Or.inl ⟨?_, hs⟩
      cases hb : HoonMap.get (unpM s.g) q.o with
      | none => rw [hb] at hex; cases hex
      | some b =>
        obtain ⟨b', hb', _⟩ := keep q.o b hb
        show (HoonMap.get (unpM gb) q.o).isSome = true
        rw [hb']; rfl
    · exact Or.inr hs
  · -- none a proxy
    intro x hx
    show HoonMap.get gb.cond x = none
    rw [hcd]
    rcases (hregs x hx).2 with h | h
    · exact cond_none_of_ge hok h
    · exact hnc x h
  · -- (RUN)
    intro σ w v f rs hW hN hRA
    obtain ⟨F, hF'⟩ : ∃ F, F = mergeForm f v T := ⟨_, rfl⟩
    refine ⟨F, ?_⟩
    have hRA' : RidersApart ((first.laz, v, F) :: (second, v, F) :: rs) :=
      (ridersApart_iff ((first.laz, v, F) :: (second, v, F) :: rs)).2
        ((ridersApart_iff ((first.laz, A 0, whole) :: (second, A 0, whole) :: rs)).1 hRA)
    obtain ⟨hR1, hRt⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hR2, _⟩ := List.pairwise_cons.1 hRt
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    rw [← hop_law hok first.th C.goal.th_args ⟨bt, hbt, hpar⟩ w _ hRA' (C.ridersE_lt hok hN v F) bF]
    -- the requests that stay, those at soft labels last and in the order of the need handed back
    obtain ⟨lab, hlab⟩ : ∃ lab : Req → Bool, ∀ q, lab q = (HoonMap.get s.sofp q.o).isSome := ⟨_, fun _ => rfl⟩
    have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
    have hTnew : (T.map (Tri.new (A 0) whole)).filter lab = [] :=
      List.filter_eq_nil_iff.2 (fun q hq => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
        rw [hlab]
        show ¬ (HoonMap.get s.sofp t.o).isSome = true
        rw [(hTo t ht).1]; simp)
    have hUl : (U.filter lab).Perm ((entries (A 0) nex.laz whole).filter lab) := by
      have h1 := (X.news.filter lab).symm
      rw [List.filter_append, hTnew, List.nil_append, about_eq, List.filter_cons] at h1
      rwa [if_neg (by rw [hlab]; show ¬ (HoonMap.get s.sofp s.g.bo).isSome = true; rw [hbo_no]; simp)] at h1
    obtain ⟨U', hU'⟩ : ∃ U' : List Req,
        U' = U.filter (fun q => !lab q) ++ (entries (A 0) nex.laz whole).filter lab := ⟨_, rfl⟩
    have hUU : U.Perm U' := by
      rw [hU']
      exact ((List.filter_append_perm (fun q => !lab q) U).symm.trans
        (List.Perm.append_left _ (by
          have e : U.filter (fun q => !!lab q) = U.filter lab := List.filter_congr (fun q _ => by simp)
          rw [e]; exact hUl)))
    have ndTU' : ∀ x ∈ T.flatMap Tri.regs, ∀ y ∈ regsOf U', x ≠ y := fun x hx y hy =>
      ndTU x hx y ((regsOf_perm hUU).mem_iff.2 hy)
    have hmemU' : ∀ x, x ∈ regsOf U' → x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second := fun x hx =>
      (hmem x).1 (List.mem_append_right _ ((regsOf_perm hUU).mem_iff.2 hx))
    -- the requests of the three needs at the noun, up to order
    have pO : (about v s.g.bo first.laz F ++ about v s.g.bo second F).Perm (triOldW v F T ++ U'.map (reV v F)) := by
      have := (X.olds.trans (List.Perm.append_left _ hUU)).map (reV v F)
      rwa [List.map_append, List.map_append, ← about_reV, ← about_reV, triOldW_reV] at this
    have pN : (about v s.g.bo nex.laz f).Perm (T.map (Tri.new v f) ++ U'.map (reV v f)) := by
      have := (X.news.trans (List.Perm.append_left _ hUU)).map (reV v f)
      rwa [List.map_append, ← about_reV, triNew_reV] at this
    have aO : (about v s.g.bo first.laz F ++ about v s.g.bo second F).Pairwise ApartR :=
      pairwise_of_nodup (by rw [regsOf_append, regsOf_about, regsOf_about]; exact C.nodup)
    have aN : (about v s.g.bo nex.laz f).Pairwise ApartR :=
      pairwise_of_nodup (by rw [regsOf_about]; exact hndN)
    -- the one form of the two needs is the form of each merge on its registers, and `f` elsewhere
    have gO : ReqEq (triOldW v F T ++ U'.map (reV v F)) (triOld v f T ++ U'.map (reV v f)) :=
      (triOld_glue v f F T (fun t ht x hx => by rw [hF']; exact mergeForm_in f v T ndT ht hx)).append
        (reqEq_reform v F f U' (fun q hq x hx => by
          rw [hF']
          exact mergeForm_out f v T x (fun h => ndTU' x h x (mem_regsOf.2 ⟨q, hq, hx⟩) rfl)))
    have eO : ReqEq (riders s.g.bo ((first.laz, v, F) :: (second, v, F) :: rs))
        ([] ++ (triOld v f T ++ (U'.map (reV v f) ++ riders s.g.bo rs))) := by
      rw [riders_cons, riders_cons, ← List.append_assoc, List.nil_append, ← List.append_assoc]
      exact ((reqEq_of_perm pO aO).trans gO).append (ReqEq.refl _)
    have eN : ReqEq (riders s.g.bo ((nex.laz, v, f) :: rs))
        ([] ++ (T.map (Tri.new v f) ++ (U'.map (reV v f) ++ riders s.g.bo rs))) := by
      rw [riders_cons, List.nil_append, ← List.append_assoc]
      exact (reqEq_of_perm pN aN).append (ReqEq.refl _)
    -- the requests at soft labels, without their forms: the same on both sides, in the same order
    have lE : ∀ (l : Lazy LS) (f0 : Form), labsU s (entries v l f0) =
        (l.ents.filter (fun e => (HoonMap.get s.sofp e.o).isSome)).map (fun e => (e.o, e.sure, v)) := by
      intro l f0
      simp only [labsU, labs, entries, List.filter_map, List.map_map]
      rfl
    have lA : ∀ (l : Lazy LS) (f0 : Form), labsU s (about v s.g.bo l f0) = labsU s (entries v l f0) := by
      intro l f0
      rw [about_eq]
      show labsU s ([_] ++ _) = _
      rw [labsU_append, labsU_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact hbo_no), List.nil_append]
      rfl
    have lU : labsU s (U'.map (reV v f)) = labsU s (entries v nex.laz f) := by
      rw [hU', List.map_append, labsU_append, labsU_nil_of (fun q hq => by
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
        have := (List.mem_filter.1 hq0).2
        rw [hlab] at this
        show HoonMap.get s.sofp q0.o = none
        cases hg : HoonMap.get s.sofp q0.o with
        | none => rfl
        | some p => rw [hg] at this; simp at this), List.nil_append, entries_reV v nex.laz f]
      simp only [labsU, labs, List.filter_map, List.map_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun q _ => ?_
      rw [hlab]
      show ((HoonMap.get s.sofp q.o).isSome && (HoonMap.get s.sofp q.o).isSome) = (HoonMap.get s.sofp q.o).isSome
      cases (HoonMap.get s.sofp q.o).isSome <;> rfl
    have lT1 : labsU s (T.map (Tri.new v f)) = [] := labsU_nil_of (fun q hq => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq; exact (hTo t ht).1)
    have lT2 : labsU s (triOld v f T) = [] := labsU_nil_of (fun q hq => by
      obtain ⟨t, ht, hq'⟩ := List.mem_flatMap.1 hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact (hTo t ht).1
      · exact (hTo t ht).1)
    have lN : labsU s (riders s.g.bo ((nex.laz, v, f) :: rs)) =
        labsU s ([] ++ (T.map (Tri.new v f) ++ (U'.map (reV v f) ++ riders s.g.bo rs))) := by
      rw [riders_cons, List.nil_append, labsU_append, labsU_append, labsU_append, lT1, List.nil_append, lU, lA]
    have lO : labsU s (riders s.g.bo ((first.laz, v, F) :: (second, v, F) :: rs)) =
        labsU s ([] ++ (triOld v f T ++ (U'.map (reV v f) ++ riders s.g.bo rs))) := by
      rw [riders_cons, riders_cons, List.nil_append, labsU_append, labsU_append, labsU_append, labsU_append, lT2,
        List.nil_append, lU, lA, lA, lE, lE, lE, ← List.append_assoc, ← List.map_append,
        X.labs (fun o => (HoonMap.get s.sofp o).isSome) (fun e he m hm hem => by rw [C.apart e he m hm hem]; rfl)]
    show RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 s.g.bo) (riders s.g.bo ((nex.laz, v, f) :: rs)) =
      RunS (gul := gul) w (hopS s first.th) (jmp0 s.g.bo) (riders s.g.bo ((first.laz, v, F) :: (second, v, F) :: rs))
    rw [RunS_reqEqU (s := ⟨gb, s.soft, s.sofp⟩) w _ eN lN, RunS_reqEqU (s := hopS s first.th) w _ eO lO]
    refine hrun w s.g.bo v f [] (U'.map (reV v f) ++ riders s.g.bo rs) (hok.soft_none (Nat.le_refl _))
      ⟨_, by rw [U1, if_pos rfl], rfl⟩ (fun q hq x hx => ?_)
    simp only [List.nil_append, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
      have hxU : x ∈ regsOf U' := mem_regsOf.2 ⟨q0, hq0, hx⟩
      exact ⟨hlt x (hmemU' x hxU), fun h => ndTU' x h x hxU rfl⟩
    · obtain ⟨r, hr, hreg⟩ := riders_regs hq
      have hxr := hreg x hx
      refine ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x hxr, fun h => ?_⟩
      rcases hin x h with h | h
      · exact hR1 r (List.mem_cons_of_mem _ hr) x h hxr
      · exact hR2 r hr x h hxr
    · obtain ⟨_, hfr⟩ := hW.frames q hq
      obtain ⟨hlt', hno⟩ := hfr x hx
      refine ⟨hlt', fun h => ?_⟩
      rcases hin x h with h | h
      · exact hno first.laz (by simp) h
      · exact hno second (by simp) h

/-- The need that `+copy` hands back is tidy when the two needs are, and keeps (LAXIN). -/
theorem copyPost_tidy {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (T1 : Tidy first.laz) (T2 : Tidy second)
    (X1 : laxOK first.laz = true) (X2 : laxOK second = true) : Tidy nex.laz ∧ laxOK nex.laz = true :=
  copyL_tidy (liftS_soft h).2 T1 T2 X1 X2

/-- The need that `+copy` hands back keeps the `%both` half of the normal form (`NormB`). -/
theorem copyPost_normB {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (N1 : NormA first.laz) (N2 : NormA second)
    (B1 : NormB first.laz) (B2 : NormB second) : NormB nex.laz :=
  copyL_normB (liftS_soft h).2 N1 N2 B1 B2

/-- **An entry at a soft label of the need that `+copy` hands back is an entry of one of the two needs**, with
its need: no soft label holds an entry of both needs (`CopyPre.apart`, `+merge-ent` crashes there), so `+copy`
merges nothing at a soft label. -/
theorem copy_softs {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hok : StOK s) (C : CopyPre s first second) :
    ∀ q ∈ entries (A 0) nex.laz whole, (HoonMap.get s.sofp q.o).isSome = true →
      q ∈ entries (A 0) first.laz whole ∨ q ∈ entries (A 0) second whole := by
  obtain ⟨gb, hc, rfl⟩ := liftS_some h
  obtain ⟨T, U, X⟩ := copy_mer hc hok C
  intro q hq hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
  have hf : e ∈ nex.laz.ents.filter (fun e => (HoonMap.get s.sofp e.o).isSome) :=
    List.mem_filter.2 ⟨he, hs⟩
  rw [X.labs (fun o => (HoonMap.get s.sofp o).isSome)
    (fun e he m hm hem => by rw [C.apart e he m hm hem]; rfl)] at hf
  rcases List.mem_append.1 hf with h1 | h1
  · exact Or.inl (List.mem_map.2 ⟨e, (List.mem_filter.1 h1).1, rfl⟩)
  · exact Or.inr (List.mem_map.2 ⟨e, (List.mem_filter.1 h1).1, rfl⟩)

/-! ## 4. `+copy` as a step of the families (thirty-eighth run) -/

/-- **`+copy` as a step of the families** (the pass of (HOME)): the hop block names no register; the merges put
ops in front of the new block and of blocks that hold an entry of both needs, which are no soft labels and no
blocks of bonds; the ops and the merged needs name registers of the needs merged, which are block registers, in
no family, and new registers.  An entry at a soft label stays as it is. -/
theorem copy_fam {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hok : StOK s) (C : CopyPre s first second)
    (hG : FamG s first.laz) (hG2 : GFree s second ∧ PendFam s second) : FamG s' nex.laz ∧ FamFr s s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨gb, hc, rfl⟩ := liftS_some h
  clear h
  obtain ⟨bt, hbt, hpar⟩ := C.goal.th_blk
  obtain ⟨T, U, X⟩ := copy_mer hc hok C
  obtain ⟨hok1, hndTU, hmem⟩ := X.pre hok C
  obtain ⟨ndT, ndU, ndTU⟩ := List.nodup_append.1 hndTU
  have hin : ∀ x ∈ T.flatMap Tri.regs, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second := fun x hx =>
    (hmem x).1 (List.mem_append_left _ hx)
  have hlt : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → x < s.g.re := fun x hx =>
    hx.elim (C.goal.regs x) (C.regs x)
  have hnc : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → HoonMap.get s.g.cond x = none := fun x hx =>
    hx.elim (C.goal.ncond x) (C.ncond x)
  -- the block of a merge is no soft label and no block of a bond
  have hTo : ∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases X.blk t ht with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      obtain ⟨m, hm, hmm⟩ := List.mem_map.1 h2
      have heo : e.o = t.o := congrArg Req.o hee
      have hmo : m.o = t.o := congrArg Req.o hmm
      have hno : HoonMap.get s.sofp t.o = none := by
        rw [← heo]; exact C.apart e he m hm (heo.trans hmo.symm)
      refine ⟨hno, ?_⟩
      rcases C.goal.ent _ h1 with ⟨_, hs⟩ | hs
      · exact hs
      · have hs' : (HoonMap.get s.sofp t.o).isSome = true := hs
        rw [hno] at hs'; cases hs'
  obtain ⟨hok', P, hunp, nN, rN, rK, _, _⟩ := mer_law (gul := A 0) T (s := hopS s first.th) X.mer hok1 ndT
    (fun x hx => hlt x (hin x hx)) (fun x hx => hnc x (hin x hx)) hTo
    (fun t ht o' c hc => by
      rcases X.blk t ht with h | ⟨h1, _⟩
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        rw [h]; omega
      · exact ⟨(C.goal.own.ent _ h1 o' c hc).2.1.symm, (C.goal.own.ent _ h1 o' c hc).1.symm⟩)
  -- a request of the two needs at a block that is no soft label names registers in no family
  have hfree : ∀ q, q ∈ about (A 0) s.g.bo first.laz whole ++ about (A 0) s.g.bo second whole →
      HoonMap.get s.sofp q.o = none → ∀ x ∈ flattenNeed q.sur.ned, NoFam s x := by
    intro q hq hp x hx
    rcases List.mem_append.1 hq with hq | hq
    · rw [about_eq] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hG.2.1 x (Or.inl hx)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact hG.2.1 x (Or.inr ⟨e, he, hp, hx⟩)
    · rw [about_eq] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hG2.1 x (Or.inl hx)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact hG2.1 x (Or.inr ⟨e, he, hp, hx⟩)
  have hTreg : ∀ t ∈ T, ∀ x ∈ t.regs, NoFam s x := by
    intro t ht x hx
    have hL : t.oldL (A 0) whole ∈ triOldW (A 0) whole T := List.mem_flatMap.2 ⟨t, ht, by simp⟩
    have hR : t.oldR (A 0) whole ∈ triOldW (A 0) whole T := List.mem_flatMap.2 ⟨t, ht, by simp⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hfree _ (X.olds.mem_iff.2 (List.mem_append_left _ hL)) (hTo t ht).1 x hx
    · exact hfree _ (X.olds.mem_iff.2 (List.mem_append_left _ hR)) (hTo t ht).1 x hx
  -- the hop block
  obtain ⟨h1, f1, k1⟩ := hG.1.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [], Termin.hop first.th⟩ (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, C.goal.th_args] at hx)
  -- the merges
  have hcd : gb.cond = (hopS s first.th).g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  have hKb : ∀ o c, HoonMap.get (hopS s first.th).soft o = some c → triK T o = [] := fun o c hc' =>
    triK_nil_of (fun t ht e => by
      have h0 := (hTo t ht).2
      have hc0 : HoonMap.get s.soft o = some c := hc'
      rw [e, hc0] at h0; cases h0)
  have hKn : ∀ y, ∀ p ∈ triK T y, ∀ x ∈ Opt.poleRegs p, NoFam (hopS s first.th) x := by
    intro y p hp x hx
    obtain ⟨t, ht, _, hpt⟩ := mem_triK.1 hp
    rcases (rK t ht p hpt x hx).2 with h | h
    · exact NoFam.of_ge hok1 h
    · exact k1.noFam (hTreg t ht x h)
  obtain ⟨h2, f2⟩ := h1.prep hok1 (sb := ⟨gb, s.soft, s.sofp⟩) rfl hcd hunp hKn hKb
  have k2 : FamKeep (hopS s first.th) ⟨gb, s.soft, s.sofp⟩ := FamKeep.same rfl (fun o c hc' => by
    rw [hunp o, hKb o c hc']
    cases HoonMap.get (unpM (hopS s first.th).g) o <;> rfl)
  have keep : ∀ x, NoFam s x → NoFam ⟨gb, s.soft, s.sofp⟩ x := fun x hx => k2.noFam (k1.noFam hx)
  have fr : FamFr s ⟨gb, s.soft, s.sofp⟩ := f1.trans f2 (Nat.le_refl _)
  -- a request of the merged need at a block that is no soft label names registers in no family
  have hnew : ∀ q ∈ about (A 0) s.g.bo nex.laz whole, HoonMap.get s.sofp q.o = none →
      ∀ x ∈ flattenNeed q.sur.ned, NoFam ⟨gb, s.soft, s.sofp⟩ x := by
    intro q hq hp x hx
    rcases List.mem_append.1 (X.news.mem_iff.1 hq) with hq | hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      rcases (rN t ht x hx).2 with h | h
      · exact k2.noFam (NoFam.of_ge hok1 h)
      · exact keep x (hTreg t ht x h)
    · exact keep x (hfree q (X.olds.mem_iff.2 (List.mem_append_right _ hq)) hp x hx)
  refine ⟨⟨h2, fun x hx => ?_, fun e he p hp r hr => ?_⟩, fr⟩
  · rcases hx with hx | ⟨e, he, hp, hx⟩
    · exact hnew ⟨s.g.bo, nex.laz.sure, A 0, whole⟩ (by rw [about_eq]; exact List.mem_cons_self ..)
        (hok.sofp_none (Nat.le_refl _)) x hx
    · exact hnew ⟨e.o, e.sure, A 0, whole⟩
        (by rw [about_eq]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)) hp x hx
  · have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ about (A 0) s.g.bo nex.laz whole := by
      rw [about_eq]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)
    have hp' : HoonMap.get s.sofp e.o = some p := hp
    rcases List.mem_append.1 (X.news.mem_iff.1 hq) with hq | hq
    · obtain ⟨t, ht, e1⟩ := List.mem_map.1 hq
      have eo : t.o = e.o := congrArg Req.o e1
      have h0 := (hTo t ht).1
      rw [eo, hp'] at h0; cases h0
    · rcases X.stay _ hq with h1' | h1'
      · obtain ⟨e', he', ee⟩ := List.mem_map.1 h1'
        have eo : e'.o = e.o := congrArg Req.o ee
        have es : e'.sure = e.sure := congrArg Req.sur ee
        obtain ⟨c, hc', hf⟩ := hG.2.2 e' he' p (by rw [eo]; exact hp') r (by rw [es]; exact hr)
        exact fr.grow p.o c r hc' hf
      · obtain ⟨e', he', ee⟩ := List.mem_map.1 h1'
        have eo : e'.o = e.o := congrArg Req.o ee
        have es : e'.sure = e.sure := congrArg Req.sur ee
        obtain ⟨c, hc', hf⟩ := hG2.2 e' he' p (by rw [eo]; exact hp') r (by rw [es]; exact hr)
        exact fr.grow p.o c r hc' hf

/-- **`+copy` for (NAMES)**: the hop block names no register; the merges put ops in front of blocks, which name
registers of the needs merged and new registers.  No block is excused (the ops go in front). -/
theorem copy_names {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hok : StOK s) (C : CopyPre s first second)
    (E : Nat → Prop) : Names s s' (fun x => x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second) E := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨gb, hc, rfl⟩ := liftS_some h
  clear h
  obtain ⟨bt, hbt, hpar⟩ := C.goal.th_blk
  obtain ⟨T, U, X⟩ := copy_mer hc hok C
  obtain ⟨hok1, hndTU, hmem⟩ := X.pre hok C
  obtain ⟨ndT, ndU, ndTU⟩ := List.nodup_append.1 hndTU
  have hin : ∀ x ∈ T.flatMap Tri.regs, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second := fun x hx =>
    (hmem x).1 (List.mem_append_left _ hx)
  have hlt : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → x < s.g.re := fun x hx =>
    hx.elim (C.goal.regs x) (C.regs x)
  have hnc : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → HoonMap.get s.g.cond x = none := fun x hx =>
    hx.elim (C.goal.ncond x) (C.ncond x)
  -- the block of a merge is no soft label and no block of a bond
  have hTo : ∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases X.blk t ht with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      obtain ⟨m, hm, hmm⟩ := List.mem_map.1 h2
      have heo : e.o = t.o := congrArg Req.o hee
      have hmo : m.o = t.o := congrArg Req.o hmm
      have hno : HoonMap.get s.sofp t.o = none := by
        rw [← heo]; exact C.apart e he m hm (heo.trans hmo.symm)
      refine ⟨hno, ?_⟩
      rcases C.goal.ent _ h1 with ⟨_, hs⟩ | hs
      · exact hs
      · have hs' : (HoonMap.get s.sofp t.o).isSome = true := hs
        rw [hno] at hs'; cases hs'
  obtain ⟨hok', P, hunp, nN, rN, rK, _, _⟩ := mer_law (gul := A 0) T (s := hopS s first.th) X.mer hok1 ndT
    (fun x hx => hlt x (hin x hx)) (fun x hx => hnc x (hin x hx)) hTo
    (fun t ht o' c hc => by
      rcases X.blk t ht with h | ⟨h1, _⟩
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        rw [h]; omega
      · exact ⟨(C.goal.own.ent _ h1 o' c hc).2.1.symm, (C.goal.own.ent _ h1 o' c hc).1.symm⟩)
  have hcd : gb.cond = (hopS s first.th).g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  intro x ep hx hr hep _ hq
  have q1 : Quiet (hopS s first.th) ep x := hq.emit hok hep _ (by
    simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs, C.goal.th_args])
  exact q1.prep hok1 (sb := ⟨gb, s.soft, s.sofp⟩) rfl hcd hunp (fun y p hp hm => by
    obtain ⟨t, ht, _, hpt⟩ := mem_triK.1 hp
    rcases (rK t ht p hpt x hm).2 with h | h
    · have h' : s.g.re ≤ x := h
      omega
    · exact hr (hin x (List.mem_flatMap.2 ⟨t, ht, h⟩)))

/-- **The ending of a case with two parts as a step of the families** (thirty-eighth run): the first part from
`s3` to `s5` toward `nexFol`, the second from `s5` to `s6` toward `nexSub` with `nexFol` riding, then `+copy`.
`hGP` is the goal of the second part in the state behind the first. -/
theorem copy_tail_fam {s3 s5 s6 s7 : GenSf TM} {lQ lazP : Lazy LS} {nexFol nexSub nex : NextL LS}
    (hQ : FamP s3 s5 lQ nexFol.laz) (hP : FamP s5 s6 lazP nexSub.laz)
    (hGP : FamHome s5 → FamFr s3 s5 → GFree s5 lazP ∧ PendFam s5 lazP)
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7)) (ok6 : StOK s6) (CP : CopyPre s6 nexSub nexFol.laz)
    (r35 : s3.g.re ≤ s5.g.re) (r56 : s5.g.re ≤ s6.g.re)
    (hreg : ∀ x ∈ lazyRegs nexFol.laz, x < s5.g.re)
    (hsp : ∀ e ∈ nexFol.laz.ents, HoonMap.get s6.sofp e.o = HoonMap.get s5.sofp e.o) :
    FamP s3 s7 lQ nex.laz := fun hG => by
  obtain ⟨g5, f5⟩ := hQ hG
  obtain ⟨g6, f6⟩ := hP ⟨g5.1, hGP g5.1 f5⟩
  have gF := FamG.fly f6 g6.1 g5.2 hreg hsp
  obtain ⟨g7, f7⟩ := copy_fam h7 ok6 CP g6 gF.2
  exact ⟨g7, (f5.trans f6 r35).trans f7 (by omega)⟩

end Formalization.SkaModel.RunSpec
