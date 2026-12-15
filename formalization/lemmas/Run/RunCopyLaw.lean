import lemmas.Run.RunNeed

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
  ent : ∀ q ∈ entries (A 0) second whole, (HoonMap.get (unpM s.g) q.o).isSome = true
  regs : ∀ r ∈ lazyRegs second, r < s.g.re
  nodup : (lazyRegs first.laz ++ lazyRegs second).Nodup
  ncond : ∀ r ∈ lazyRegs second, HoonMap.get s.g.cond r = none
  merge : MergeOK first.laz second

/-- What `+copy` hands back, from the state `s` to `s'` with `nex`. -/
structure CopyPost (s s' : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  bo_le : s.g.bo ≤ s'.g.bo
  re_le : s.g.re ≤ s'.g.re
  tags : s'.g.tags = s.g.tags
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
  ent : ∀ q ∈ entries (A 0) nex.laz whole, (HoonMap.get (unpM s'.g) q.o).isSome = true ∧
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
    ∃ f', Run w s' nex.th (riders nex.th.there ((nex.laz, v, f) :: rs)) =
      Run w s first.th (riders first.th.there ((first.laz, v, f') :: (second, v, f') :: rs))

/-- The entries of the two needs and of the riders are at old blocks. -/
theorem CopyPre.ridersE_lt {s : GenSf TM} {first : NextL LS} {second : Lazy LS} (C : CopyPre s first second)
    (hok : StOK s) {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) (v : Noun) (F : Form) :
    ∀ q ∈ ridersE ((first.laz, v, F) :: (second, v, F) :: rs), q.o < s.g.bo := by
  intro q hq
  rw [ridersE_cons, ridersE_cons] at hq
  rcases List.mem_append.1 hq with h | h
  · obtain ⟨q', hq', ho, _⟩ := entries_o h
    rw [← ho]; exact unpM_lt hok (C.goal.ent q' hq')
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q', hq', ho, _⟩ := entries_o h
      rw [← ho]; exact unpM_lt hok (C.ent q' hq')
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
  refine ⟨⟨s.g.bo, first.laz.sure, second.sure, n, K⟩ :: T, U, rfl, M, ?_, ?_, ?_, hU, ?_⟩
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
      (by simp [Opt.finRegs, Opt.jmpRegs, C.goal.th_args])
  have hP : (lazyRegs first.laz ++ lazyRegs second).Perm (T.flatMap Tri.regs ++ regsOf U) := by
    have := regsOf_perm X.olds
    rwa [regsOf_append, regsOf_about, regsOf_about, regsOf_append, regsOf_triOldW] at this
  exact ⟨hok1, hP.nodup C.nodup, fun x => by rw [← hP.mem_iff, List.mem_append]⟩

set_option maxHeartbeats 800000 in
/-- **The law of `+copy`** (Hoon line 6345), in a state with no soft call open: the run of the new code from the
new block under the merged need is the run of the old code from the target of the `next` under both needs.  The
two needs may have entries at the same blocks (`MergeOK`). -/
theorem copy_law {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) : CopyPost s s' first second nex := by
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
  obtain ⟨hok', P, hunp, nN, rN, rK, cov, hrun⟩ := mer_law T (s := hopS s first.th) X.mer hok1 ndT
    (fun x hx => hlt x (hin x hx)) (fun x hx => hnc x (hin x hx))
  have hbo : gb.bo = s.g.bo + 1 := congrArg (fun g : Gen TM => g.bo) P.rest
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  have htg : gb.tags = s.g.tags := by
    have e := congrArg (fun g : Gen TM => g.tags) P.rest; exact e
  have hre' : s.g.re ≤ gb.re := P.re_le
  have U1 : ∀ x, HoonMap.get (unpM (hopS s first.th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop first.th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have b1 : ∀ q ∈ entries (A 0) first.laz whole, q.o < s.g.bo := fun q hq => unpM_lt hok (C.goal.ent q hq)
  have b2 : ∀ q ∈ entries (A 0) second whole, q.o < s.g.bo := fun q hq => unpM_lt hok (C.ent q hq)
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
  rw [show nex = ⟨nex.laz, jmp0 s.g.bo⟩ from by rw [← X.th]]
  refine ⟨hok', rfl, by show s.g.bo ≤ gb.bo; omega, hre', htg, frm, keep, rfl, Nat.le_refl _,
    ⟨_, by show HoonMap.get (unpM gb) s.g.bo = _; rw [hunp, U1, if_pos rfl]; rfl, rfl⟩, ?_, hregs, hndN, ?_,
    fun k e hke => Or.inl (by rw [← hcd]; exact hke), ?_⟩
  · -- the entries of the need handed back
    intro q hq
    obtain ⟨e, he, heo⟩ := X.ent q hq
    refine ⟨?_, e, he, heo⟩
    have hex : (HoonMap.get (unpM s.g) q.o).isSome = true := by
      rw [← heo]; exact he.elim (C.goal.ent e) (C.ent e)
    cases hb : HoonMap.get (unpM s.g) q.o with
    | none => rw [hb] at hex; cases hex
    | some b =>
      obtain ⟨b', hb', _⟩ := keep q.o b hb
      show (HoonMap.get (unpM gb) q.o).isSome = true
      rw [hb']; rfl
  · -- none a proxy
    intro x hx
    show HoonMap.get gb.cond x = none
    rw [hcd]
    rcases (hregs x hx).2 with h | h
    · exact cond_none_of_ge hok h
    · exact hnc x h
  · -- (RUN)
    intro σ w v f rs hW hN hRA
    have hl := hok.noLabel hsf
    obtain ⟨F, hF'⟩ : ∃ F, F = mergeForm f v T := ⟨_, rfl⟩
    refine ⟨F, ?_⟩
    have hRA' : RidersApart ((first.laz, v, F) :: (second, v, F) :: rs) :=
      (ridersApart_iff ((first.laz, v, F) :: (second, v, F) :: rs)).2
        ((ridersApart_iff ((first.laz, A 0, whole) :: (second, A 0, whole) :: rs)).1 hRA)
    obtain ⟨hR1, hRt⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hR2, _⟩ := List.pairwise_cons.1 hRt
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    rw [← hop_law hsf hok first.th C.goal.th_args ⟨bt, hbt, hpar⟩ w _ hRA' (C.ridersE_lt hok hN v F) bF]
    -- the requests of the three needs at the noun, up to order
    have pO : (about v s.g.bo first.laz F ++ about v s.g.bo second F).Perm (triOldW v F T ++ U.map (reV v F)) := by
      have := X.olds.map (reV v F)
      rwa [List.map_append, List.map_append, ← about_reV, ← about_reV, triOldW_reV] at this
    have pN : (about v s.g.bo nex.laz f).Perm (T.map (Tri.new v f) ++ U.map (reV v f)) := by
      have := X.news.map (reV v f)
      rwa [List.map_append, ← about_reV, triNew_reV] at this
    have aO : (about v s.g.bo first.laz F ++ about v s.g.bo second F).Pairwise ApartR :=
      pairwise_of_nodup (by rw [regsOf_append, regsOf_about, regsOf_about]; exact C.nodup)
    have aN : (about v s.g.bo nex.laz f).Pairwise ApartR :=
      pairwise_of_nodup (by rw [regsOf_about]; exact hndN)
    -- the one form of the two needs is the form of each merge on its registers, and `f` elsewhere
    have gO : ReqEq (triOldW v F T ++ U.map (reV v F)) (triOld v f T ++ U.map (reV v f)) :=
      (triOld_glue v f F T (fun t ht x hx => by rw [hF']; exact mergeForm_in f v T ndT ht hx)).append
        (reqEq_reform v F f U (fun q hq x hx => by
          rw [hF']
          exact mergeForm_out f v T x (fun h => ndTU x h x (mem_regsOf.2 ⟨q, hq, hx⟩) rfl)))
    have eO : ReqEq (riders s.g.bo ((first.laz, v, F) :: (second, v, F) :: rs))
        ([] ++ (triOld v f T ++ (U.map (reV v f) ++ riders s.g.bo rs))) := by
      rw [riders_cons, riders_cons, ← List.append_assoc, List.nil_append, ← List.append_assoc]
      exact ((reqEq_of_perm pO aO).trans gO).append (ReqEq.refl _)
    have eN : ReqEq (riders s.g.bo ((nex.laz, v, f) :: rs))
        ([] ++ (T.map (Tri.new v f) ++ (U.map (reV v f) ++ riders s.g.bo rs))) := by
      rw [riders_cons, List.nil_append, ← List.append_assoc]
      exact (reqEq_of_perm pN aN).append (ReqEq.refl _)
    show Run w ⟨gb, s.soft, s.sofp⟩ (jmp0 s.g.bo) (riders s.g.bo ((nex.laz, v, f) :: rs)) =
      Run w (hopS s first.th) (jmp0 s.g.bo) (riders s.g.bo ((first.laz, v, F) :: (second, v, F) :: rs))
    rw [Run_reqEq (s := ⟨gb, s.soft, s.sofp⟩) hsf hl w _ eN, Run_reqEq (s := hopS s first.th) hsf hl w _ eO]
    refine hrun w s.g.bo v f [] (U.map (reV v f) ++ riders s.g.bo rs) hsf
      ⟨_, by rw [U1, if_pos rfl], rfl⟩ (fun q hq x hx => ?_)
    simp only [List.nil_append, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
      have hxU : x ∈ regsOf U := mem_regsOf.2 ⟨q0, hq0, hx⟩
      exact ⟨hlt x ((hmem x).1 (List.mem_append_right _ hxU)), fun h => ndTU x h x hxU rfl⟩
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

end Formalization.SkaModel.RunSpec
