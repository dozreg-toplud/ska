import lemmas.Run.RunNeed

/-! # The law of `+copy` (track RN1, 2026-12-10; the merging `+copy-lazy` 2026-12-13)

`+copy` (Hoon line 6345) merges a second need into the need of a `next`: a new block that hops to the target of
the `next`, with the moves of `+copy-need-make-ops` (line 6640) in front.  `+copy-lazy` (line 6353) merges the
forks and the bonds that the two needs have at the same blocks, with moves in front of those blocks
(`RunMerge.lean`).

2. `CopyPre`, `CopyPost`: what `+copy` may assume (`MergeOK`: the two needs can be merged without loss; needs
   with no entry at a common block can, `MergeOK.of_keys`) and what it hands back.
3. `copy_mer`, `copy_law`: **the law of `+copy`**: the run of the new code from the new block under the merged
   need is the run of the old code from the target under both needs.
4. `last_law`: **the last step of `%6`** (`sixLast`): `+copy`, or a hop, `+lazy-shut` (`+kern`) and `+copy`.  It
   hands back what `+copy` does (`CopyPost`).  `twin_sixLast`: the step reading `soft.gen` is that step.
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

/-- The block of a bond of a need is the block of one of its entries. -/
theorem bond_key_mem (v : Noun) : ∀ (bd : List (Nat × Lazy LS)) (e : Nat × Lazy LS), e ∈ bd →
    ∃ q ∈ aboutBonds v bd, q.o = e.1
  | [], _, h => by cases h
  | (o, l) :: rest, e, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · refine ⟨⟨o, l.sure, v⟩, ?_, by rw [h]⟩
      simp [aboutBonds, about_eq]
    · obtain ⟨q, hq, hqo⟩ := bond_key_mem v rest e h
      exact ⟨q, by simp [aboutBonds, hq], hqo⟩

/-- **Needs with no entry at a common block can be merged**, when their sure needs meet `PairOK`: the case where
`+copy-lazy` merges the sure needs only. -/
theorem MergeOK.of_keys {first second : Lazy LS}
    (keys : ∀ q ∈ entries (A 0) first, ∀ e ∈ entries (A 0) second, q.o ≠ e.o)
    (pair : PairOK first.sure.ned second.sure.ned) : MergeOK first second :=
  MergeOK.of_apart pair
    (fun e he m hm hee => by
      obtain ⟨q, hq, hqo⟩ := fork_key_mem (A 0) _ e he
      obtain ⟨q', hq', hqo'⟩ := fork_key_mem (A 0) _ m hm
      exact keys q (by simp [entries, hq]) q' (by simp [entries, hq']) (by rw [hqo, hqo', hee]))
    (fun e he m hm hee => by
      obtain ⟨q, hq, hqo⟩ := bond_key_mem (A 0) _ e he
      obtain ⟨q', hq', hqo'⟩ := bond_key_mem (A 0) _ m hm
      exact keys q (by simp [entries, hq]) q' (by simp [entries, hq']) (by rw [hqo, hqo', hee]))

theorem filter_at_cons (o : Nat) (sr : Sure LS) (v : Noun) (l : List Req) :
    ((⟨o, sr, v⟩ : Req) :: l).filter (·.o == o) = ⟨o, sr, v⟩ :: l.filter (·.o == o) :=
  filter_cons_eq ⟨o, sr, v⟩ l

/-- What `+copy` may assume of the `next` and of the second need in the state `s`: the `next` is a goal of the
state (`GoalN`), the blocks of the entries of the second need exist, its registers are below `re-gen`, none is
named twice or by the need of the `next`, none is a proxy; the two needs can be merged without loss (`MergeOK`;
`MergeOK.of_keys` when no block holds an entry of both). -/
structure CopyPre (s : GenSf TM) (first : NextL LS) (second : Lazy LS) : Prop where
  goal : GoalN s first.laz first.th
  ent : ∀ q ∈ entries (A 0) second, (HoonMap.get (unpM s.g) q.o).isSome = true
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
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) second, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block stays, with its parameters -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  /-- `then.nex` is a new block without parameters, jumped to without arguments -/
  th_args : nex.th.args = []
  th_new : s.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s'.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at blocks of entries of the two needs -/
  ent : ∀ q ∈ entries (A 0) nex.laz, (HoonMap.get (unpM s'.g) q.o).isSome = true ∧
    ∃ e, (e ∈ entries (A 0) first.laz ∨ e ∈ entries (A 0) second) ∧ e.o = q.o
  /-- its registers are new or those of the two needs, none twice, none a proxy -/
  regs : ∀ x ∈ lazyRegs nex.laz, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s'.g.cond x = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag is the tag of the block
  of an entry of the second need -/
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re ≤ k ∧ ∃ q ∈ entries (A 0) second, HoonMap.get s.g.tags q.o = some e.2)
  /-- (RUN): the new code from the new block under the need handed back, against the old code from the target
  of the `next` under both needs -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List (Lazy LS × Noun)),
    WOld w s (first.laz :: second :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
    RidersApart ((first.laz, A 0) :: (second, A 0) :: rs) →
    Run w s' nex.th (riders nex.th.there ((nex.laz, v) :: rs)) =
      Run w s first.th (riders first.th.there ((first.laz, v) :: (second, v) :: rs))

/-- The entries of the two needs and of the riders are at old blocks. -/
theorem CopyPre.ridersE_lt {s : GenSf TM} {first : NextL LS} {second : Lazy LS} (C : CopyPre s first second)
    (hok : StOK s) {rs : List (Lazy LS × Noun)} (hN : NeedsOK s (rs.map (·.1))) (v : Noun) :
    ∀ q ∈ ridersE ((first.laz, v) :: (second, v) :: rs), q.o < s.g.bo := by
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
  blk : ∀ t ∈ T, t.o = s.g.bo ∨ (t.oldL (A 0) ∈ entries (A 0) first.laz ∧ t.oldR (A 0) ∈ entries (A 0) second)
  olds : (about (A 0) s.g.bo first.laz ++ about (A 0) s.g.bo second).Perm (triOld (A 0) T ++ U)
  news : (about (A 0) s.g.bo nex.laz).Perm (T.map (Tri.new (A 0)) ++ U)
  stay : ∀ q ∈ U, q ∈ entries (A 0) first.laz ∨ q ∈ entries (A 0) second
  ent : ∀ q ∈ entries (A 0) nex.laz, ∃ e, (e ∈ entries (A 0) first.laz ∨ e ∈ entries (A 0) second) ∧ e.o = q.o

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
    exact ((List.perm_middle (a := (⟨s.g.bo, second.sure, A 0⟩ : Req)) (l₁ := entries (A 0) first.laz)
      (l₂ := entries (A 0) second)).trans (pO.cons _)).cons _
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
    rwa [regsOf_append, regsOf_about, regsOf_about, regsOf_append, regsOf_triOld] at this
  exact ⟨hok1, hP.nodup C.nodup, fun x => by rw [← hP.mem_iff, List.mem_append]⟩

set_option maxHeartbeats 800000 in
/-- **The law of `+copy`** (Hoon line 6345), in a state with no soft call open: the run of the new code from the
new block under the merged need is the run of the old code from the target of the `next` under both needs.  The
two needs may have entries at the same blocks (`MergeOK`). -/
theorem copy_law {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) : CopyPost s s' first second nex := by
  obtain ⟨gb, sf'⟩ := s'
  obtain ⟨hsoft, hc⟩ := liftS_soft h
  simp only at hsoft hc
  subst hsoft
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
  have b1 : ∀ q ∈ entries (A 0) first.laz, q.o < s.g.bo := fun q hq => unpM_lt hok (C.goal.ent q hq)
  have b2 : ∀ q ∈ entries (A 0) second, q.o < s.g.bo := fun q hq => unpM_lt hok (C.ent q hq)
  have frm : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) second, q.o ≠ x) →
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
    intro σ w v rs hW hN hRA
    have hRA' : RidersApart ((first.laz, v) :: (second, v) :: rs) :=
      (ridersApart_iff ((first.laz, v) :: (second, v) :: rs)).2
        ((ridersApart_iff ((first.laz, A 0) :: (second, A 0) :: rs)).1 hRA)
    obtain ⟨hR1, hRt⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hR2, _⟩ := List.pairwise_cons.1 hRt
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    rw [← hop_law hsf hok first.th C.goal.th_args ⟨bt, hbt, hpar⟩ w _ hRA' (C.ridersE_lt hok hN v) bF]
    -- the requests of the three needs at the noun, up to order
    have pO : (about v s.g.bo first.laz ++ about v s.g.bo second).Perm (triOld v T ++ U.map (reV v)) := by
      have := X.olds.map (reV v)
      rwa [List.map_append, List.map_append, ← about_reV, ← about_reV, triOld_reV] at this
    have pN : (about v s.g.bo nex.laz).Perm (T.map (Tri.new v) ++ U.map (reV v)) := by
      have := X.news.map (reV v)
      rwa [List.map_append, ← about_reV, triNew_reV] at this
    have aO : (about v s.g.bo first.laz ++ about v s.g.bo second).Pairwise ApartR :=
      pairwise_of_nodup (by rw [regsOf_append, regsOf_about, regsOf_about]; exact C.nodup)
    have aN : (about v s.g.bo nex.laz).Pairwise ApartR :=
      pairwise_of_nodup (by rw [regsOf_about]; exact hndN)
    have eO : ReqEq (riders s.g.bo ((first.laz, v) :: (second, v) :: rs))
        ([] ++ (triOld v T ++ (U.map (reV v) ++ riders s.g.bo rs))) := by
      rw [riders_cons, riders_cons, ← List.append_assoc, List.nil_append, ← List.append_assoc]
      exact (reqEq_of_perm pO aO).append (ReqEq.refl _)
    have eN : ReqEq (riders s.g.bo ((nex.laz, v) :: rs))
        ([] ++ (T.map (Tri.new v) ++ (U.map (reV v) ++ riders s.g.bo rs))) := by
      rw [riders_cons, List.nil_append, ← List.append_assoc]
      exact (reqEq_of_perm pN aN).append (ReqEq.refl _)
    show Run w ⟨gb, s.soft, s.sofp⟩ (jmp0 s.g.bo) (riders s.g.bo ((nex.laz, v) :: rs)) =
      Run w (hopS s first.th) (jmp0 s.g.bo) (riders s.g.bo ((first.laz, v) :: (second, v) :: rs))
    rw [Run_reqEq (s := ⟨gb, s.soft, s.sofp⟩) hsf w _ eN, Run_reqEq (s := hopS s first.th) hsf w _ eO]
    refine hrun w s.g.bo v [] (U.map (reV v) ++ riders s.g.bo rs) hsf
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

/-! ## 4. The last step of the case `%6`: `+copy`, or a hop, `+lazy-shut` and `+copy` -/

theorem isSoft_noSoft {s : GenSf TM} (h : softFree s = true) : s.isSoft = noSoft := by
  funext o; simp [GenSf.isSoft, noSoft, get_soft_of_softFree h o]

/-- A test of `soft.gen` between two steps that are steps of `CM`. -/
theorem Twin.ite_soft {α : Type} (c : (Nat → Bool) → Bool) {X Y : CMS TM α} {X0 Y0 : CM TM α} (hX : Twin X X0)
    (hY : Twin Y Y0) : Twin (Comp.withSoft fun sf => if c sf then X else Y) (if c noSoft then X0 else Y0) := by
  intro s a s' h hsf
  have h' : (if c s.isSoft = true then X else Y) s = some (a, s') := h
  by_cases hc : c s.isSoft = true
  · rw [if_pos hc] at h'
    obtain ⟨hs, e, e0⟩ := hX s a s' h' hsf
    rw [isSoft_noSoft hs] at hc
    exact ⟨hs, e, by rw [if_pos hc]; exact e0⟩
  · rw [if_neg hc] at h'
    obtain ⟨hs, e, e0⟩ := hY s a s' h' hsf
    rw [isSoft_noSoft hs] at hc
    exact ⟨hs, e, by rw [if_neg hc]; exact e0⟩

/-- A step that is a step of `CM`, as a lifted step, when no soft call is open after it. -/
theorem Twin.toLift {α : Type} {f : CMS TM α} {f0 : CM TM α} (h : Twin f f0) {s s' : GenSf TM} {a : α}
    (hf : f s = some (a, s')) (hsf : softFree s' = true) : softFree s = true ∧ liftS f0 s = some (a, s') := by
  obtain ⟨h1, h2, h3⟩ := h s a s' hf hsf
  refine ⟨h1, ?_⟩
  show (f0 s.g).map (fun p => (p.1, (⟨p.2, s.soft, s.sofp⟩ : GenSf TM))) = some (a, s')
  rw [h3, ← h2]; rfl

/-- `+lazy-shut` reading `soft.gen`. -/
theorem twin_lazyShut (o : Nat) (laz : Lazy LS) : Twin (lazyShutS o laz) (lazyShut o laz) :=
  Twin.ite_soft (fun sf => !(lazyBig (softLess sf laz))) (Twin.pure laz)
    (Twin.bind (twin_kern o laz) (fun _ => Twin.pure _))

/-- **The last step of the case `%6`** (Hoon lines 4280 to 4285): `+copy` of the need of the branches into the
`next` of the test, or, when that need is big, a hop block, `+lazy-shut` at it, and `+copy` of what is left. -/
def sixLast (first : NextL LS) (lazy : Lazy LS) : CM TM (NextL LS) :=
  if !(lazyBig (softLess noSoft lazy)) then copyL first lazy else do
    let o ← emit ⟨[], [], Termin.hop first.th⟩
    let lazy ← lazyShut o lazy
    copyL ⟨first.laz, jmp0 o⟩ lazy

/-- The same, reading `soft.gen`. -/
def sixLastS (first : NextL LS) (lazy : Lazy LS) : CMS TM (NextL LS) :=
  Comp.withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL first lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop first.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨first.laz, jmp0 o⟩ lazy)

theorem twin_sixLast (first : NextL LS) (lazy : Lazy LS) : Twin (sixLastS first lazy) (sixLast first lazy) :=
  Twin.ite_soft (fun sf => !(lazyBig (softLess sf lazy))) (Twin.lift _)
    (Twin.bind (Twin.lift _) fun o => Twin.bind (twin_lazyShut o lazy) fun _ => Twin.lift _)

theorem pairOK_this (l : Need) (r : Nat) : PairOK l (Need.this r) := by cases l <;> simp [PairOK]

theorem pairOK_none (l : Need) : PairOK l Need.none := by cases l <;> simp [PairOK]

theorem mem_regs_this {x r : Nat} (h : x ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS))) : x = r := by
  rw [lazyRegs_ofSure] at h
  simpa [flattenNeed] using h

set_option maxHeartbeats 800000 in
/-- **The steps of the last step of `%6`**: `+copy`, or the hop block, `+kern` at it (the two are `+kerf` of the
need of the branches at the `then` of the test) and `+copy` of the one register that is left. -/
theorem last_steps {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (sixLast first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) :
    liftS (copyL first second) s = some (nex, s') ∨
    ∃ r gb1, kern s.g.bo second (hopS s first.th).g = some (r, gb1) ∧
      KerfPost s ⟨gb1, s.soft, s.sofp⟩ second first.th s.g.bo r ∧
      CopyPre ⟨gb1, s.soft, s.sofp⟩ ⟨first.laz, jmp0 s.g.bo⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) ∧
      liftS (copyL ⟨first.laz, jmp0 s.g.bo⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩)) ⟨gb1, s.soft, s.sofp⟩ =
        some (nex, s') := by
  unfold sixLast at h
  by_cases hbig : (!(lazyBig (softLess noSoft second))) = true
  · rw [if_pos hbig] at h; exact Or.inl h
  rw [if_neg hbig, liftS_bind] at h
  -- the steps: the hop block, `+kern` at it, `+copy`
  obtain ⟨o, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  rw [liftS_bind] at h
  obtain ⟨laz2, s2, hsh, h⟩ := bind_some h
  unfold lazyShut at hsh
  rw [if_neg hbig, liftS_bind] at hsh
  obtain ⟨r, s2', hk, hsh⟩ := bind_some hsh
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
  obtain ⟨rfl, rfl⟩ := hsh
  obtain ⟨gb1, hk0, rfl⟩ := liftS_some hk
  have hnd := List.nodup_append.1 C.nodup
  -- the hop block and `+kern` at it are `+kerf` of the `next` of the second need at the target
  have KF := kerf_steps hk0 hsf hok ⟨C.goal.th_args, C.goal.th_blk, C.ent, C.regs, hnd.2.1, C.ncond⟩
  have hr : r = s.g.re := KF.r_eq
  have hre1 : s.g.re < gb1.re := KF.re_lt
  have hbo1 : gb1.bo = s.g.bo + 1 := KF.bo
  have keep1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → (HoonMap.get (unpM gb1) x).isSome = true :=
    fun x hx => by
      cases hb : HoonMap.get (unpM s.g) x with
      | none => rw [hb] at hx; cases hx
      | some b =>
        obtain ⟨K, hK⟩ := KF.keep x b hb
        show (HoonMap.get (unpM (⟨gb1, s.soft, s.sofp⟩ : GenSf TM).g) x).isSome = true
        rw [hK]; rfl
  have nc1 : ∀ x, x < s.g.re → HoonMap.get s.g.cond x = none → HoonMap.get gb1.cond x = none := fun x hx hn => by
    cases e : HoonMap.get gb1.cond x with
    | none => rfl
    | some c =>
      rcases KF.cond x c e with h | h
      · rw [hn] at h; cases h
      · have h1 := h.1
        omega
  have noent2 : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have C2 : CopyPre ⟨gb1, s.soft, s.sofp⟩ ⟨first.laz, jmp0 s.g.bo⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) := by
    refine ⟨⟨rfl, KF.blk, fun q hq => keep1 _ (C.goal.ent q hq),
      fun x hx => by have := C.goal.regs x hx; show x < gb1.re; omega, hnd.1,
      fun x hx => nc1 x (C.goal.regs x hx) (C.goal.ncond x hx)⟩, fun q hq => (noent2 q hq).elim, ?_, ?_, ?_,
      MergeOK.of_keys (fun q _ e he => (noent2 e he).elim) (pairOK_this _ _)⟩
    · intro x hx
      have := mem_regs_this hx
      show x < gb1.re; omega
    · refine List.nodup_append.2 ⟨hnd.1, by rw [lazyRegs_ofSure]; simp [flattenNeed], fun a ha b hb e => ?_⟩
      have := mem_regs_this hb
      have := C.goal.regs a ha; omega
    · intro x hx
      rw [mem_regs_this hx]; exact KF.ncond
  exact Or.inr ⟨r, gb1, hk0, KF, C2, h⟩

set_option maxHeartbeats 800000 in
/-- **The law of the last step of `%6`**: what `+copy` hands back (`CopyPost`), on both branches of the size
test.  In the branch of `+lazy-shut` the need of the branches is met from one register by `+kern` at the hop
block, and the register rides in its place. -/
theorem last_law {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (sixLast first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) : CopyPost s s' first second nex := by
  rcases last_steps h hsf hok C with h | ⟨r, gb1, hk0, KF, C2, h⟩
  · exact copy_law h hsf hok C
  have hnd := List.nodup_append.1 C.nodup
  have hr : r = s.g.re := KF.r_eq
  have hre1 : s.g.re < gb1.re := KF.re_lt
  have hbo1 : gb1.bo = s.g.bo + 1 := KF.bo
  have keep1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → (HoonMap.get (unpM gb1) x).isSome = true :=
    fun x hx => by
      cases hb : HoonMap.get (unpM s.g) x with
      | none => rw [hb] at hx; cases hx
      | some b =>
        obtain ⟨K, hK⟩ := KF.keep x b hb
        show (HoonMap.get (unpM (⟨gb1, s.soft, s.sofp⟩ : GenSf TM).g) x).isSome = true
        rw [hK]; rfl
  have noent2 : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have L := copy_law h hsf KF.ok C2
  have hbo' : gb1.bo ≤ s'.g.bo := L.bo_le
  have hre' : gb1.re ≤ s'.g.re := L.re_le
  have hth : gb1.bo ≤ nex.th.there := L.th_new
  refine ⟨L.ok, L.soft, by omega, by omega, L.tags.trans KF.tags, ?_, ?_, L.th_args, by omega, L.th_blk, ?_, ?_,
    L.nodup, L.ncond, ?_, ?_⟩
  · -- frame
    intro x hx hno
    rw [L.frame x (by show x < gb1.bo; omega) (fun q hq => (noent2 q hq).elim)]
    exact KF.frame x hx hno
  · -- every old block stays
    intro x b hb
    obtain ⟨K, hK⟩ := KF.keep x b hb
    obtain ⟨b', hb', hp'⟩ := L.keep x _ hK
    exact ⟨b', hb', hp'⟩
  · -- the entries
    intro q hq
    obtain ⟨hex, e, he, heo⟩ := L.ent q hq
    rcases he with he | he
    · exact ⟨hex, e, Or.inl he, heo⟩
    · exact (noent2 e he).elim
  · -- the registers
    intro x hx
    obtain ⟨hlt, h⟩ := L.regs x hx
    refine ⟨hlt, ?_⟩
    rcases h with h | h | h
    · have h' : gb1.re ≤ x := h
      exact Or.inl (by omega)
    · exact Or.inr (Or.inl h)
    · have := mem_regs_this h
      exact Or.inl (by omega)
  · -- the proxies
    intro k e hke
    rcases L.cond k e hke with h | ⟨_, q, hq, _⟩
    · rcases KF.cond k e h with h' | ⟨hlt, q, hq, htag⟩
      · exact Or.inl h'
      · exact Or.inr ⟨Nat.le_of_lt hlt, q, hq, htag⟩
    · exact (noent2 q hq).elim
  · -- (RUN): `+copy` of `[%this r]`, the two needs in the other order, `+kerf`
    intro σ w v rs hW hN hRA
    obtain ⟨hR1, hRt⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hR2, hRr⟩ := List.pairwise_cons.1 hRt
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s.g.re := fun l hl => (hN l hl).1
    -- the world and the riders in the state after `+kerf`
    have hW2 : WOld w ⟨gb1, s.soft, s.sofp⟩ (first.laz :: ofSure ⟨Need.this r, HoonSet.empty⟩ :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; show k < gb1.re; omega, fun q hq => ?_⟩
      obtain ⟨hqo, hqr⟩ := hW.frames q hq
      refine ⟨by show q.o < gb1.bo; omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hqr x hx
      refine ⟨by show x < gb1.re; omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; exact hxl first.laz (by simp)
      · rw [hl]; intro hm
        have := mem_regs_this hm; omega
      · exact hxl l (by simp [hl])
    have hN2 : NeedsOK ⟨gb1, s.soft, s.sofp⟩ (rs.map (·.1)) := fun l hl =>
      ⟨fun x hx => by have := rlt l hl x hx; show x < gb1.re; omega, fun q hq => keep1 _ ((hN l hl).2 q hq)⟩
    have hRA2 : RidersApart ((first.laz, A 0) :: (ofSure ⟨Need.this r, HoonSet.empty⟩, A 0) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            have := mem_regs_this hx'
            have := C.goal.regs x hx; omega
          · exact hR1 a (List.mem_cons_of_mem _ ha) x hx hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have := mem_regs_this hx
          have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRr⟩⟩
    -- the world and the riders of `+kerf`: the first need rides
    have hWk : WOld w s (second :: ((first.laz, v) :: rs).map (·.1)) := by
      refine ⟨hW.store, fun q hq => ?_⟩
      obtain ⟨hqo, hqr⟩ := hW.frames q hq
      refine ⟨hqo, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hqr x hx
      refine ⟨hx0, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; exact hxl second (by simp)
      · rw [hl]; exact hxl first.laz (by simp)
      · exact hxl l (by simp [hl])
    have hNk : NeedsOK s (((first.laz, v) :: rs).map (·.1)) := by
      intro l hl
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]; exact ⟨C.goal.regs, C.goal.ent⟩
      · exact hN l hl
    have hRAk : RidersApart ((second, A 0) :: (first.laz, v) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'; exact hR1 (second, A 0) (by simp) x hx' hx
          · exact hR2 a ha x hx hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => hR1 a (List.mem_cons_of_mem _ ha) x hx hx', hRr⟩⟩
    rw [L.run w v rs hW2 hN2 hRA2]
    show Run w ⟨gb1, s.soft, s.sofp⟩ (jmp0 s.g.bo)
        (riders s.g.bo ((first.laz, v) :: (ofSure ⟨Need.this r, HoonSet.empty⟩, v) :: rs)) =
      Run w s first.th (riders first.th.there ((first.laz, v) :: (second, v) :: rs))
    rw [Run_reqEq (s := ⟨gb1, s.soft, s.sofp⟩) hsf w _ (riders_swap s.g.bo first.laz v
        (ofSure ⟨Need.this r, HoonSet.empty⟩) v rs (fun x hx hx' => by
          have := mem_regs_this hx'
          have := C.goal.regs x hx; omega)),
      Run_reqEq hsf w _ (riders_swap first.th.there first.laz v second v rs
        (fun x hx hx' => hnd.2.2 x hx x hx' rfl))]
    exact KF.run w v ((first.laz, v) :: rs) hWk hNk hRAk

end Formalization.SkaModel.RunSpec
