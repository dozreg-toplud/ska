import lemmas.Run.RunCopyLaw

/-! # (RUN) for `[%6 p q r]` toward a goal without a need (track RN1, 2026-12-10)

The case `[%6 *]` of `$` of `+run` (Hoon lines 4256 to 4285 for a goal `%done` or `%pick`), `mono` `|`
(`runLCS2`) and `mono` `&` (`runLCHR`), on both branches of the size test of line 4280.

**`six_main`**: `Post` and `RunEq` of `[%6 p q r]` from `RunLawG` of the runs of `p`, `q` and `r` (the three
calls of `$`), given the static part of the state at the calls of `q` and `p` (`StatPre`: the law of `$` assumes
it, `RunLaw.lean`).  `six_flat`, `six_flat_H` of `RunSixS.lean` supply that from the static law of the three
runs.  **`six_flat_soft`**, **`six_flat_soft_H`**: the case closes no soft call.

**`six_tail`**: the part of the case after its two branches, proved once for every goal; the case under
`[%next ..]` (`RunSixNext.lean`) reads it too.

The steps, with the Hoon lines:
* 4261, 4263: `nex-1`, `nex-0` from `$` on `r` and on `q` toward the goal itself.
* 4271 to 4275: the blocks `yes` and `nuh`, empty hops to `then.nex-0` and `then.nex-1`; the need
  `[*sure [[yes laz.nex-0] [nuh laz.nex-1]]~ ~]`.
* 4278, 4279: `+past-fork`; `$` on `p` toward `[%pick yes nuh]`.  The need of the branches rides on that run.
* 4280 to 4285: the last step (`sixLast` of `RunCopyLaw.lean`): `(copy nex-cond lazy)`, or, when the need of the
  branches is big, a hop block, `+lazy-shut` at it (`+kern`) and `+copy` of the register that is left.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## The state between the branches and the test -/

/-- The state after the blocks `yes` and `nuh` and their tags (lines 4271 to 4274). -/
def sixMid (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) : GenSf TM :=
  tagS (tagS (emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) s.g.bo region) (s.g.bo + 1) region

theorem sixMid_get (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (o : Nat) :
    HoonMap.get (unpM (sixMid s j0 j1 region).g) o =
      if o = s.g.bo + 1 then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop j1⟩)
      else if o = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop j0⟩)
      else HoonMap.get (unpM s.g) o := by
  show HoonMap.get (unpM (emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩).g) o = _
  rw [get_unpM_emitS, get_unpM_emitS]
  rfl

theorem sixMid_ok {s : GenSf TM} (h : StOK s) (j0 j1 : Jmp) (region : List Nat) (h0 : j0.there < s.g.bo)
    (h1 : j1.there < s.g.bo) (a0 : j0.args = []) (a1 : j1.args = []) : StOK (sixMid s j0 j1 region) := by
  have a := StOK_emit h ⟨[], [], Termin.hop j0⟩ (by simp [finTargets]; exact h0) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, a0])
  have b := StOK_emit a ⟨[], [], Termin.hop j1⟩
    (by simp [finTargets]; show j1.there < s.g.bo + 1; omega) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, a1])
  exact ⟨b.nodrop, b.lab, b.acyc, b.defs, b.cond, b.uses⟩

theorem sixMid_tags (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (o : Nat) :
    HoonMap.get (sixMid s j0 j1 region).g.tags o =
      if o = s.g.bo + 1 then some region else if o = s.g.bo then some region else HoonMap.get s.g.tags o := by
  show HoonMap.get (HoonMap.put (HoonMap.put s.g.tags s.g.bo region) (s.g.bo + 1) region) o = _
  rw [HoonMap.get_put, HoonMap.get_put]

/-- The blocks `yes` and `nuh` are a goal `%pick` of the state `sixMid`. -/
theorem sixMid_goal (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) :
    GoalOK (sixMid s j0 j1 region) (CGoalL.pick (jmp0 s.g.bo) (jmp0 (s.g.bo + 1)) : CGoalL LS) :=
  ⟨rfl, rfl,
    ⟨_, by show HoonMap.get (unpM (sixMid s j0 j1 region).g) s.g.bo = _
           rw [sixMid_get, if_neg (by omega), if_pos rfl], rfl⟩,
    ⟨_, by show HoonMap.get (unpM (sixMid s j0 j1 region).g) (s.g.bo + 1) = _
           rw [sixMid_get, if_pos rfl], rfl⟩⟩

/-! ## The steps of the model -/

/-- The steps between the branches and the test (lines 4271 to 4274), as the model takes them. -/
def MidSteps (j0 j1 : Jmp) (region : List Nat) (s2 s5 : GenSf TM) (yes nuh : Nat) : Prop :=
  ∃ s3 s4 s4a, liftS (emit ⟨[], [], Termin.hop j0⟩) s2 = some (yes, s3) ∧
    liftS (emit ⟨[], [], Termin.hop j1⟩) s3 = some (nuh, s4) ∧
    liftS (setTag yes region) s4 = some ((), s4a) ∧ liftS (setTag nuh region) s4a = some ((), s5)

theorem MidSteps.soft {j0 j1 : Jmp} {region : List Nat} {s2 s5 : GenSf TM} {yes nuh : Nat}
    (h : MidSteps j0 j1 region s2 s5 yes nuh) : s5.soft = s2.soft := by
  obtain ⟨s3, s4, s4a, e1, e2, e3, e4⟩ := h
  rw [(liftS_soft e4).1, (liftS_soft e3).1, (liftS_soft e2).1, (liftS_soft e1).1]

/-- In a state that emits code they give `sixMid`. -/
theorem MidSteps.eval {j0 j1 : Jmp} {region : List Nat} {s2 s5 : GenSf TM} {yes nuh : Nat}
    (h : MidSteps j0 j1 region s2 s5 yes nuh) (hd : s2.g.drop = false) :
    yes = s2.g.bo ∧ nuh = s2.g.bo + 1 ∧ s5 = sixMid s2 j0 j1 region := by
  obtain ⟨s3, s4, s4a, e1, e2, e3, e4⟩ := h
  rw [emit_eq s2 _ hd] at e1
  cases e1
  rw [emit_eq (emitS s2 ⟨[], [], Termin.hop j0⟩) _ hd] at e2
  cases e2
  rw [setTag_eq (emitS (emitS s2 ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) _ _ hd] at e3
  cases e3
  rw [setTag_eq (tagS (emitS (emitS s2 ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) _ _) _ _ hd] at e4
  cases e4
  exact ⟨rfl, rfl, rfl⟩

/-- The steps of the case before the size test: the two branches, the blocks `yes` and `nuh`, the need of the
branches after `+past-fork`, the test. -/
structure SixSteps (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) (nex1 : NextL LS) (s1 : GenSf TM) (nex0 : NextL LS)
    (s2 s5 : GenSf TM) (yes nuh : Nat) (lazy : Lazy LS) (nexCond : NextL LS) (s6 : GenSf TM) : Prop where
  h1 : rr goal region s0 = some (nex1, s1)
  h0 : rq goal region s1 = some (nex0, s2)
  hmid : MidSteps nex0.th nex1.th region s2 s5 yes nuh
  ha0 : nex0.th.args = []
  ha1 : nex1.th.args = []
  hl : pastFork cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p = some lazy
  hc : rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s5 = some (nexCond, s6)

/-- The steps close no soft call when the three calls close none. -/
theorem SixSteps.soft {cod : Bell → Option Bool} {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)} {p : Nomm}
    {goal : CGoalL LS} {region : List Nat} {s0 : GenSf TM} {nex1 : NextL LS} {s1 : GenSf TM} {nex0 : NextL LS}
    {s2 s5 : GenSf TM} {yes nuh : Nat} {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps cod rp rq rr p goal region s0 nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6)
    (hp : softFree s6 = true → softFree s5 = true) (hq : softFree s2 = true → softFree s1 = true)
    (hr : softFree s1 = true → softFree s0 = true) : softFree s6 = true → softFree s0 = true :=
  fun h => hr (hq (by rw [← softFree_congr st.hmid.soft]; exact hp h))

/-- The case `[%6 p q r]` of the model under a goal without a need, step by step. -/
theorem six_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6,
      SixSteps env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) p goal region s0 nex1 s1
      nex0 s2 s5 yes nuh lazy nexCond s6 ∧ sixLastS nexCond lazy s6 = some (nex, s7) := by
  cases goal
  case next laz th => cases hflat
  all_goals
    simp only [runLCS2] at h
    obtain ⟨nex1, s1, h1, h⟩ := bind_some h
    obtain ⟨nex0, s2, h0, h⟩ := bind_some h
    obtain ⟨yes, s3, hy, h⟩ := bind_some h
    obtain ⟨nuh, s4, hn, h⟩ := bind_some h
    obtain ⟨u1, s4a, ht1, h⟩ := bind_some h
    obtain ⟨u2, s5, ht2, h⟩ := bind_some h
    by_cases ha0 : nex0.th.args ≠ []
    · rw [if_pos ha0] at h; cases h
    rw [if_neg ha0] at h
    by_cases ha1 : nex1.th.args ≠ []
    · rw [if_pos ha1] at h; cases h
    rw [if_neg ha1] at h
    obtain ⟨lazy, s5', hl, h⟩ := bind_some h
    obtain ⟨hl', e5⟩ := liftO_eq _ _ _ _ hl
    rw [e5] at h
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    refine ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hl', hc⟩, h⟩

/-! ## What the hypotheses give, in the form the proof reads -/

/-- The blocks of the requests of the fork of the branches. -/
theorem BranchFork.blocks {e : ForkE LS} {yes nuh : Nat} {l0 l1 : Lazy LS} (B : BranchFork e yes nuh l0 l1)
    (v : Noun) (q : Req) (hq : q ∈ aboutForks v [e]) :
    q.o = yes ∨ q.o = nuh ∨ q ∈ entries v l0 ∨ q ∈ entries v l1 := by
  rcases B.mem v q hq with h | h | h
  · rcases h.2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [about_eq, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [about_eq, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The registers of the need of the branches are those of the two needs. -/
theorem BranchFork.regs {e : ForkE LS} {yes nuh : Nat} {l0 l1 : Lazy LS} (B : BranchFork e yes nuh l0 l1)
    (x : Nat) (hx : x ∈ lazyRegs (Lazy.mk Sure.bunt [e] [])) : x ∈ lazyRegs l0 ∨ x ∈ lazyRegs l1 := by
  rw [mem_lazyRegs] at hx
  rcases hx with hx | ⟨q, hq, hx⟩
  · simp [Lazy.sure, Sure.bunt, flattenNeed] at hx
  · have hq' : q ∈ aboutForks (A 0) [e] := by
      simpa [entries, Lazy.fork, Lazy.bond, aboutBonds] using hq
    rcases B.mem (A 0) q hq' with h | h | h
    · rw [h.1] at hx; simp [Sure.bunt, flattenNeed] at hx
    · rw [about_eq, List.mem_cons] at h
      rcases h with h | h
      · rw [h] at hx; exact Or.inl (mem_lazyRegs.2 (Or.inl hx))
      · exact Or.inl (mem_lazyRegs.2 (Or.inr ⟨q, h, hx⟩))
    · rw [about_eq, List.mem_cons] at h
      rcases h with h | h
      · rw [h] at hx; exact Or.inr (mem_lazyRegs.2 (Or.inl hx))
      · exact Or.inr (mem_lazyRegs.2 (Or.inr ⟨q, h, hx⟩))

/-- The registers of a request of the fork of the branches are those of the two needs. -/
theorem BranchFork.req_regs {e : ForkE LS} {yes nuh : Nat} {l0 l1 : Lazy LS} (B : BranchFork e yes nuh l0 l1)
    (v : Noun) (q : Req) (hq : q ∈ aboutForks v [e]) (x : Nat) (hx : x ∈ flattenNeed q.sur.ned) :
    x ∈ lazyRegs l0 ∨ x ∈ lazyRegs l1 := by
  have hq' : q ∈ entries v (Lazy.mk Sure.bunt [e] []) := by
    simpa [entries, Lazy.fork, Lazy.bond, aboutBonds] using hq
  obtain ⟨q', hq'', _, hs⟩ := entries_o hq'
  exact B.regs x (mem_lazyRegs.2 (Or.inr ⟨q', hq'', by rw [hs]; exact hx⟩))

theorem BranchFork.regs_all {e : ForkE LS} {yes nuh : Nat} {l0 l1 : Lazy LS} (B : BranchFork e yes nuh l0 l1) :
    lazyRegs (Lazy.mk Sure.bunt [e] []) = lazyRegs l0 ++ lazyRegs l1 := by
  rw [lazyRegs_eq]
  show flattenNeed (Sure.bunt : Sure LS).ned ++ (regsOf (aboutForks (A 0) [e]) ++ regsOf (aboutBonds (A 0) [])) = _
  rw [B.regs_eq]
  simp [Sure.bunt, flattenNeed, aboutBonds, regsOf]

/-- `Fits` of a `%6` gives `Fits` of its three parts: the annotation of the `%6` holds those of the parts, on
the same subjects (through `%memo` and through a `%6` that `+know` folded). -/
theorem annot_six {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q r : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n6 p q r →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) ∧ (∃ d, Annot libT code P d r) := by
  induction h with
  | n6 hb hc hd => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩, ⟨_, hd⟩⟩
  | memo _ _ ih => exact ih
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | _ => intro e; cases e

/-! ## The two branches and the rest of the case

After its two branches, the case goes on in the same way under every goal: the blocks `yes` and `nuh`, the need of
the branches after `+past-fork`, the test toward `[%pick yes nuh]`, `+copy`.  `six_tail` is that part, once, for
the goals without a need (lines 4271 to 4283) and for the goal `%next` (`+sect`, lines 4263 to 4283). -/

/-- What the two branches hand to the rest of the case: the state `s2` after both, from the state `s0` the case
began in, and their two `next`s.  Their targets are blocks without parameters; their entries are at blocks made
since `s0` and their registers were made since `s0`; no register is in both needs, none twice in one, none is a
proxy; no entry of one need is at the target of the other. -/
structure Branches (s0 s2 : GenSf TM) (nex0 nex1 : NextL LS) : Prop where
  ok : StOK s2
  bo_le : s0.g.bo ≤ s2.g.bo
  re_le : s0.g.re ≤ s2.g.re
  keep : ∀ o, (HoonMap.get (unpM s0.g) o).isSome = true → (HoonMap.get (unpM s2.g) o).isSome = true
  a0 : nex0.th.args = []
  a1 : nex1.th.args = []
  b0 : ∃ b, HoonMap.get (unpM s2.g) nex0.th.there = some b ∧ b.par = []
  b1 : ∃ b, HoonMap.get (unpM s2.g) nex1.th.there = some b ∧ b.par = []
  e0 : ∀ q ∈ entries (A 0) nex0.laz, s0.g.bo ≤ q.o ∧ (HoonMap.get (unpM s2.g) q.o).isSome = true
  e1 : ∀ q ∈ entries (A 0) nex1.laz, s0.g.bo ≤ q.o ∧ (HoonMap.get (unpM s2.g) q.o).isSome = true
  x01 : ∀ q ∈ entries (A 0) nex1.laz, q.o ≠ nex0.th.there
  x10 : ∀ q ∈ entries (A 0) nex0.laz, q.o ≠ nex1.th.there
  r0 : ∀ x ∈ lazyRegs nex0.laz, s0.g.re ≤ x ∧ x < s2.g.re
  r1 : ∀ x ∈ lazyRegs nex1.laz, s0.g.re ≤ x ∧ x < s2.g.re
  nd0 : (lazyRegs nex0.laz).Nodup
  nd1 : (lazyRegs nex1.laz).Nodup
  apart : ∀ x ∈ lazyRegs nex0.laz, x ∉ lazyRegs nex1.laz
  nc0 : ∀ x ∈ lazyRegs nex0.laz, HoonMap.get s2.g.cond x = none
  nc1 : ∀ x ∈ lazyRegs nex1.laz, HoonMap.get s2.g.cond x = none
  tg0 : ∀ q ∈ entries (A 0) nex0.laz, (HoonMap.get s2.g.tags q.o).isSome = true
  tg1 : ∀ q ∈ entries (A 0) nex1.laz, (HoonMap.get s2.g.tags q.o).isSome = true

/-- What the rest of the case hands back, from the state `s2` after the branches to `s7` with `nex`.  An old
block that holds no entry of the needs of the branches has the same open code (`+kern` of the `+lazy-shut` branch
puts ops in front of the blocks that hold one); a new proxy has a tag that ends in the region or is the tag of
the block of such an entry. -/
structure Tail (s2 s7 : GenSf TM) (nex0 nex1 : NextL LS) (region : List Nat) (nex : NextL LS) : Prop where
  ok : StOK s7
  bo_le : s2.g.bo ≤ s7.g.bo
  re_le : s2.g.re ≤ s7.g.re
  frame : ∀ o, o < s2.g.bo → (∀ q ∈ entries (A 0) nex0.laz, q.o ≠ o) → (∀ q ∈ entries (A 0) nex1.laz, q.o ≠ o) →
    HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s2.g) o
  keep : ∀ o b, HoonMap.get (unpM s2.g) o = some b → ∃ b', HoonMap.get (unpM s7.g) o = some b' ∧ b'.par = b.par
  th_args : nex.th.args = []
  th_new : s2.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s7.g) nex.th.there = some b ∧ b.par = []
  ent : ∀ x ∈ entries (A 0) nex.laz, (HoonMap.get (unpM s7.g) x.o).isSome = true ∧
    (s2.g.bo ≤ x.o ∨ ∃ e, (e ∈ entries (A 0) nex0.laz ∨ e ∈ entries (A 0) nex1.laz) ∧ e.o = x.o)
  regs : ∀ x ∈ lazyRegs nex.laz, x < s7.g.re ∧ (s2.g.re ≤ x ∨ x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s7.g.cond x = none
  cond : ∀ k e, HoonMap.get s7.g.cond k = some e → HoonMap.get s2.g.cond k = some e ∨
    (s2.g.re ≤ k ∧ (region <:+ e.2 ∨
      ∃ q, (q ∈ entries (A 0) nex0.laz ∨ q ∈ entries (A 0) nex1.laz) ∧ HoonMap.get s2.g.tags q.o = some e.2))
  tags : ∀ o t, o < s2.g.bo → HoonMap.get s2.g.tags o = some t → HoonMap.get s7.g.tags o = some t
  ent_tag : ∀ x ∈ entries (A 0) nex.laz, ∃ t, HoonMap.get s7.g.tags x.o = some t ∧
    (region <:+ t ∨ ∃ e, (e ∈ entries (A 0) nex0.laz ∨ e ∈ entries (A 0) nex1.laz) ∧ e.o = x.o)

set_option maxHeartbeats 1600000 in
/-- **The blocks `yes` and `nuh`** of the state between the branches and the test (`sixMid`).  The run from
`yes` under the need of the branches (after `+past-fork`) and the riders is the run of the state after the
branches from `then` of the yes branch under its need and the riders, the entries of the no branch held by
another frame; and the same from `nuh` for the no branch. -/
theorem mid_runs {s0 s2 : GenSf TM} (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1)
    {rb : List Nat} {s5 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (hsf2 : softFree s2 = true)
    {e2 : ForkE LS} (BF : BranchFork e2 s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) (w : World σ) (subj : Noun)
    (rs : List (Lazy LS × Noun)) (hN : NeedsOK s0 (rs.map (·.1))) (bF : ∀ x ∈ w.frames, x.o < s0.g.bo)
    (hRA : RidersApart rs) :
    (Run w s5 (jmp0 s2.g.bo) (riders s2.g.bo ((mk Sure.bunt [e2] [], subj) :: rs)) =
        RunNex { w with frames := entries subj nex1.laz ++ w.frames } s2 nex0 subj
          (riders nex0.th.there rs)) ∧
    (Run w s5 (jmp0 (s2.g.bo + 1)) (riders (s2.g.bo + 1) ((mk Sure.bunt [e2] [], subj) :: rs)) =
        RunNex { w with frames := entries subj nex0.laz ++ w.frames } s2 nex1 subj
          (riders nex1.th.there rs)) := by
  obtain ⟨bk0, hbk0, hpar0⟩ := B.b0
  obtain ⟨bk1, hbk1, hpar1⟩ := B.b1
  have ha0 := B.a0
  have ha1 := B.a1
  have ht0 : nex0.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk0]; rfl)
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk1]; rfl)
  have hle02 := B.bo_le
  have hre02 := B.re_le
  have hsf5 : softFree s5 = true := by rw [hs5]; exact hsf2
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have eb0 : ∀ v q, q ∈ entries v nex0.laz → s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := B.e0 q' hq'
    rw [ho] at this
    exact ⟨this.1, unpM_lt B.ok this.2⟩
  have eb1 : ∀ v q, q ∈ entries v nex1.laz → s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := B.e1 q' hq'
    rw [ho] at this
    exact ⟨this.1, unpM_lt B.ok this.2⟩
  have er0 : ∀ v q, q ∈ entries v nex0.laz → ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs nex0.laz :=
    fun v q hq x hx => by
      obtain ⟨q', hq', _, hs⟩ := entries_o hq
      exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)
  have er1 : ∀ v q, q ∈ entries v nex1.laz → ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs nex1.laz :=
    fun v q hq x hx => by
      obtain ⟨q', hq', _, hs⟩ := entries_o hq
      exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)
  have hEL : ∀ v, entries v (mk Sure.bunt [e2] []) = aboutForks v [e2] := fun v => by
    simp [entries, Lazy.fork, Lazy.bond, aboutBonds]
  have bR := hN.ridersE_lt hok0
  have rR := hN.sure_lt
  refine ⟨?_, ?_⟩
  · -- the block `yes`: the need of the yes branch, the entries of the other branch held by another frame
      obtain ⟨Z, hZ, hZn⟩ := BF.at_yes (by omega) subj (fun x hx => by have := eb0 subj x hx; omega)
        (fun x hx => by have := eb1 subj x hx; omega)
      have n2 : (riders s2.g.bo rs).filter (·.o == s2.g.bo) = ridersS s2.g.bo rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s2.g.bo) = [] := filter_o_nil (fun x hx => by have := bF x hx; omega)
      have k0 := BF.at_other subj nex0.th.there (by omega) (by omega)
      have k1 : (entries subj nex1.laz).filter (·.o == nex0.th.there) = [] :=
        filter_o_nil (fun x hx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hx
          rw [← ho]; exact B.x01 q' hq')
      have r0 : (riders s2.g.bo rs).filter (·.o == nex0.th.there) =
          (ridersE rs).filter (·.o == nex0.th.there) := riders_at_other _ _ rs (by omega)
      have hne : ¬ s2.g.bo = nex0.th.there := by omega
      have := Run_hop_need hsf2 hsf5 B.ok
        (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)]) s2.g.bo nex0.th.there bk0
        (by rw [U5, if_neg (by omega), if_pos rfl, renBlob_hop _ _ ha0]) hbk0 hpar0 w
        (entries subj nex1.laz ++ w.frames) subj nex0.laz rs
        (about subj s2.g.bo (mk Sure.bunt [e2] []) ++ riders s2.g.bo rs) []
        (⟨s2.g.bo, Sure.bunt, subj⟩ :: Z) [] ⟨s2.g.bo, nex0.laz.sure, subj⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, hZ, n2, n3])
        (fun x hx m => by
          rw [List.mem_cons] at hx
          rcases hx with hx | hx
          · rw [hx]; exact fillReq_bunt m _ _
          · exact hZn x hx m)
        (fun m => rfl)
        (by simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, k0, k1, r0, hne])
        (fun m => rfl)
        hRA
        (fun r hr e he x hx hx' => by
          rw [List.append_nil] at he
          have a := rR r hr x hx
          have b := B.r0 x (er0 subj e (List.mem_filter.1 he).1 x hx')
          omega)
        (fun x hx hxt m => by
          have r1 : (riders s2.g.bo rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nex0.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have k := BF.at_other subj x (by omega) (by omega)
          have hne1 : ¬ s2.g.bo = x := by omega
          have hne2 : ¬ nex0.th.there = x := fun e => hxt e.symm
          congr 1
          by_cases hx0 : x < s0.g.bo
          · have z1 : (entries subj nex1.laz).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb1 subj y hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, k, r1, r2, z1, hne1, hne2]
          · have z2 : (ridersE rs).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bR y hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, k, r1, r2, z2, hne1, hne2])
      rw [RunNex_eta _ s2 nex0 subj _ ha0, riders_cons]
      exact this
  · -- the block `nuh`: the need of the no branch, the entries of the other branch held by another frame
      obtain ⟨Z, hZ, hZn⟩ := BF.at_nuh (by omega) subj (fun x hx => by have := eb0 subj x hx; omega)
        (fun x hx => by have := eb1 subj x hx; omega)
      have n2 : (riders (s2.g.bo + 1) rs).filter (·.o == s2.g.bo + 1) = ridersS (s2.g.bo + 1) rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s2.g.bo + 1) = [] :=
        filter_o_nil (fun x hx => by have := bF x hx; omega)
      have k0 := BF.at_other subj nex1.th.there (by omega) (by omega)
      have k1 : (entries subj nex0.laz).filter (·.o == nex1.th.there) = [] :=
        filter_o_nil (fun x hx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hx
          rw [← ho]; exact B.x10 q' hq')
      have r0 : (riders (s2.g.bo + 1) rs).filter (·.o == nex1.th.there) =
          (ridersE rs).filter (·.o == nex1.th.there) := riders_at_other _ _ rs (by omega)
      have hne : ¬ s2.g.bo + 1 = nex1.th.there := by omega
      have := Run_hop_need hsf2 hsf5 B.ok
        (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)]) (s2.g.bo + 1)
        nex1.th.there bk1 (by rw [U5, if_pos rfl, renBlob_hop _ _ ha1]) hbk1 hpar1 w
        (entries subj nex0.laz ++ w.frames) subj nex1.laz rs
        (about subj (s2.g.bo + 1) (mk Sure.bunt [e2] []) ++ riders (s2.g.bo + 1) rs) []
        (⟨s2.g.bo + 1, Sure.bunt, subj⟩ :: Z) [] ⟨s2.g.bo + 1, nex1.laz.sure, subj⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, hZ, n2, n3])
        (fun x hx m => by
          rw [List.mem_cons] at hx
          rcases hx with hx | hx
          · rw [hx]; exact fillReq_bunt m _ _
          · exact hZn x hx m)
        (fun m => rfl)
        (by simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, k0, k1, r0, hne])
        (fun m => rfl)
        hRA
        (fun r hr e he x hx hx' => by
          rw [List.append_nil] at he
          have a := rR r hr x hx
          have b := B.r1 x (er1 subj e (List.mem_filter.1 he).1 x hx')
          omega)
        (fun x hx hxt m => by
          have r1 : (riders (s2.g.bo + 1) rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nex1.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have k := BF.at_other subj x (by omega) (by omega)
          have hne1 : ¬ s2.g.bo + 1 = x := by omega
          have hne2 : ¬ nex1.th.there = x := fun e => hxt e.symm
          by_cases hx0 : x < s0.g.bo
          · have z0 : (entries subj nex0.laz).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb0 subj y hy; omega)
            have z1 : (entries subj nex1.laz).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb1 subj y hy; omega)
            congr 1
            simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, k, r1, r2, z0, z1, hne1, hne2]
          · have z2 : (ridersE rs).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bR y hy; omega)
            have z3 : w.frames.filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bF y hy; omega)
            have e1 : ((about subj (s2.g.bo + 1) (mk Sure.bunt [e2] []) ++ riders (s2.g.bo + 1) rs) ++
                w.frames).filter (·.o == x) =
                (entries subj nex0.laz).filter (·.o == x) ++ (entries subj nex1.laz).filter (·.o == x) := by
              simp [List.filter_append, List.filter_cons, about_eq, hEL, sure_mk, k, r1, z2, z3, hne1]
            have e2' : ((about subj nex1.th.there nex1.laz ++ ([] ++ riders nex1.th.there rs)) ++
                (entries subj nex0.laz ++ w.frames)).filter (·.o == x) =
                (entries subj nex1.laz).filter (·.o == x) ++ (entries subj nex0.laz).filter (·.o == x) := by
              simp [List.filter_append, List.filter_cons, about_eq, r2, z2, z3, hne2]
            rw [e1, e2']
            exact fills_swap _ _ m (fun a ha b hb y hy hy' =>
              B.apart y (er0 subj a (List.mem_filter.1 ha).1 y hy) (er1 subj b (List.mem_filter.1 hb).1 y hy')))
      rw [RunNex_eta _ s2 nex1 subj _ ha1, riders_cons]
      exact this


/-- **What `+copy` may assume at the last step**: the `next` of the test and the need of the branches after
`+past-fork` (a fork `e2` that stands for them), in the state after the test. -/
theorem tail_copyPre {s0 s2 s5 s6 : GenSf TM} {nex0 nex1 nexCond : NextL LS} {region rb : List Nat} {e2 : ForkE LS}
    (B : Branches s0 s2 nex0 nex1) (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (hok5 : StOK s5)
    (BF : BranchFork e2 s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz)
    (PC : Post s5 s6 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region nexCond) :
    CopyPre s6 nexCond (mk Sure.bunt [e2] []) := by
  have hb5 : s5.g.bo = s2.g.bo + 2 := by rw [hs5]; rfl
  have hr5 : s5.g.re = s2.g.re := by rw [hs5]; rfl
  have hc5 : s5.g.cond = s2.g.cond := by rw [hs5]; rfl
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have hle56 : s2.g.bo + 2 ≤ s6.g.bo := by have := PC.bo_le; omega
  have hre56 : s2.g.re ≤ s6.g.re := by have := PC.re_le; omega
  -- where the entries are
  have eb0 : ∀ v q, q ∈ entries v nex0.laz → s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := B.e0 q' hq'
    rw [ho] at this
    exact ⟨this.1, unpM_lt B.ok this.2⟩
  have eb1 : ∀ v q, q ∈ entries v nex1.laz → s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := B.e1 q' hq'
    rw [ho] at this
    exact ⟨this.1, unpM_lt B.ok this.2⟩
  have ebC : ∀ v q, q ∈ entries v nexCond.laz → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo := fun v q hq => by
    have := PC.ent_o v q hq; omega
  have ebP : ∀ v q, q ∈ aboutForks v [e2] → q.o < s2.g.bo + 2 := fun v q hq => by
    rcases BF.blocks v q hq with h | h | h | h
    · omega
    · omega
    · have := eb0 v q h; omega
    · have := eb1 v q h; omega
  have rP : ∀ x, x ∈ lazyRegs (mk Sure.bunt [e2] []) → s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rcases BF.regs x hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  -- the need of the branches in the state before the test, and after it
  have hEL : ∀ v, entries v (mk Sure.bunt [e2] []) = aboutForks v [e2] := fun v => by
    simp [entries, Lazy.fork, Lazy.bond, aboutBonds]
  have entL : ∀ v q, q ∈ entries v (mk Sure.bunt [e2] []) →
      q.o = s2.g.bo ∨ q.o = s2.g.bo + 1 ∨ q ∈ entries v nex0.laz ∨ q ∈ entries v nex1.laz :=
    fun v q hq => BF.blocks v q (by rw [hEL] at hq; exact hq)
  have hL5 : ∀ y ∈ entries (A 0) (mk Sure.bunt [e2] []), (HoonMap.get (unpM s5.g) y.o).isSome = true := by
    intro y hy
    rcases entL (A 0) y hy with h | h | h | h
    · rw [h, U5, if_neg (by omega), if_pos rfl]; rfl
    · rw [h, U5, if_pos rfl]; rfl
    · have a := B.e0 y h
      have b := unpM_lt B.ok a.2
      rw [U5, if_neg (by omega), if_neg (by omega)]; exact a.2
    · have a := B.e1 y h
      have b := unpM_lt B.ok a.2
      rw [U5, if_neg (by omega), if_neg (by omega)]; exact a.2
  have old6 : ∀ x, x < s2.g.re → HoonMap.get s2.g.cond x = none → HoonMap.get s6.g.cond x = none :=
    fun x h1 h2 => by
      cases e : HoonMap.get s6.g.cond x with
      | none => rfl
      | some v =>
        rcases PC.cond x v e with h | h
        · rw [hc5, h2] at h; cases h
        · omega
  exact
    { goal := ⟨PC.th_args, PC.th_blk, fun q hq => (PC.ent q hq).2, fun x hx => (PC.regs x hx).2, PC.nodup,
        PC.ncond⟩
      ent := fun q hq => by
        have a := hL5 q hq
        rw [PC.frame _ (unpM_lt hok5 a)]; exact a
      regs := fun x hx => by have := rP x hx; omega
      nodup := by
        rw [BF.regs_all]
        refine List.nodup_append.2 ⟨PC.nodup, List.nodup_append.2 ⟨B.nd0, B.nd1,
          fun a ha b hb e => B.apart a ha (by rw [e]; exact hb)⟩, fun a ha b hb e => ?_⟩
        have h1 := (PC.regs a ha).1
        have h2 : b < s2.g.re := by
          rcases List.mem_append.1 hb with h | h
          · exact (B.r0 b h).2
          · exact (B.r1 b h).2
        omega
      ncond := fun x hx => by
        rcases BF.regs x hx with h | h
        · exact old6 x (B.r0 x h).2 (B.nc0 x h)
        · exact old6 x (B.r1 x h).2 (B.nc1 x h)
      merge := MergeOK.of_keys (fun q hq e he => by
        have a := ebC (A 0) q hq
        have b := ebP (A 0) e (by rw [hEL] at he; exact he)
        omega) (pairOK_none _) }

set_option maxHeartbeats 1600000 in
/-- **The rest of the case after its two branches**: the blocks `yes` and `nuh` (`sixMid`), `+past-fork`, the test
`p` toward `[%pick yes nuh]`, the last step (`sixLast`: `+copy`, or a hop, `+lazy-shut` and `+copy`), when no
soft call is open at the end.  From (RUN) for `p`: what is handed back (`Tail`), and (RUN) for the `%6` toward
any goal, given what each branch does from its `next` in the state `s2` (the entries of the other branch held by
another frame): the reference of the branch, then the goal in the state `s0`. -/
theorem six_tail (env : CallEnv) (code : Bell → Option Nomm) (rp : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p q r : Nomm) (hp : RunLawG rp env code p) (goal : CGoalL LS) (region rb : List Nat) {s0 s2 : GenSf TM}
    (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) {s5 : GenSf TM} {lazy : Lazy LS}
    {nexCond : NextL LS} {s6 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb)
    (hl : pastFork env.cod (mk Sure.bunt [((s2.g.bo, nex0.laz), (s2.g.bo + 1, nex1.laz))] []) p = some lazy)
    (hc : rp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 = some (nexCond, s6))
    (hpre5 : StatPre s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region)
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (sixLast nexCond lazy) s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) (hrb : region <:+ rb) :
    Tail s2 s7 nex0 nex1 region nex ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)) (fuel : Nat),
      WOld w s0 (rs.map (·.1)) → NeedsOK s0 (rs.map (·.1)) → RidersApart rs →
      OracleOK w.O code env.need → Fits code (Nomm.n6 p q r) subj →
      (∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2 = true) →
      (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true →
      (∀ n, fuel = n + 1 → (nommF libT (A 0) code n w.trace subj q).isSome = true →
        RunSpec.blur (RunNex { w with frames := entries subj nex1.laz ++ w.frames } s2 nex0 subj
          (riders nex0.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
          | some (Tone.zero v) => K w s0 goal v rs
          | x => x)) →
      (∀ n, fuel = n + 1 → (nommF libT (A 0) code n w.trace subj r).isSome = true →
        RunSpec.blur (RunNex { w with frames := entries subj nex0.laz ++ w.frames } s2 nex1 subj
          (riders nex1.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
          | some (Tone.zero v) => K w s0 goal v rs
          | x => x)) →
      (eqRUN w code fuel s0 s7 (Nomm.n6 p q r) goal nex subj rs).blur.holds) := by
  obtain ⟨e2, rfl, BF⟩ := pastFork_branch env.cod _ _ _ _ p lazy hl
  obtain ⟨bk0, hbk0, hpar0⟩ := B.b0
  obtain ⟨bk1, hbk1, hpar1⟩ := B.b1
  have ha0 := B.a0
  have ha1 := B.a1
  have ht0 : nex0.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk0]; rfl)
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk1]; rfl)
  have hle02 := B.bo_le
  have hre02 := B.re_le
  -- the state between the branches and the test
  have hb5 : s5.g.bo = s2.g.bo + 2 := by rw [hs5]; rfl
  have hr5 : s5.g.re = s2.g.re := by rw [hs5]; rfl
  have hc5 : s5.g.cond = s2.g.cond := by rw [hs5]; rfl
  have hsf5e : softFree s5 = softFree s2 := by rw [hs5]; rfl
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have hok5 : StOK s5 := by rw [hs5]; exact sixMid_ok B.ok _ _ rb ht0 ht1 ha0 ha1
  have hG5 : GoalOK s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) := by
    rw [hs5]; exact sixMid_goal s2 _ _ rb
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  obtain ⟨softC, hpm⟩ := hp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 s6 nexCond hc trivial
  obtain ⟨PC, EC⟩ := hpm hsf6 hok5 hG5 hpre5
  have hsf5 : softFree s5 = true := softC hsf6
  have hsf2 : softFree s2 = true := by rw [← hsf5e]; exact hsf5
  obtain ⟨bkC, hbkC, hparC⟩ := PC.th_blk
  have htC : s2.g.bo ≤ nexCond.th.there := by
    rcases PC.th_new with h | h | h
    · omega
    · rw [h]; show s2.g.bo ≤ s2.g.bo; omega
    · rw [h]; show s2.g.bo ≤ s2.g.bo + 1; omega
  have htC' : nexCond.th.there < s6.g.bo := unpM_lt PC.ok (by rw [hbkC]; rfl)
  have hle56 : s2.g.bo + 2 ≤ s6.g.bo := by have := PC.bo_le; omega
  have hre56 : s2.g.re ≤ s6.g.re := by have := PC.re_le; omega
  -- where the entries are
  have eb0 : ∀ v q, q ∈ entries v nex0.laz → s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := B.e0 q' hq'
    rw [ho] at this
    exact ⟨this.1, unpM_lt B.ok this.2⟩
  have eb1 : ∀ v q, q ∈ entries v nex1.laz → s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := B.e1 q' hq'
    rw [ho] at this
    exact ⟨this.1, unpM_lt B.ok this.2⟩
  have er0 : ∀ v q, q ∈ entries v nex0.laz → ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs nex0.laz :=
    fun v q hq x hx => by
      obtain ⟨q', hq', _, hs⟩ := entries_o hq
      exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)
  have er1 : ∀ v q, q ∈ entries v nex1.laz → ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs nex1.laz :=
    fun v q hq x hx => by
      obtain ⟨q', hq', _, hs⟩ := entries_o hq
      exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)
  have ebC : ∀ v q, q ∈ entries v nexCond.laz → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo := fun v q hq => by
    have := PC.ent_o v q hq; omega
  have rP : ∀ x, x ∈ lazyRegs (mk Sure.bunt [e2] []) → s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rcases BF.regs x hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  -- the need of the branches in the state before the test, and after it
  have hEL : ∀ v, entries v (mk Sure.bunt [e2] []) = aboutForks v [e2] := fun v => by
    simp [entries, Lazy.fork, Lazy.bond, aboutBonds]
  have entL : ∀ v q, q ∈ entries v (mk Sure.bunt [e2] []) →
      q.o = s2.g.bo ∨ q.o = s2.g.bo + 1 ∨ q ∈ entries v nex0.laz ∨ q ∈ entries v nex1.laz :=
    fun v q hq => BF.blocks v q (by rw [hEL] at hq; exact hq)
  have hL5 : ∀ y ∈ entries (A 0) (mk Sure.bunt [e2] []), (HoonMap.get (unpM s5.g) y.o).isSome = true := by
    intro y hy
    rcases entL (A 0) y hy with h | h | h | h
    · rw [h, U5, if_neg (by omega), if_pos rfl]; rfl
    · rw [h, U5, if_pos rfl]; rfl
    · have a := B.e0 y h
      have b := unpM_lt B.ok a.2
      rw [U5, if_neg (by omega), if_neg (by omega)]; exact a.2
    · have a := B.e1 y h
      have b := unpM_lt B.ok a.2
      rw [U5, if_neg (by omega), if_neg (by omega)]; exact a.2
  have T5 : ∀ o, HoonMap.get s5.g.tags o = if o = s2.g.bo + 1 then some rb else if o = s2.g.bo then some rb
      else HoonMap.get s2.g.tags o := by rw [hs5]; exact sixMid_tags s2 _ _ rb
  have tag26 : ∀ o t, o < s2.g.bo → HoonMap.get s2.g.tags o = some t → HoonMap.get s6.g.tags o = some t :=
    fun o t ho h => PC.tags o t (by omega) (by rw [T5, if_neg (by omega), if_neg (by omega)]; exact h)
  have tagY : HoonMap.get s6.g.tags s2.g.bo = some rb :=
    PC.tags _ rb (by omega) (by rw [T5, if_neg (by omega), if_pos rfl])
  have tagN : HoonMap.get s6.g.tags (s2.g.bo + 1) = some rb := PC.tags _ rb (by omega) (by rw [T5, if_pos rfl])
  -- the last step
  have CP : CopyPre s6 nexCond (mk Sure.bunt [e2] []) := tail_copyPre B hs5 hok5 BF PC
  have L := last_law hlast hsf6 PC.ok CP
  have hle67 : s6.g.bo ≤ s7.g.bo := L.bo_le
  have hre67 : s6.g.re ≤ s7.g.re := L.re_le
  have hth7 : s6.g.bo ≤ nex.th.there := L.th_new
  refine ⟨⟨L.ok, by omega, by omega, ?_, ?_, L.th_args, by omega, L.th_blk, ?_, ?_, L.nodup, L.ncond, ?_, ?_, ?_⟩,
    ?_⟩
  · -- frame
    intro o ho hn0 hn1
    rw [L.frame o (by omega) (fun q hq => by
        rcases entL (A 0) q hq with h | h | h | h
        · omega
        · omega
        · exact hn0 q h
        · exact hn1 q h), PC.frame o (by omega), U5, if_neg (by omega), if_neg (by omega)]
  · -- every old block stays
    intro o b hb
    have ho := unpM_lt B.ok (by rw [hb]; rfl)
    exact L.keep o b (by rw [PC.frame o (by omega), U5, if_neg (by omega), if_neg (by omega)]; exact hb)
  · -- the entries of the need handed back
    intro x hx
    obtain ⟨hex, e, he, heo⟩ := L.ent x hx
    refine ⟨hex, ?_⟩
    rcases he with he | he
    · have := ebC (A 0) e he
      exact Or.inl (by omega)
    · rcases entL (A 0) e he with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e, Or.inl h, heo⟩
      · exact Or.inr ⟨e, Or.inr h, heo⟩
  · -- its registers
    intro x hx
    obtain ⟨hlt, h⟩ := L.regs x hx
    refine ⟨hlt, ?_⟩
    rcases h with h | h | h
    · exact Or.inl (by omega)
    · have := (PC.regs x h).1
      exact Or.inl (by omega)
    · exact Or.inr (BF.regs x h)
  · -- the proxies
    intro k e h
    rcases L.cond k e h with h | ⟨hk, q, hq, htag⟩
    · rcases PC.cond k e h with h | h
      · rw [hc5] at h; exact Or.inl h
      · exact Or.inr ⟨by omega, Or.inl h.2⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rcases entL (A 0) q hq with ho | ho | h0 | h1
      · rw [ho, tagY] at htag
        exact Or.inl (by rw [← Option.some.inj htag]; exact hrb)
      · rw [ho, tagN] at htag
        exact Or.inl (by rw [← Option.some.inj htag]; exact hrb)
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg0 q h0)
        have h6 := tag26 q.o t (eb0 (A 0) q h0).2 ht
        rw [h6] at htag
        exact Or.inr ⟨q, Or.inl h0, by rw [ht]; exact htag⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg1 q h1)
        have h6 := tag26 q.o t (eb1 (A 0) q h1).2 ht
        rw [h6] at htag
        exact Or.inr ⟨q, Or.inr h1, by rw [ht]; exact htag⟩
  · -- the tags of old blocks
    intro o t ho h
    rw [L.tags]; exact tag26 o t ho h
  · -- the tags of the blocks of the entries
    intro x hx
    obtain ⟨_, e, he, heo⟩ := L.ent x hx
    rw [← heo, L.tags]
    rcases he with he | he
    · obtain ⟨t, ht, hreg⟩ := PC.ent_tag e he
      exact ⟨t, ht, Or.inl hreg⟩
    · rcases entL (A 0) e he with ho | ho | h0 | h1
      · exact ⟨rb, by rw [ho]; exact tagY, Or.inl hrb⟩
      · exact ⟨rb, by rw [ho]; exact tagN, Or.inl hrb⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg0 e h0)
        exact ⟨t, tag26 e.o t (eb0 (A 0) e h0).2 ht, Or.inr ⟨e, Or.inl h0, rfl⟩⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg1 e h1)
        exact ⟨t, tag26 e.o t (eb1 (A 0) e h1).2 ht, Or.inr ⟨e, Or.inr h1, rfl⟩⟩
  · -- (RUN)
    intro σ w subj rs fuel hW hN hRA hO hF hR hS HQ HR
    have bR := hN.ridersE_lt hok0
    have rR := hN.sure_lt
    have bF : ∀ x ∈ w.frames, x.o < s0.g.bo := fun x hx => (hW.frames x hx).1
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s0.g.re := fun l hl => (hN l hl).1
    -- the last step: the need of the test, the need of the branches riding
    have stepA : RunNex w s7 nex subj (riders nex.th.there rs) =
        RunNex w s6 nexCond subj (riders nexCond.th.there ((mk Sure.bunt [e2] [], subj) :: rs)) := by
      have hW6 : WOld w s6 (nexCond.laz :: mk Sure.bunt [e2] [] :: rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
        obtain ⟨hyo, hyr⟩ := hW.frames y hy
        refine ⟨by omega, fun x hx => ?_⟩
        obtain ⟨hx0, hxl⟩ := hyr x hx
        refine ⟨by omega, fun l hl => ?_⟩
        simp only [List.mem_cons] at hl
        rcases hl with hl | hl | hl
        · rw [hl]; intro hm
          have := (PC.regs x hm).1; omega
        · rw [hl]; intro hm
          have := rP x hm; omega
        · exact hxl l hl
      have hN6 : NeedsOK s6 (rs.map (·.1)) := fun l hl =>
        ⟨fun x hx => by have := rlt l hl x hx; omega, fun y hy => by
          have a := B.keep _ ((hN l hl).2 y hy)
          have b := unpM_lt B.ok a
          rw [PC.frame _ (by omega), U5, if_neg (by omega), if_neg (by omega)]; exact a⟩
      have hRA6 : RidersApart ((nexCond.laz, A 0) :: (mk Sure.bunt [e2] [], A 0) :: rs) :=
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
            have h1 := (PC.regs x hx).1
            simp only [List.mem_cons] at ha
            rcases ha with ha | ha
            · rw [ha] at hx'
              have := rP x hx'; omega
            · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega,
          List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
            have := rP x hx
            have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRA⟩⟩
      have := L.run w subj rs hW6 hN6 hRA6
      rw [riders_cons, riders_cons] at this
      exact this
    -- the blocks `yes` and `nuh`
    obtain ⟨yesEq, nuhEq⟩ := mid_runs hok0 B hs5 hsf2 BF w subj rs hN bF hRA
    -- the premises of the call on the test
    obtain ⟨Pp, f, hA, hPs⟩ := hF
    obtain ⟨⟨_, hAp⟩, _, _⟩ := annot_six hA rfl
    have hFp : Fits code p subj := ⟨Pp, _, hAp, hPs⟩
    have hRp : ∀ x ∈ (mk Sure.bunt [e2] [], subj) :: rs, ridesOn env.cod p x.1 x.2 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; simp [ridesOn, hasParts, Lazy.sure, fillReq_bunt]
      · exact ridesOn_sub env.cod _ p x.1 x.2 (fun h => (hinted_six env.cod p q r h).1) (hR x hx)
    have hW5 : WOld w s5 (((mk Sure.bunt [e2] [], subj) :: rs).map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]
        intro hmem
        have := rP x hmem; omega
      · exact hxl l hl
    have hN5 : NeedsOK s5 (((mk Sure.bunt [e2] [], subj) :: rs).map (·.1)) := by
      intro l hl
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]
        exact ⟨fun x hx => by have := rP x hx; omega, hL5⟩
      · obtain ⟨hr', he⟩ := hN l hl
        refine ⟨fun x hx => by have := hr' x hx; omega, fun y hy => ?_⟩
        have a := B.keep _ (he y hy)
        have b := unpM_lt B.ok a
        rw [U5, if_neg (by omega), if_neg (by omega)]; exact a
    have hA5 : RidersApart ((mk Sure.bunt [e2] [], subj) :: rs) :=
      List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
        have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
        have := rP x hx; omega, hRA⟩
    -- the equations, composed
    cases fuel with
    | zero => simp [nommF] at hS
    | succ n =>
    have hn6 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) =
        tbind (nommF libT (A 0) code n w.trace subj p) fun t =>
          match t with
          | Noun.atom 0 => nommF libT (A 0) code n w.trace subj q
          | Noun.atom 1 => nommF libT (A 0) code n w.trace subj r
          | _ => some (Tone.two w.trace) := rfl
    rw [hn6] at hS
    have hSp := tbind_isSome _ _ hS
    have hpE : RunSpec.blur (RunNex w s6 nexCond subj
          (riders nexCond.th.there ((mk Sure.bunt [e2] [], subj) :: rs))) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) => K w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v
              ((mk Sure.bunt [e2] [], subj) :: rs)
          | x => x) :=
      EC w subj ((mk Sure.bunt [e2] [], subj) :: rs) n hW5 hN5 hA5 (fun h => by cases h) hO hFp hRp hSp
    show RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) with
        | some (Tone.zero v) => K w s0 goal v rs
        | x => x)
    rw [stepA, hpE, hn6]
    cases hpv : nommF libT (A 0) code n w.trace subj p with
    | none => rw [hpv] at hSp; cases hSp
    | some tp =>
      rw [hpv] at hS
      cases tp with
      | zero v =>
        simp only [tbind] at hS ⊢
        by_cases hv0 : v = A 0
        · subst hv0
          have hSq : (nommF libT (A 0) code n w.trace subj q).isSome = true := hS
          show RunSpec.blur (Run w s5 (jmp0 s2.g.bo) (riders s2.g.bo ((mk Sure.bunt [e2] [], subj) :: rs))) =
            RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
              | some (Tone.zero v) => K w s0 goal v rs
              | x => x)
          rw [yesEq]
          exact HQ n rfl hSq
        · by_cases hv1 : v = A 1
          · subst hv1
            have hSr : (nommF libT (A 0) code n w.trace subj r).isSome = true := hS
            show RunSpec.blur (Run w s5 (jmp0 (s2.g.bo + 1))
                (riders (s2.g.bo + 1) ((mk Sure.bunt [e2] [], subj) :: rs))) =
              RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
                | some (Tone.zero v) => K w s0 goal v rs
                | x => x)
            rw [nuhEq]
            exact HR n rfl hSr
          · have hK : K w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v
                ((mk Sure.bunt [e2] [], subj) :: rs) = some (Tone.two w.trace) := by
              simp only [K, hv0, hv1, if_false, crash]
            rw [hK]
            cases v with
            | cell a b => rfl
            | atom a =>
              cases a with
              | zero => exact absurd rfl hv0
              | succ a =>
                cases a with
                | zero => exact absurd rfl hv1
                | succ a => rfl
      | _ => rfl

/-! ## The case under a goal without a need -/

/-- **The two branches of the case under a goal without a need**, from what the two calls hand back. -/
theorem branches_flat {s0 s1 s2 : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex0 nex1 : NextL LS}
    (hok0 : StOK s0) (hG : GoalOK s0 goal) (P1 : Post s0 s1 goal region nex1)
    (P0 : Post s1 s2 goal region nex0) : Branches s0 s2 nex0 nex1 := by
  obtain ⟨bk1, hbk1, hpar1⟩ := P1.th_blk
  have ht1 : nex1.th.there < s1.g.bo := unpM_lt P1.ok (by rw [hbk1]; rfl)
  have ht0' : s1.g.bo ≤ nex0.th.there ∨ nex0.th.there < s0.g.bo :=
    P0.th_new.imp id (fun h => GoalOK.pickT_lt hok0 hG h)
  have hle01 := P1.bo_le
  have hle12 := P0.bo_le
  have hre01 := P1.re_le
  have hre12 := P0.re_le
  have eb0 : ∀ v q, q ∈ entries v nex0.laz → s1.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => P0.ent_o v q hq
  have eb1 : ∀ v q, q ∈ entries v nex1.laz → s0.g.bo ≤ q.o ∧ q.o < s1.g.bo := fun v q hq => P1.ent_o v q hq
  exact
    { ok := P0.ok
      bo_le := by omega
      re_le := by omega
      keep := fun o h => by
        have := unpM_lt hok0 h
        rw [P0.frame o (by omega), P1.frame o this]; exact h
      a0 := P0.th_args
      a1 := P1.th_args
      b0 := P0.th_blk
      b1 := ⟨bk1, by rw [P0.frame _ ht1]; exact hbk1, hpar1⟩
      e0 := fun x hx => ⟨by have := (P0.ent x hx).1; omega, (P0.ent x hx).2⟩
      e1 := fun x hx => ⟨(P1.ent x hx).1, by
        rw [P0.frame _ (unpM_lt P1.ok (P1.ent x hx).2)]; exact (P1.ent x hx).2⟩
      x01 := fun x hx => by have := eb1 (A 0) x hx; omega
      x10 := fun x hx => by have := eb0 (A 0) x hx; omega
      r0 := fun x hx => by have := P0.regs x hx; omega
      r1 := fun x hx => by have := P1.regs x hx; omega
      nd0 := P0.nodup
      nd1 := P1.nodup
      apart := fun x hx hx' => by have := P0.regs x hx; have := P1.regs x hx'; omega
      nc0 := P0.ncond
      nc1 := fun x hx => by
        cases e : HoonMap.get s2.g.cond x with
        | none => rfl
        | some v =>
          rcases P0.cond x v e with h | h
          · rw [P1.ncond x hx] at h; cases h
          · have := (P1.regs x hx).2; omega
      tg0 := fun x hx => by
        obtain ⟨t, ht, _⟩ := P0.ent_tag x hx
        rw [ht]; rfl
      tg1 := fun x hx => by
        obtain ⟨t, ht, _⟩ := P1.ent_tag x hx
        rw [P0.tags _ t (eb1 (A 0) x hx).2 ht]; rfl }

set_option maxHeartbeats 800000 in
/-- The case after its steps, when no soft call is open at the end: `Post` and `RunEq` of the `%6`.  The three
runs `rp`, `rq`, `rr` of the parts are any runs that have (RUN): the proof reads only `SixSteps`, the last step
and the three hypotheses. -/
theorem six_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawG rq env code q) (hr : RunLawG rr env code r) (goal : CGoalL LS) (region : List Nat)
    (s0 : GenSf TM) (hflat : Flat goal) (hok0 : StOK s0) (hG : GoalOK s0 goal) {nex1 : NextL LS} {s1 : GenSf TM}
    {nex0 : NextL LS} {s2 s5 : GenSf TM} {lazy : Lazy LS} {yes nuh : Nat} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps env.cod rp rq rr p goal region s0 nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (sixLast nexCond lazy) s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) (hpre : StatPre s0 goal region) (hpre1 : StatPre s1 goal region)
    (hpre5 : StatPre s5 (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region) :
    Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex := by
  obtain ⟨h1, h0, hmid, ha0, ha1, hl, hc⟩ := st
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hsf2 : softFree s2 = true := by
    rw [← softFree_congr hmid.soft]; exact (hp _ _ _ _ _ hc trivial).1 hsf6
  obtain ⟨soft0, hqm⟩ := hq goal region s1 s2 nex0 h0 hflat
  have hsf1 : softFree s1 = true := soft0 hsf2
  obtain ⟨soft1, hrm⟩ := hr goal region s0 s1 nex1 h1 hflat
  have hsf0 : softFree s0 = true := soft1 hsf1
  obtain ⟨P1, E1⟩ := hrm hsf1 hok0 hG hpre
  have hG1 : GoalOK s1 goal := GoalOK.frame hok0 hG P1.frame
  obtain ⟨P0, E0⟩ := hqm hsf2 P1.ok hG1 hpre1
  obtain ⟨hy, hn, hs5⟩ := hmid.eval P0.ok.nodrop
  subst hy hn
  obtain ⟨bk1, hbk1, hpar1⟩ := P1.th_blk
  have ht1 : nex1.th.there < s1.g.bo := unpM_lt P1.ok (by rw [hbk1]; rfl)
  have ht0' : s1.g.bo ≤ nex0.th.there ∨ nex0.th.there < s0.g.bo :=
    P0.th_new.imp id (fun h => GoalOK.pickT_lt hok0 hG h)
  have hle01 := P1.bo_le
  have hle12 := P0.bo_le
  have hre01 := P1.re_le
  have hre12 := P0.re_le
  have eb0 : ∀ v q, q ∈ entries v nex0.laz → s1.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v q hq => P0.ent_o v q hq
  have eb1 : ∀ v q, q ∈ entries v nex1.laz → s0.g.bo ≤ q.o ∧ q.o < s1.g.bo := fun v q hq => P1.ent_o v q hq
  have B : Branches s0 s2 nex0 nex1 := branches_flat hok0 hG P1 P0
  obtain ⟨T, ET⟩ := six_tail env code rp p q r hp goal region region hok0 B hs5 hl hc hpre5 nex s7 hlast hsf7
    (List.suffix_refl _)
  have hle27 := T.bo_le
  have hre27 := T.re_le
  refine ⟨⟨T.ok, by omega, by omega, ?_, T.th_args,
    Or.inl (by have := T.th_new; omega), T.th_blk, ?_, ?_, T.nodup, T.ncond, ?_, ?_, ?_⟩, ?_⟩
  · intro o ho
    rw [T.frame o (by omega) (fun q hq => by have := eb0 (A 0) q hq; omega)
      (fun q hq => by have := eb1 (A 0) q hq; omega), P0.frame o (by omega), P1.frame o ho]
  · intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨?_, a⟩
    rcases b with b | ⟨e, he | he, heo⟩
    · omega
    · have := eb0 (A 0) e he; omega
    · have := eb1 (A 0) e he; omega
  · intro x hx
    obtain ⟨a, b⟩ := T.regs x hx
    refine ⟨?_, a⟩
    rcases b with b | b | b
    · omega
    · have := (P0.regs x b).1; omega
    · exact (P1.regs x b).1
  · intro k e h
    rcases T.cond k e h with h | ⟨hk, h | ⟨q, hq | hq, htag⟩⟩
    · rcases P0.cond k e h with h | h
      · rcases P1.cond k e h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inr ⟨by omega, h.2⟩
    · exact Or.inr ⟨by omega, h⟩
    · obtain ⟨t, ht, hreg⟩ := P0.ent_tag q hq
      rw [ht] at htag
      exact Or.inr ⟨by omega, by rw [← Option.some.inj htag]; exact hreg⟩
    · obtain ⟨t, ht, hreg⟩ := P1.ent_tag q hq
      rw [P0.tags _ t (eb1 (A 0) q hq).2 ht] at htag
      exact Or.inr ⟨by omega, by rw [← Option.some.inj htag]; exact hreg⟩
  · intro o t ho h
    exact T.tags o t (by omega) (P0.tags o t (by omega) (P1.tags o t ho h))
  · intro x hx
    obtain ⟨t, ht, h⟩ := T.ent_tag x hx
    refine ⟨t, ht, ?_⟩
    rcases h with h | ⟨e, he | he, heo⟩
    · exact h
    · obtain ⟨t0, ht0, hreg⟩ := P0.ent_tag e he
      have h7 := T.tags e.o t0 (eb0 (A 0) e he).2 ht0
      rw [heo, ht] at h7
      rw [Option.some.inj h7]; exact hreg
    · obtain ⟨t1, ht1', hreg⟩ := P1.ent_tag e he
      have h7 := T.tags e.o t1 (by have := eb1 (A 0) e he; omega) (P0.tags _ t1 (eb1 (A 0) e he).2 ht1')
      rw [heo, ht] at h7
      rw [Option.some.inj h7]; exact hreg
  · -- (RUN)
    intro σ w subj rs fuel hW hN hRA hDR hO hF hR hS
    refine ET w subj rs fuel hW hN hRA hO hF hR hS ?_ ?_
    · -- the yes branch
      intro n _ hSq
      -- what the goal does is the same in the state before the no branch
      have Kq : ∀ v', K { w with frames := entries subj nex1.laz ++ w.frames } s1 goal v' rs =
          K w s0 goal v' rs := by
        intro v'
        cases goal with
        | next laz th => cases hflat
        | done => rfl
        | pick z o =>
          obtain ⟨_, _, ⟨bz, hbz, _⟩, ⟨bo, hbo, _⟩⟩ := hG
          have hz : z.there < s0.g.bo := unpM_lt hok0 (by rw [hbz]; rfl)
          have ho' : o.there < s0.g.bo := unpM_lt hok0 (by rw [hbo]; rfl)
          have fr : ∀ (t : Jmp), t.there < s0.g.bo →
              Run { w with frames := entries subj nex1.laz ++ w.frames } s1 t (riders t.there rs) =
                Run w s0 t (riders t.there rs) := fun t ht =>
            Run_frame hsf0 hsf1 hok0 P1.frame w { w with frames := entries subj nex1.laz ++ w.frames } rfl rfl
              rfl rfl _ _ (fun x hx m => by
              have z1 : (entries subj nex1.laz).filter (·.o == x) = [] :=
                filter_o_nil (fun y hy => by have := eb1 subj y hy; omega)
              rw [List.filter_append, List.filter_append, List.filter_append, z1, List.nil_append]) t ht
          simp only [K, fr z hz, fr o ho', crash]
      obtain ⟨Pp, f, hA, hPs⟩ := hF
      obtain ⟨_, ⟨_, hAq⟩, _⟩ := annot_six hA rfl
      have hFq : Fits code q subj := ⟨Pp, _, hAq, hPs⟩
      have hRq : ∀ x ∈ rs, ridesOn env.cod q x.1 x.2 = true := fun x hx =>
        ridesOn_sub env.cod _ q x.1 x.2 (fun h => (hinted_six env.cod p q r h).2.1) (hR x hx)
      have hWq : WOld ({ w with frames := entries subj nex1.laz ++ w.frames } : World σ) s1 (rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨y', hy', ho, hs⟩ := entries_o hy
          have a := P1.ent y' hy'
          refine ⟨by rw [← ho]; exact unpM_lt P1.ok a.2, fun x hx => ?_⟩
          have b := P1.regs x (mem_lazyRegs.2 (Or.inr ⟨y', hy', by rw [hs]; exact hx⟩))
          refine ⟨b.2, fun l hl hmem => ?_⟩
          have := (hN l hl).1 x hmem
          omega
        · obtain ⟨hyo, hyr⟩ := hW.frames y hy
          exact ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, (hyr x hx).2⟩⟩
      have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
        ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun y hy => by
          have a := (hN l hl).2 y hy
          rw [P1.frame _ (unpM_lt hok0 a)]; exact a⟩
      have hqE : RunSpec.blur (RunNex { w with frames := entries subj nex1.laz ++ w.frames } s2 nex0 subj
            (riders nex0.th.there rs)) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
            | some (Tone.zero v) => K { w with frames := entries subj nex1.laz ++ w.frames } s1 goal v rs
            | x => x) :=
        E0 _ subj rs n hWq hN1 hRA hDR hO hFq hRq hSq
      rw [hqE]
      cases nommF libT (A 0) code n w.trace subj q with
      | none => rfl
      | some tq =>
        cases tq with
        | zero v' => show RunSpec.blur (K _ s1 goal v' rs) = RunSpec.blur (K w s0 goal v' rs); rw [Kq]
        | _ => rfl
    · -- the no branch: the entries of the yes branch are at blocks made after it
      intro n _ hSr
      obtain ⟨Pp, f, hA, hPs⟩ := hF
      obtain ⟨_, _, ⟨_, hAr⟩⟩ := annot_six hA rfl
      have hFr : Fits code r subj := ⟨Pp, _, hAr, hPs⟩
      have hRr : ∀ x ∈ rs, ridesOn env.cod r x.1 x.2 = true := fun x hx =>
        ridesOn_sub env.cod _ r x.1 x.2 (fun h => (hinted_six env.cod p q r h).2.2) (hR x hx)
      have tr : RunNex { w with frames := entries subj nex0.laz ++ w.frames } s2 nex1 subj
            (riders nex1.th.there rs) = RunNex w s1 nex1 subj (riders nex1.th.there rs) :=
        Run_frame hsf1 hsf2 P1.ok P0.frame w { w with frames := entries subj nex0.laz ++ w.frames } rfl rfl rfl
          rfl _ _ (fun x hx m => by
          have z1 : (entries subj nex0.laz).filter (·.o == x) = [] :=
            filter_o_nil (fun y hy => by have := eb0 subj y hy; omega)
          simp only [List.filter_append, z1, List.nil_append]) nex1.th ht1
      rw [tr]
      exact E1 w subj rs n hW hN hRA hDR hO hFr hRr hSr


/-- **`[%6 p q r]` toward a goal without a need closes no soft call, `mono` `|`**, when the three calls of `$`
close none.  Both branches of the size test of line 4280.  (RUN) of the case is `six_flat` of `RunSixS.lean`: it
takes the static law of the three runs too. -/
theorem six_flat_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLaw env snd code sup p) (hq : RunLaw env snd code sup q)
    (hr : RunLaw env snd code sup r) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal)
    (hsf : softFree s7 = true) : softFree s0 = true := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps env snd sup p q r goal region s0 s7 nex h hflat
  exact st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ st.h0 hflat).1 (hr _ _ _ _ _ st.h1 hflat).1
    ((twin_sixLast nexCond lazy).toLift hb hsf).1

/-! ## `mono` `&`

The case `[%6 *]` of `runLCHR` (`runLCX`, `CompRunLC.lean`) under a goal without a need is the text of the case of
`runLCS2` with every step on the code alone: the two differ in the size test of line 4280, where `+soft-less` reads
`soft.gen` at `mono` `|` and there is no soft call at `mono` `&` (`softLess noSoft`), and in nothing else.  So the
steps are read off again (`six_steps_H`) and the rest is `six_main`. -/

/-- The case `[%6 p q r]` of the model at `mono` `&` under a goal without a need, step by step. -/
theorem six_steps_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6,
      SixSteps env.cod (runH env snd sup p) (runH env snd sup q) (runH env snd sup r) p goal region s0 nex1 s1
        nex0 s2 s5 yes nuh lazy nexCond s6 ∧ liftS (sixLast nexCond lazy) s6 = some (nex, s7) := by
  cases goal
  case next laz th => cases hflat
  all_goals
    simp only [runH, runLCHR, runLCHG, runLCX] at h
    rw [liftS_bind] at h
    obtain ⟨nex1, s1, h1, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨nex0, s2, h0, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨yes, s3, hy, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨nuh, s4, hn, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨u1, s4a, ht1, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨u2, s5, ht2, h⟩ := bind_some h
    by_cases ha0 : nex0.th.args ≠ []
    · rw [if_pos ha0] at h; simp [liftS] at h
    rw [if_neg ha0] at h
    by_cases ha1 : nex1.th.args ≠ []
    · rw [if_pos ha1] at h; simp [liftS] at h
    rw [if_neg ha1] at h
    rw [liftS_bind] at h
    obtain ⟨lazy, s5', hl, h⟩ := bind_some h
    obtain ⟨hl', e5⟩ := liftO_eq _ _ _ _ hl
    rw [e5] at h
    rw [liftS_bind] at h
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    exact ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hl', hc⟩, h⟩

/-- The same at `mono` `&` (`runLCHR`). -/
theorem six_flat_soft_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLawH env snd code sup p) (hq : RunLawH env snd code sup q)
    (hr : RunLawH env snd code sup r) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal)
    (hsf : softFree s7 = true) : softFree s0 = true := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps_H env snd sup p q r goal region s0 s7 nex h hflat
  exact st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ st.h0 hflat).1 (hr _ _ _ _ _ st.h1 hflat).1
    (by rw [← softFree_congr (liftS_soft hb).1]; exact hsf)

end Formalization.SkaModel.RunSpec
