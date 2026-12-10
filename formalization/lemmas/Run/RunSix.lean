import lemmas.Run.RunSixPre

/-! # (RUN) for `[%6 p q r]` toward a goal without a need (track RN1, 2026-12-10)

The case `[%6 *]` of `$` of `+run` (Hoon lines 4256 to 4283 for a goal `%done` or `%pick`), `mono` `|`
(`runLCS2`), where the size test of line 4280 is false.

**`run_six_flat`**: from `RunLaw` for `p`, `q` and `r` (the three calls of `$`), every call of `$` on
`[%6 p q r]` toward `%done` or `%pick` either takes the branch of `+lazy-shut` (`SixBig`:
`(lazy-big (soft-less lazy))`, line 4280) or is as `RunLaw` says: `RunLaw` for `[%6 p q r]` outside that branch.
No premise besides the three hypotheses.

**`six_tail`**: the part of the case after its two branches, proved once for every goal; the case under
`[%next ..]` (`RunSixNext.lean`) reads it too.

The steps, with the Hoon lines:
* 4261, 4263: `nex-1`, `nex-0` from `$` on `r` and on `q` toward the goal itself.
* 4271 to 4275: the blocks `yes` and `nuh`, empty hops to `then.nex-0` and `then.nex-1`; the need
  `[*sure [[yes laz.nex-0] [nuh laz.nex-1]]~ ~]`.
* 4278, 4279: `+past-fork`; `$` on `p` toward `[%pick yes nuh]`.  The need of the branches rides on that run.
* 4280: `(copy nex-cond lazy)`: one more empty hop, and the fork behind the forks of `laz.nex-cond`.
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

theorem renBlob_hop (u : Nat → Nat) (j : Jmp) (h : j.args = []) :
    renBlob u ⟨[], [], Termin.hop j⟩ = ⟨[], [], Termin.hop ⟨[], j.there⟩⟩ := by
  cases j; simp only at h; subst h; rfl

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

/-- The size test of line 4280 is true: the case goes on with `+lazy-shut`. -/
def SixBig (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) : Prop :=
  ∃ nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6,
    SixSteps env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) p goal region s0 nex1 s1
      nex0 s2 s5 yes nuh lazy nexCond s6 ∧
    lazyBig (softLess s6.isSoft lazy) = true

/-- The case `[%6 p q r]` of the model under a goal without a need, step by step. -/
theorem six_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6,
      SixSteps env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) p goal region s0 nex1 s1
      nex0 s2 s5 yes nuh lazy nexCond s6 ∧
      (lazyBig (softLess s6.isSoft lazy) = true ∨ liftS (copyL nexCond lazy) s6 = some (nex, s7)) := by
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
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hl', hc⟩, ?_⟩
    cases hbig : lazyBig (softLess s6.isSoft lazy) with
    | true => exact Or.inl rfl
    | false => right; simpa [withSoft, hbig] using h

/-! ## What the hypotheses give, in the form the proof reads -/

theorem Post.ent_o {sa sb : GenSf TM} {g : CGoalL LS} {rg : List Nat} {nx : NextL LS} (P : Post sa sb g rg nx) (v : Noun) (q : Req)
    (hq : q ∈ entries v nx.laz) : sa.g.bo ≤ q.o ∧ q.o < sb.g.bo := by
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := P.ent q' hq'
  rw [ho] at this
  exact ⟨this.1, unpM_lt P.ok this.2⟩

theorem Post.ent_regs {sa sb : GenSf TM} {g : CGoalL LS} {rg : List Nat} {nx : NextL LS} (P : Post sa sb g rg nx) (v : Noun) (q : Req)
    (hq : q ∈ entries v nx.laz) (x : Nat) (hx : x ∈ flattenNeed q.sur.ned) : sa.g.re ≤ x ∧ x < sb.g.re := by
  obtain ⟨q', hq', _, hs⟩ := entries_o hq
  exact P.regs x (mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩))

theorem NeedsOK.ridersE_lt {s : GenSf TM} {rs : List (Lazy LS × Noun)} (hN : NeedsOK s (rs.map (·.1)))
    (hok : StOK s) : ∀ q ∈ ridersE rs, q.o < s.g.bo := by
  intro q hq
  simp only [ridersE, List.mem_flatMap] at hq
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
  rw [ho] at this
  exact unpM_lt hok this

theorem NeedsOK.sure_lt {s : GenSf TM} {rs : List (Lazy LS × Noun)} (hN : NeedsOK s (rs.map (·.1))) :
    ∀ r ∈ rs, ∀ x ∈ flattenNeed r.1.sure.ned, x < s.g.re :=
  fun r hr x hx => (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (mem_lazyRegs.2 (Or.inl hx))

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

theorem sure_mk (s : Sure LS) (f : List (ForkE LS)) (b : List (Nat × Lazy LS)) : (Lazy.mk s f b).sure = s := rfl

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

theorem RunNex_eta (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (more : List Req)
    (h : nex.th.args = []) :
    RunNex w s nex v more = Run w s ⟨[], nex.th.there⟩ (about v nex.th.there nex.laz ++ more) := by
  unfold RunNex
  rw [← jmp_eta nex.th h]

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

/-- What the rest of the case hands back, from the state `s2` after the branches to `s7` with `nex`. -/
structure Tail (s2 s7 : GenSf TM) (nex0 nex1 : NextL LS) (region : List Nat) (nex : NextL LS) : Prop where
  ok : StOK s7
  bo_le : s2.g.bo ≤ s7.g.bo
  re_le : s2.g.re ≤ s7.g.re
  frame : ∀ o, o < s2.g.bo → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s2.g) o
  soft : softFree s7 = true → softFree s2 = true
  th_args : nex.th.args = []
  th_new : s2.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s7.g) nex.th.there = some b ∧ b.par = []
  ent : ∀ x ∈ entries (A 0) nex.laz, (HoonMap.get (unpM s7.g) x.o).isSome = true ∧
    (s2.g.bo ≤ x.o ∨ x ∈ entries (A 0) nex0.laz ∨ x ∈ entries (A 0) nex1.laz)
  regs : ∀ x ∈ lazyRegs nex.laz, x < s7.g.re ∧ (s2.g.re ≤ x ∨ x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s7.g.cond x = none
  cond : ∀ k e, HoonMap.get s7.g.cond k = some e →
    HoonMap.get s2.g.cond k = some e ∨ (s2.g.re ≤ k ∧ region <:+ e.2)

theorem lazyRegs_eq (l : Lazy LS) :
    lazyRegs l = flattenNeed l.sure.ned ++ (regsOf (aboutForks (A 0) l.fork) ++ regsOf (aboutBonds (A 0) l.bond)) := by
  unfold lazyRegs
  rw [about_eq, List.flatMap_cons]
  show _ ++ regsOf (aboutForks (A 0) l.fork ++ aboutBonds (A 0) l.bond) = _
  rw [regsOf_append]

theorem nodup_mid {N F E Bd : List Nat} (h : (N ++ (F ++ Bd)).Nodup) (hE : E.Nodup)
    (hd : ∀ x ∈ E, x ∉ N ++ (F ++ Bd)) : (N ++ ((F ++ E) ++ Bd)).Nodup := by
  obtain ⟨hN, hFB, hNFB⟩ := List.nodup_append.1 h
  obtain ⟨hF, hB, hFBd⟩ := List.nodup_append.1 hFB
  refine List.nodup_append.2 ⟨hN, List.nodup_append.2 ⟨List.nodup_append.2 ⟨hF, hE, fun a ha b hb e => ?_⟩, hB,
    fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
  · exact hd b hb (by rw [← e]; simp [ha])
  · rcases List.mem_append.1 ha with ha | ha
    · exact hFBd a ha b hb e
    · exact hd a ha (by rw [e]; simp [hb])
  · rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact hNFB a ha b (by simp [hb]) e
      · exact hd b hb (by rw [← e]; simp [ha])
    · exact hNFB a ha b (by simp [hb]) e

set_option maxHeartbeats 1600000 in
/-- **The rest of the case after its two branches**: the blocks `yes` and `nuh` (`sixMid`), `+past-fork`, the test
`p` toward `[%pick yes nuh]`, `+copy`.  From (RUN) for `p`: what is handed back (`Tail`), and (RUN) for the `%6`
toward any goal, given what each branch does from its `next` in the state `s2` (the entries of the other branch
held by another frame): the reference of the branch, then the goal in the state `s0`. -/
theorem six_tail (env : CallEnv) (code : Bell → Option Nomm) (rp : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p q r : Nomm) (hp : RunLawG rp env code p) (goal : CGoalL LS) (region rb : List Nat) {s0 s2 : GenSf TM}
    (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) {s5 : GenSf TM} {lazy : Lazy LS}
    {nexCond : NextL LS} {s6 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb)
    (hl : pastFork env.cod (mk Sure.bunt [((s2.g.bo, nex0.laz), (s2.g.bo + 1, nex1.laz))] []) p = some lazy)
    (hc : rp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 = some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM) (hcopy : liftS (copyL nexCond lazy) s6 = some (nex, s7)) :
    Tail s2 s7 nex0 nex1 region nex ∧
    (softFree s7 = true → ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)) (fuel : Nat),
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
  have hG5 : GoalOK s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) :=
    ⟨rfl, rfl,
      ⟨_, by show HoonMap.get (unpM s5.g) s2.g.bo = _; rw [U5, if_neg (by omega), if_pos rfl], rfl⟩,
      ⟨_, by show HoonMap.get (unpM s5.g) (s2.g.bo + 1) = _; rw [U5, if_pos rfl], rfl⟩⟩
  obtain ⟨softC, hpm⟩ := hp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 s6 nexCond hc trivial
  obtain ⟨PC, EC⟩ := hpm hok5 hG5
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
  have ebP : ∀ v q, q ∈ aboutForks v [e2] → q.o < s2.g.bo + 2 := fun v q hq => by
    rcases BF.blocks v q hq with h | h | h | h
    · omega
    · omega
    · have := eb0 v q h; omega
    · have := eb1 v q h; omega
  have ebCf : ∀ v q, q ∈ aboutForks v nexCond.laz.fork → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo :=
    fun v q hq => ebC v q (by simp [entries, hq])
  have ebCb : ∀ v q, q ∈ aboutBonds v nexCond.laz.bond → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo :=
    fun v q hq => ebC v q (by simp [entries, hq])
  have rP : ∀ x, x ∈ lazyRegs (mk Sure.bunt [e2] []) → s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rcases BF.regs x hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  -- the copy
  have hkC : ∀ e ∈ nexCond.laz.fork, e.1.1 ≠ e2.1.1 := fun e he => by
    obtain ⟨q, hq, hqo⟩ := fork_key_mem (A 0) _ e he
    have := ebCf (A 0) q hq
    rw [BF.key]; omega
  have hcopy' : some (nex, s7) = some ((⟨mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
      (nexCond.laz.fork ++ [e2]) nexCond.laz.bond, jmp0 s6.g.bo⟩ : NextL LS),
      emitS s6 ⟨[], [], Termin.hop nexCond.th⟩) := by
    rw [← hcopy]
    simp only [liftS, copyL_fork1 nexCond e2 s6.g PC.ok.nodrop hkC, Option.map_some]
    rfl
  simp only [Option.some.injEq, Prod.mk.injEq] at hcopy'
  obtain ⟨rfl, hs7⟩ := hcopy'
  have hb7 : s7.g.bo = s6.g.bo + 1 := by rw [hs7]; rfl
  have hr7 : s7.g.re = s6.g.re := by rw [hs7]; rfl
  have hc7 : s7.g.cond = s6.g.cond := by rw [hs7]; rfl
  have hsf7e : softFree s7 = softFree s6 := by rw [hs7]; rfl
  have U7 : ∀ o, HoonMap.get (unpM s7.g) o =
      if o = s6.g.bo then some (renBlob (unproxy s6.g.cond) ⟨[], [], Termin.hop nexCond.th⟩)
      else HoonMap.get (unpM s6.g) o := by rw [hs7]; exact get_unpM_emitS s6 _
  have hok7 : StOK s7 := by
    rw [hs7]
    exact StOK_emit PC.ok _ (by simp [finTargets]; exact htC') (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, PC.th_args])
  -- the open code below the old counters
  have up57 : ∀ o, o < s2.g.bo + 2 → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s5.g) o := fun o ho => by
    rw [U7, if_neg (by omega), PC.frame o (by omega)]
  have up27 : ∀ o, o < s2.g.bo → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s2.g) o := fun o ho => by
    rw [up57 o (by omega), U5, if_neg (by omega), if_neg (by omega)]
  have hEN : ∀ v, entries v (mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
      (nexCond.laz.fork ++ [e2]) nexCond.laz.bond) =
      (aboutForks v nexCond.laz.fork ++ aboutForks v [e2]) ++ aboutBonds v nexCond.laz.bond := fun v => by
    simp [entries, Lazy.fork, Lazy.bond, aboutForks_append]
  have hEL : ∀ v, entries v (mk Sure.bunt [e2] []) = aboutForks v [e2] := fun v => by
    simp [entries, Lazy.fork, Lazy.bond, aboutBonds]
  have hECd : ∀ v, entries v nexCond.laz = aboutForks v nexCond.laz.fork ++ aboutBonds v nexCond.laz.bond :=
    fun _ => rfl
  -- the registers of the need handed back
  have hR7 : lazyRegs (mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
      (nexCond.laz.fork ++ [e2]) nexCond.laz.bond) =
      flattenNeed nexCond.laz.sure.ned ++ ((regsOf (aboutForks (A 0) nexCond.laz.fork) ++
        (lazyRegs nex0.laz ++ lazyRegs nex1.laz)) ++ regsOf (aboutBonds (A 0) nexCond.laz.bond)) := by
    rw [lazyRegs_eq]
    show flattenNeed nexCond.laz.sure.ned ++ (regsOf (aboutForks (A 0) (nexCond.laz.fork ++ [e2])) ++
      regsOf (aboutBonds (A 0) nexCond.laz.bond)) = _
    rw [aboutForks_append, regsOf_append, BF.regs_eq]
  have hmem7 : ∀ x, x ∈ lazyRegs (mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
      (nexCond.laz.fork ++ [e2]) nexCond.laz.bond) →
      x ∈ lazyRegs nexCond.laz ∨ x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz := by
    intro x hx
    rw [hR7] at hx
    rw [lazyRegs_eq]
    simp only [List.mem_append] at hx ⊢
    rcases hx with h | (h | h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr (Or.inr h))
  refine ⟨⟨hok7, by omega, by omega, up27, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- no soft call is closed
    intro h
    rw [hsf7e] at h
    have h5 := softC h
    rw [hsf5e] at h5
    exact h5
  · show s2.g.bo ≤ s6.g.bo
    omega
  · exact ⟨_, by show HoonMap.get (unpM s7.g) s6.g.bo = _; rw [U7, if_pos rfl], rfl⟩
  · -- the entries of the need handed back
    intro x hx
    rw [hEN] at hx
    simp only [List.mem_append] at hx
    have hC : ∀ x, x ∈ entries (A 0) nexCond.laz → (HoonMap.get (unpM s7.g) x.o).isSome = true ∧
        (s2.g.bo ≤ x.o ∨ x ∈ entries (A 0) nex0.laz ∨ x ∈ entries (A 0) nex1.laz) :=
      fun x hx => by
        have a := PC.ent x hx
        have b := unpM_lt PC.ok a.2
        refine ⟨?_, Or.inl (by omega)⟩
        rw [U7, if_neg (by omega)]; exact a.2
    rcases hx with (hx | hx) | hx
    · exact hC x (by simp [entries, hx])
    · rcases BF.blocks (A 0) x hx with h | h | h | h
      · refine ⟨?_, Or.inl (by omega)⟩
        rw [h, up57 _ (by omega), U5, if_neg (by omega), if_pos rfl]; rfl
      · refine ⟨?_, Or.inl (by omega)⟩
        rw [h, up57 _ (by omega), U5, if_pos rfl]; rfl
      · have a := B.e0 x h
        have b := unpM_lt B.ok a.2
        refine ⟨?_, Or.inr (Or.inl h)⟩
        rw [up27 _ b]; exact a.2
      · have a := B.e1 x h
        have b := unpM_lt B.ok a.2
        refine ⟨?_, Or.inr (Or.inr h)⟩
        rw [up27 _ b]; exact a.2
    · exact hC x (by simp [entries, hx])
  · -- its registers
    intro x hx
    rcases hmem7 x hx with h | h | h
    · have := PC.regs x h
      exact ⟨by omega, Or.inl (by omega)⟩
    · have := B.r0 x h
      exact ⟨by omega, Or.inr (Or.inl h)⟩
    · have := B.r1 x h
      exact ⟨by omega, Or.inr (Or.inr h)⟩
  · -- none twice
    rw [hR7]
    have h6 := PC.nodup
    rw [lazyRegs_eq] at h6
    refine nodup_mid h6 (List.nodup_append.2 ⟨B.nd0, B.nd1, fun a ha b hb e => B.apart a ha (by rw [e]; exact hb)⟩)
      (fun x hx h => ?_)
    have a := (PC.regs x (by rw [lazyRegs_eq]; exact h)).1
    have b : x < s2.g.re := by
      rcases List.mem_append.1 hx with h | h
      · exact (B.r0 x h).2
      · exact (B.r1 x h).2
    omega
  · -- none a proxy
    intro x hx
    rw [hc7]
    have old : x < s2.g.re → HoonMap.get s2.g.cond x = none → HoonMap.get s6.g.cond x = none := fun h1 h2 => by
      cases e : HoonMap.get s6.g.cond x with
      | none => rfl
      | some v =>
        rcases PC.cond x v e with h | h
        · rw [hc5, h2] at h; cases h
        · omega
    rcases hmem7 x hx with h | h | h
    · exact PC.ncond x h
    · exact old (B.r0 x h).2 (B.nc0 x h)
    · exact old (B.r1 x h).2 (B.nc1 x h)
  · -- the proxies
    intro k e h
    rw [hc7] at h
    rcases PC.cond k e h with h | h
    · rw [hc5] at h; exact Or.inl h
    · exact Or.inr ⟨by omega, h.2⟩
  · -- (RUN)
    intro hsf7 σ w subj rs fuel hW hN hRA hO hF hR hS HQ HR
    have hsf6 : softFree s6 = true := by rw [← hsf7e]; exact hsf7
    have hsf5 : softFree s5 = true := softC hsf6
    have hsf2 : softFree s2 = true := by rw [← hsf5e]; exact hsf5
    have bR := hN.ridersE_lt hok0
    have rR := hN.sure_lt
    have bF : ∀ x ∈ w.frames, x.o < s0.g.bo := fun x hx => (hW.frames x hx).1
    -- the copy block: the need of the test, the need of the branches riding
    have stepA : RunNex w s7 ⟨mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
          (nexCond.laz.fork ++ [e2]) nexCond.laz.bond, jmp0 s6.g.bo⟩ subj (riders s6.g.bo rs) =
        RunNex w s6 nexCond subj (riders nexCond.th.there ((mk Sure.bunt [e2] [], subj) :: rs)) := by
      have n1 : (entries subj (mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
          (nexCond.laz.fork ++ [e2]) nexCond.laz.bond)).filter (·.o == s6.g.bo) = [] :=
        filter_o_nil (fun x hx => by
          rw [hEN] at hx
          simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · have := ebCf _ _ hx; omega
          · have := ebP _ _ hx; omega
          · have := ebCb _ _ hx; omega)
      have n2 : (riders s6.g.bo rs).filter (·.o == s6.g.bo) = ridersS s6.g.bo rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s6.g.bo) = [] := filter_o_nil (fun x hx => by have := bF x hx; omega)
      have hne : ¬ s6.g.bo = nexCond.th.there := by omega
      have r0 : (riders s6.g.bo rs).filter (·.o == nexCond.th.there) =
          (ridersE rs).filter (·.o == nexCond.th.there) := riders_at_other _ _ rs (by omega)
      have hiiA : ((about subj s6.g.bo (mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
            (nexCond.laz.fork ++ [e2]) nexCond.laz.bond) ++ riders s6.g.bo rs) ++ w.frames).filter
            (·.o == nexCond.th.there) =
          (entries subj nexCond.laz).filter (·.o == nexCond.th.there) ++
            ((aboutForks subj [e2]).filter (·.o == nexCond.th.there) ++
              ((ridersE rs).filter (·.o == nexCond.th.there) ++ w.frames.filter (·.o == nexCond.th.there))) := by
        by_cases hx5 : nexCond.th.there < s2.g.bo + 2
        · have z1 : (aboutBonds subj nexCond.laz.bond).filter (·.o == nexCond.th.there) = [] :=
            filter_o_nil (fun y hy => by have := ebCb _ _ hy; omega)
          have z2 : (aboutForks subj nexCond.laz.fork).filter (·.o == nexCond.th.there) = [] :=
            filter_o_nil (fun y hy => by have := ebCf _ _ hy; omega)
          simp [List.filter_append, List.filter_cons, about_eq, hEN, hECd, sure_mk, r0, z1, z2, hne]
        · have z3 : (aboutForks subj [e2]).filter (·.o == nexCond.th.there) = [] :=
            filter_o_nil (fun y hy => by have := ebP _ _ hy; omega)
          simp [List.filter_append, List.filter_cons, about_eq, hEN, hECd, sure_mk, r0, z3, hne]
      have := Run_hop_need hsf6 hsf7 PC.ok (fun o ho => by rw [U7, if_neg (Nat.ne_of_lt ho)]) s6.g.bo
        nexCond.th.there bkC (by rw [U7, if_pos rfl, renBlob_hop _ _ PC.th_args]) hbkC hparC w w.frames subj
        nexCond.laz rs
        (about subj s6.g.bo (mk ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩
          (nexCond.laz.fork ++ [e2]) nexCond.laz.bond) ++ riders s6.g.bo rs)
        (about subj nexCond.th.there (mk Sure.bunt [e2] [])) []
        ((aboutForks subj [e2]).filter (·.o == nexCond.th.there))
        ⟨s6.g.bo, ⟨nexCond.laz.sure.ned, HoonSet.uni nexCond.laz.sure.lok HoonSet.empty⟩, subj⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, n1, n2, n3, sure_mk])
        (fun x hx => by cases hx)
        (fun m => by rw [uni_empty]; rfl)
        hiiA
        (fun m => by
          have e : (about subj nexCond.th.there (mk Sure.bunt [e2] [])).filter (·.o == nexCond.th.there) =
              ⟨nexCond.th.there, Sure.bunt, subj⟩ ::
                (aboutForks subj [e2]).filter (·.o == nexCond.th.there) := by
            simp [List.filter_cons, about_eq, hEL, sure_mk]
          rw [e, fills_cons, fillReq_bunt]; rfl)
        hRA
        (fun r hr e he x hx hx' => by
          have a := rR r hr x hx
          rw [List.mem_append] at he
          rcases he with he | he
          · have b := PC.ent_regs subj e (List.mem_filter.1 he).1 x hx'
            omega
          · rcases BF.req_regs subj e (List.mem_filter.1 he).1 x hx' with h | h
            · have := B.r0 x h; omega
            · have := B.r1 x h; omega)
        (fun x hx hxt m => by
          have r1 : (riders s6.g.bo rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nexCond.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have hne1 : ¬ s6.g.bo = x := by omega
          have hne2 : ¬ nexCond.th.there = x := fun e => hxt e.symm
          congr 1
          by_cases hx5 : x < s2.g.bo + 2
          · have z1 : (aboutBonds subj nexCond.laz.bond).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := ebCb _ _ hy; omega)
            have z2 : (aboutForks subj nexCond.laz.fork).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := ebCf _ _ hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, hEN, hEL, hECd, sure_mk, r1, r2, z1, z2, hne1,
              hne2]
          · have z3 : (aboutForks subj [e2]).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := ebP _ _ hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, hEN, hEL, hECd, sure_mk, r1, r2, z3, hne1,
              hne2])
      rw [RunNex_eta w s6 nexCond subj _ PC.th_args, riders_cons]
      exact this
    -- the block `yes`: the need of the yes branch, the entries of the other branch held by another frame
    have yesEq : Run w s5 (jmp0 s2.g.bo) (riders s2.g.bo ((mk Sure.bunt [e2] [], subj) :: rs)) =
        RunNex { w with frames := entries subj nex1.laz ++ w.frames } s2 nex0 subj
          (riders nex0.th.there rs) := by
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
    -- the block `nuh`: the need of the no branch, the entries of the other branch held by another frame
    have nuhEq : Run w s5 (jmp0 (s2.g.bo + 1)) (riders (s2.g.bo + 1) ((mk Sure.bunt [e2] [], subj) :: rs)) =
        RunNex { w with frames := entries subj nex0.laz ++ w.frames } s2 nex1 subj
          (riders nex1.th.there rs) := by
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
        refine ⟨fun x hx => by have := rP x hx; omega, fun y hy => ?_⟩
        rw [hEL] at hy
        rcases BF.blocks (A 0) y hy with h | h | h | h
        · rw [h, U5, if_neg (by omega), if_pos rfl]; rfl
        · rw [h, U5, if_pos rfl]; rfl
        · have a := B.e0 y h
          have b := unpM_lt B.ok a.2
          rw [U5, if_neg (by omega), if_neg (by omega)]; exact a.2
        · have a := B.e1 y h
          have b := unpM_lt B.ok a.2
          rw [U5, if_neg (by omega), if_neg (by omega)]; exact a.2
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
      EC hsf6 w subj ((mk Sure.bunt [e2] [], subj) :: rs) n hW5 hN5 hA5 (fun h => by cases h) hO hFp hRp hSp
    show RunSpec.blur (RunNex w s7 _ subj (riders s6.g.bo rs)) =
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

set_option maxHeartbeats 800000 in
/-- The case after its steps, where the size test is false: `Post` and `RunEq` of the `%6`.  The three runs `rp`,
`rq`, `rr` of the parts are any runs that have (RUN): the proof reads only `SixSteps` and the three hypotheses. -/
theorem six_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawG rq env code q) (hr : RunLawG rr env code r) (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) (hflat : Flat goal)
    (hok0 : StOK s0) (hG : GoalOK s0 goal) {nex1 : NextL LS} {s1 : GenSf TM} {nex0 : NextL LS} {s2 s5 : GenSf TM} {lazy : Lazy LS}
    {yes nuh : Nat} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps env.cod rp rq rr p goal region s0 nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM) (hcopy : liftS (copyL nexCond lazy) s6 = some (nex, s7)) :
    Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex := by
  obtain ⟨h1, h0, hmid, ha0, ha1, hl, hc⟩ := st
  obtain ⟨soft1, hrm⟩ := hr goal region s0 s1 nex1 h1 hflat
  obtain ⟨P1, E1⟩ := hrm hok0 hG
  have hG1 : GoalOK s1 goal := GoalOK.frame hok0 hG P1.frame
  obtain ⟨soft0, hqm⟩ := hq goal region s1 s2 nex0 h0 hflat
  obtain ⟨P0, E0⟩ := hqm P1.ok hG1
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
  have B : Branches s0 s2 nex0 nex1 :=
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
          · have := (P1.regs x hx).2; omega }
  obtain ⟨T, ET⟩ := six_tail env code rp p q r hp goal region region hok0 B hs5 hl hc nex s7 hcopy
  have hle27 := T.bo_le
  have hre27 := T.re_le
  refine ⟨⟨T.ok, by omega, by omega, ?_, T.th_args,
    Or.inl (by have := T.th_new; omega), T.th_blk, ?_, ?_, T.nodup, T.ncond, ?_⟩, ?_⟩
  · intro o ho
    rw [T.frame o (by omega), P0.frame o (by omega), P1.frame o ho]
  · intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨?_, a⟩
    rcases b with b | b | b
    · omega
    · have := (P0.ent x b).1; omega
    · exact (P1.ent x b).1
  · intro x hx
    obtain ⟨a, b⟩ := T.regs x hx
    refine ⟨?_, a⟩
    rcases b with b | b | b
    · omega
    · have := (P0.regs x b).1; omega
    · exact (P1.regs x b).1
  · intro k e h
    rcases T.cond k e h with h | h
    · rcases P0.cond k e h with h | h
      · rcases P1.cond k e h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inr ⟨by omega, h.2⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · -- (RUN)
    intro hsf7 σ w subj rs fuel hW hN hRA hDR hO hF hR hS
    have hsf2 : softFree s2 = true := T.soft hsf7
    have hsf1 : softFree s1 = true := soft0 hsf2
    have hsf0 : softFree s0 = true := soft1 hsf1
    refine ET hsf7 w subj rs fuel hW hN hRA hO hF hR hS ?_ ?_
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
        E0 hsf2 _ subj rs n hWq hN1 hRA hDR hO hFq hRq hSq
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
      exact E1 hsf1 w subj rs n hW hN hRA hDR hO hFr hRr hSr


/-- **(RUN) for `[%6 p q r]` toward a goal without a need, `mono` `|`**: from (RUN) for the three calls of `$`
(`RunLaw` of `p`, `q`, `r`), every call of `$` on `[%6 p q r]` toward `%done` or `%pick` takes the branch of
`+lazy-shut` (line 4280) or is as `RunLaw` says: it closes no soft call, and from a well-formed state it has `Post`
and `RunEq`. -/
theorem run_six_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLaw env snd code sup p) (hq : RunLaw env snd code sup q)
    (hr : RunLaw env snd code sup r) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    SixBig env snd sup p q r goal region s0 ∨
      ((softFree s7 = true → softFree s0 = true) ∧
        (StOK s0 → GoalOK s0 goal →
          Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex)) := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps env snd sup p q r goal region s0 s7 nex h hflat
  rcases hb with hb | hb
  · exact Or.inl ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩
  · refine Or.inr ⟨fun hsf => ?_, fun hok0 hG =>
      six_main env code _ _ _ p q r hp hq hr goal region s0 hflat hok0 hG st nex s7 hb⟩
    exact st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ st.h0 hflat).1 (hr _ _ _ _ _ st.h1 hflat).1
      (by rw [← softFree_congr (liftS_soft hb).1]; exact hsf)

/-! ## `mono` `&`

The case `[%6 *]` of `runLCHR` (`runLCX`, `CompRunLC.lean`) under a goal without a need is the text of the case of
`runLCS2` with every step on the code alone: the two differ in the size test of line 4280, where `+soft-less` reads
`soft.gen` at `mono` `|` and there is no soft call at `mono` `&` (`softLess noSoft`), and in nothing else.  So the
steps are read off again (`six_steps_H`) and the rest is `six_main`. -/

theorem liftS_bind {α β : Type} (x : CM TM α) (f : α → CM TM β) :
    liftS (x >>= f) = (liftS x >>= fun a => liftS (f a) : CMS TM β) := by
  funext s
  simp only [liftS, bind, StateT.bind]
  cases x s.g <;> rfl

/-- The size test of line 4280 is true, `mono` `&`. -/
def SixBigH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) : Prop :=
  ∃ nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6,
    SixSteps env.cod (runH env snd sup p) (runH env snd sup q) (runH env snd sup r) p goal region s0 nex1 s1
      nex0 s2 s5 yes nuh lazy nexCond s6 ∧
    lazyBig (softLess noSoft lazy) = true

/-- The case `[%6 p q r]` of the model at `mono` `&` under a goal without a need, step by step. -/
theorem six_steps_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6,
      SixSteps env.cod (runH env snd sup p) (runH env snd sup q) (runH env snd sup r) p goal region s0 nex1 s1
        nex0 s2 s5 yes nuh lazy nexCond s6 ∧
      (lazyBig (softLess noSoft lazy) = true ∨ liftS (copyL nexCond lazy) s6 = some (nex, s7)) := by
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
    refine ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hl', hc⟩, ?_⟩
    cases hbig : lazyBig (softLess noSoft lazy) with
    | true => exact Or.inl rfl
    | false => right; simpa [hbig] using h

/-- **(RUN) for `[%6 p q r]` toward a goal without a need, `mono` `&`**: as `run_six_flat`, for `runLCHR`. -/
theorem run_six_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLawH env snd code sup p) (hq : RunLawH env snd code sup q)
    (hr : RunLawH env snd code sup r) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    SixBigH env snd sup p q r goal region s0 ∨
      ((softFree s7 = true → softFree s0 = true) ∧
        (StOK s0 → GoalOK s0 goal →
          Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex)) := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps_H env snd sup p q r goal region s0 s7 nex h hflat
  rcases hb with hb | hb
  · exact Or.inl ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩
  · refine Or.inr ⟨fun hsf => ?_, fun hok0 hG =>
      six_main env code _ _ _ p q r hp hq hr goal region s0 hflat hok0 hG st nex s7 hb⟩
    exact st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ st.h0 hflat).1 (hr _ _ _ _ _ st.h1 hflat).1
      (by rw [← softFree_congr (liftS_soft hb).1]; exact hsf)

end Formalization.SkaModel.RunSpec
