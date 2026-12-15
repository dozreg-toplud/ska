import lemmas.Run.RunCopyLaw

/-! # (RUN) for `[%6 p q r]` toward a goal without a need (track RN1, 2026-12-15)

The case `[%6 *]` of `$` of `+run` for a goal `%done` or `%pick`, `mono` `|` (`runLCS2`) and `mono` `&`
(`runLCHR`), on the compiler of the lax join (the flat lazy need).

**`six_flat`**, **`six_flat_H`**: (RUN) for `[%6 p q r]` toward every goal without a need (`RunLawG`) from (RUN)
for `p`, `q` and `r`, with no other premise.

**`six_tail`**: the part of the case after its two branches, proved once for every goal; the case under
`[%next ..]` (`RunSixNext.lean`) reads it too.

The steps of the model:
* `nex-1`, `nex-0` from `$` on `r` and on `q` toward the goal itself.
* The blocks `yes` and `nuh`, empty hops to `then.nex-0` and `then.nex-1`, and the need of the fork
  (`sideNeed`): no sure part, and for each branch (`+side`) its sure need as the entry of its block (unless it
  asks for nothing) and its entries.
* `$` on `p` toward `[%pick yes nuh]`.  The need of the fork rides on that run.
* `(copy nex-cond lazy)`.  No block holds an entry of both needs, so `+copy-lazy` merges the sure needs only.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## `+copy` reading `sofp.gen` -/

theorem Twin.crash {α : Type} : Twin (crashS : CMS TM α) (fun _ => Option.none) :=
  ⟨SMono.crash, fun _ _ _ h _ => by cases h⟩

/-- The gate of the `spin` of `+copy-lazy` reading `sofp.gen` is the gate, in a state with no soft label. -/
theorem twin_mergeEntS (idx : TM (LazyEnt LS)) (e : LazyEnt LS) : Twin (mergeEntS idx e) (mergeEnt idx e) := by
  unfold mergeEntS mergeEnt
  cases HoonMap.get idx e.o with
  | none => exact Twin.pure e
  | some m => exact Twin.sofp e.o (Twin.lift _) (fun sp => SMono.crash)

theorem twin_mergeEntsS (idx : TM (LazyEnt LS)) : ∀ (l : List (LazyEnt LS)), Twin (mergeEntsS idx l) (mergeEnts idx l)
  | [] => Twin.pure []
  | e :: rest => Twin.bind (twin_mergeEntS idx e) fun e' => Twin.bind (twin_mergeEntsS idx rest) fun r =>
      Twin.pure (e' :: r)

/-- **`+copy` reading `sofp.gen` is `+copy`** in a state with no soft label. -/
theorem twin_copyLS (first : NextL LS) (second : Lazy LS) : Twin (copyLS first second) (copyL first second) := by
  unfold copyLS copyL
  refine Twin.bind (Twin.lift _) (fun o => Twin.bind ?_ (fun laz => Twin.pure _))
  unfold copyLazyLS copyLazyL
  refine Twin.bind (Twin.lift _) (fun p => ?_)
  obtain ⟨ned, ops⟩ := p
  refine Twin.bind (Twin.lift _) (fun _ => ?_)
  simp only
  split
  · exact Twin.pure _
  · split
    · exact Twin.pure _
    · split
      · exact Twin.crash
      · exact Twin.bind (twin_mergeEntsS _ _) (fun m => Twin.pure _)

/-- What a consumer reads off a twin: the step is the step of `CM`, lifted. -/
theorem Twin.toLift {α : Type} {f : CMS TM α} {f0 : CM TM α} (hT : Twin f f0) {s s' : GenSf TM} {a : α}
    (h : f s = some (a, s')) (hsf : softFree s' = true) (hok : StOK s) :
    softFree s = true ∧ liftS f0 s = some (a, s') := by
  obtain ⟨hsf0, h1, h2, h3⟩ := hT.use h hsf hok
  refine ⟨hsf0, ?_⟩
  unfold liftS
  rw [h3]
  obtain ⟨g', so, sp⟩ := s'
  simp only at h1 h2
  subst h1 h2
  rfl

/-! ## The state between the branches and the test -/

/-- The state after the blocks `yes` and `nuh` and their tags. -/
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
  exact ⟨b.nodrop, b.lab, b.acyc, b.defs, b.cond, b.uses, b.sofp⟩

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

/-! ## The need of the fork -/

/-- The need of the fork of two branches (`+side` twice, the fork named by the block of its yes branch): no sure
part; the sure need of each branch as the entry of its block, unless it asks for nothing, and the entries of the
branch. -/
def sideNeed (yes nuh : Nat) (l0 l1 : Lazy LS) : Lazy LS :=
  ⟨Sure.bunt, Lazy.side yes true yes l0 ++ Lazy.side yes false nuh l1⟩

theorem entries_side (v : Noun) (f : Form) (fk : Nat) (y : Bool) (o : Nat) (l : Lazy LS) :
    (Lazy.side fk y o l).map (fun e => (⟨e.o, e.sure, v, f⟩ : Req)) =
      (if sureEmpty l.sure then [] else [⟨o, l.sure, v, f⟩]) ++ entries v l f := by
  unfold Lazy.side entIf entries
  rw [List.map_append, List.map_map]
  by_cases h : sureEmpty l.sure = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- The requests of the entries of the need of the fork. -/
theorem entries_sideNeed (v : Noun) (f : Form) (yes nuh : Nat) (l0 l1 : Lazy LS) :
    entries v (sideNeed yes nuh l0 l1) f =
      ((if sureEmpty l0.sure then [] else [⟨yes, l0.sure, v, f⟩]) ++ entries v l0 f) ++
      ((if sureEmpty l1.sure then [] else [⟨nuh, l1.sure, v, f⟩]) ++ entries v l1 f) := by
  show (Lazy.side yes true yes l0 ++ Lazy.side yes false nuh l1).map _ = _
  rw [List.map_append, entries_side, entries_side]

theorem mem_sideNeed {v : Noun} {f : Form} {yes nuh : Nat} {l0 l1 : Lazy LS} {q : Req}
    (h : q ∈ entries v (sideNeed yes nuh l0 l1) f) :
    q = ⟨yes, l0.sure, v, f⟩ ∨ q ∈ entries v l0 f ∨ q = ⟨nuh, l1.sure, v, f⟩ ∨ q ∈ entries v l1 f := by
  rw [entries_sideNeed] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · exact Or.inl (List.mem_singleton.1 h)
    · exact Or.inr (Or.inl h)
  · rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.1 h)))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The blocks of the entries of the need of the fork. -/
theorem sideNeed_blocks {v : Noun} {f : Form} {yes nuh : Nat} {l0 l1 : Lazy LS} {q : Req}
    (h : q ∈ entries v (sideNeed yes nuh l0 l1) f) :
    q.o = yes ∨ q.o = nuh ∨ q ∈ entries v l0 f ∨ q ∈ entries v l1 f := by
  rcases mem_sideNeed h with h | h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Requests that do nothing, in front. -/
theorem reqEq_noop {pre E : List Req} (h : ∀ q ∈ pre, ∀ m, fillReq m q = some m) : ReqEq (pre ++ E) E := by
  intro x m
  rw [List.filter_append]
  exact fills_noop _ _ m (fun q hq => h q (List.mem_filter.1 hq).1)

theorem entIf_reqEq (o : Nat) (v : Noun) (f : Form) (l : Lazy LS) :
    ReqEq ((if sureEmpty l.sure then [] else [(⟨o, l.sure, v, f⟩ : Req)]) ++ entries v l f) (about v o l f) := by
  by_cases h : sureEmpty l.sure = true
  · rw [if_pos h, about_eq]
    exact (reqEq_noop (pre := [⟨o, l.sure, v, f⟩]) (E := entries v l f)
      (fun q hq m => by rw [List.mem_singleton.1 hq]; exact sureEmpty_noop _ h o v f m)).symm
  · rw [if_neg h]; exact ReqEq.refl _

/-- **The entries of the need of the fork do what the two needs do**, each sure need at the block of its
branch: a sure need that `+side` drops asks for nothing. -/
theorem side_reqEq (v : Noun) (f : Form) (yes nuh : Nat) (l0 l1 : Lazy LS) :
    ReqEq (entries v (sideNeed yes nuh l0 l1) f) (about v yes l0 f ++ about v nuh l1 f) := by
  rw [entries_sideNeed]
  exact ReqEq.append (entIf_reqEq yes v f l0) (entIf_reqEq nuh v f l1)

theorem entIf_regs (o : Nat) (l : Lazy LS) :
    regsOf ((if sureEmpty l.sure then [] else [(⟨o, l.sure, A 0, whole⟩ : Req)]) ++ entries (A 0) l whole) =
      lazyRegs l := by
  rw [lazyRegs_eq, regsOf_append]
  by_cases h : sureEmpty l.sure = true
  · rw [if_pos h]
    have hn : l.sure.ned = Need.none := by
      unfold sureEmpty at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    rw [hn]; rfl
  · rw [if_neg h]; simp [regsOf]

/-- The registers of the need of the fork are those of the two needs. -/
theorem sideNeed_regs (yes nuh : Nat) (l0 l1 : Lazy LS) :
    lazyRegs (sideNeed yes nuh l0 l1) = lazyRegs l0 ++ lazyRegs l1 := by
  rw [lazyRegs_eq, entries_sideNeed, regsOf_append, entIf_regs, entIf_regs]
  rfl

theorem mem_ents_o {l : Lazy LS} {x : Nat} (h : x ∈ l.ents.map (fun e => e.o)) :
    ∃ q ∈ entries (A 0) l whole, q.o = x := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩

/-! ## The steps of the model -/

/-- The steps between the branches and the test, as the model takes them. -/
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

/-- The steps of the case before `+copy`: the two branches, the blocks `yes` and `nuh`, the test. -/
structure SixSteps (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) (nex1 : NextL LS) (s1 : GenSf TM) (nex0 : NextL LS)
    (s2 s5 : GenSf TM) (yes nuh : Nat) (nexCond : NextL LS) (s6 : GenSf TM) : Prop where
  h1 : rr goal region s0 = some (nex1, s1)
  h0 : rq goal region s1 = some (nex0, s2)
  hmid : MidSteps nex0.th nex1.th region s2 s5 yes nuh
  ha0 : nex0.th.args = []
  ha1 : nex1.th.args = []
  hc : rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s5 = some (nexCond, s6)

/-- The steps close no soft call when the three calls close none. -/
theorem SixSteps.soft {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
    {goal : CGoalL LS} {region : List Nat} {s0 : GenSf TM} {nex1 : NextL LS} {s1 : GenSf TM} {nex0 : NextL LS}
    {s2 s5 : GenSf TM} {yes nuh : Nat} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps rp rq rr goal region s0 nex1 s1 nex0 s2 s5 yes nuh nexCond s6)
    (hp : softFree s6 = true → softFree s5 = true) (hq : softFree s2 = true → softFree s1 = true)
    (hr : softFree s1 = true → softFree s0 = true) : softFree s6 = true → softFree s0 = true :=
  fun h => hr (hq (by rw [← softFree_congr st.hmid.soft]; exact hp h))

/-- The case `[%6 p q r]` of the model under a goal without a need, step by step. -/
theorem six_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh nexCond s6,
      SixSteps (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) goal region s0 nex1 s1
        nex0 s2 s5 yes nuh nexCond s6 ∧
      copyLS nexCond (sideNeed yes nuh nex0.laz nex1.laz) s6 = some (nex, s7) := by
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
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    exact ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hc⟩, h⟩

/-- The same at `mono` `&` (`runLCHR`): the last step is `+copy` on the code alone. -/
theorem six_steps_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh nexCond s6,
      SixSteps (runH env snd sup p) (runH env snd sup q) (runH env snd sup r) goal region s0 nex1 s1
        nex0 s2 s5 yes nuh nexCond s6 ∧
      liftS (copyL nexCond (sideNeed yes nuh nex0.laz nex1.laz)) s6 = some (nex, s7) := by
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
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    exact ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hc⟩, h⟩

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
the fork, the test toward `[%pick yes nuh]`, `+copy`.  `six_tail` is that part, once, for the goals without a need
and for the goal `%next` (`+sect`). -/

/-- What the two branches hand to the rest of the case: the state `s2` after both, from the state `s0` the case
began in, and their two `next`s.  Their targets are blocks without parameters; their entries are at blocks made
since `s0` and their registers were made since `s0`; no register is in both needs, none twice in one, none is a
proxy; no entry of one need is at the target of the other or at the block of an entry of the other; both needs
are tidy and keep (LAXIN). -/
structure Branches (s0 s2 : GenSf TM) (nex0 nex1 : NextL LS) : Prop where
  ok : StOK s2
  bo_le : s0.g.bo ≤ s2.g.bo
  re_le : s0.g.re ≤ s2.g.re
  keep : ∀ o, (HoonMap.get (unpM s0.g) o).isSome = true → (HoonMap.get (unpM s2.g) o).isSome = true
  a0 : nex0.th.args = []
  a1 : nex1.th.args = []
  b0 : ∃ b, HoonMap.get (unpM s2.g) nex0.th.there = some b ∧ b.par = []
  b1 : ∃ b, HoonMap.get (unpM s2.g) nex1.th.there = some b ∧ b.par = []
  e0 : ∀ q ∈ entries (A 0) nex0.laz whole, s0.g.bo ≤ q.o ∧ (HoonMap.get (unpM s2.g) q.o).isSome = true
  e1 : ∀ q ∈ entries (A 0) nex1.laz whole, s0.g.bo ≤ q.o ∧ (HoonMap.get (unpM s2.g) q.o).isSome = true
  x01 : ∀ q ∈ entries (A 0) nex1.laz whole, q.o ≠ nex0.th.there
  x10 : ∀ q ∈ entries (A 0) nex0.laz whole, q.o ≠ nex1.th.there
  xe : ∀ q ∈ entries (A 0) nex0.laz whole, ∀ e ∈ entries (A 0) nex1.laz whole, q.o ≠ e.o
  r0 : ∀ x ∈ lazyRegs nex0.laz, s0.g.re ≤ x ∧ x < s2.g.re
  r1 : ∀ x ∈ lazyRegs nex1.laz, s0.g.re ≤ x ∧ x < s2.g.re
  nd0 : (lazyRegs nex0.laz).Nodup
  nd1 : (lazyRegs nex1.laz).Nodup
  apart : ∀ x ∈ lazyRegs nex0.laz, x ∉ lazyRegs nex1.laz
  nc0 : ∀ x ∈ lazyRegs nex0.laz, HoonMap.get s2.g.cond x = none
  nc1 : ∀ x ∈ lazyRegs nex1.laz, HoonMap.get s2.g.cond x = none
  tg0 : ∀ q ∈ entries (A 0) nex0.laz whole, (HoonMap.get s2.g.tags q.o).isSome = true
  tg1 : ∀ q ∈ entries (A 0) nex1.laz whole, (HoonMap.get s2.g.tags q.o).isSome = true
  t0 : Tidy nex0.laz
  t1 : Tidy nex1.laz
  l0 : laxOK nex0.laz = true
  l1 : laxOK nex1.laz = true

/-- What the rest of the case hands back, from the state `s2` after the branches to `s7` with `nex`.  An old
block that holds no entry of the needs of the branches has the same open code; a new proxy has a tag that ends
in the region or is the tag of the block of such an entry. -/
structure Tail (s2 s7 : GenSf TM) (nex0 nex1 : NextL LS) (region : List Nat) (nex : NextL LS) : Prop where
  ok : StOK s7
  bo_le : s2.g.bo ≤ s7.g.bo
  re_le : s2.g.re ≤ s7.g.re
  frame : ∀ o, o < s2.g.bo → (∀ q ∈ entries (A 0) nex0.laz whole, q.o ≠ o) →
    (∀ q ∈ entries (A 0) nex1.laz whole, q.o ≠ o) → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s2.g) o
  keep : ∀ o b, HoonMap.get (unpM s2.g) o = some b → ∃ b', HoonMap.get (unpM s7.g) o = some b' ∧ b'.par = b.par
  th_args : nex.th.args = []
  th_new : s2.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s7.g) nex.th.there = some b ∧ b.par = []
  ent : ∀ x ∈ entries (A 0) nex.laz whole, (HoonMap.get (unpM s7.g) x.o).isSome = true ∧
    (s2.g.bo ≤ x.o ∨ ∃ e, (e ∈ entries (A 0) nex0.laz whole ∨ e ∈ entries (A 0) nex1.laz whole) ∧ e.o = x.o)
  regs : ∀ x ∈ lazyRegs nex.laz, x < s7.g.re ∧ (s2.g.re ≤ x ∨ x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s7.g.cond x = none
  cond : ∀ k e, HoonMap.get s7.g.cond k = some e → HoonMap.get s2.g.cond k = some e ∨
    (s2.g.re ≤ k ∧ (region <:+ e.2 ∨
      ∃ q, (q ∈ entries (A 0) nex0.laz whole ∨ q ∈ entries (A 0) nex1.laz whole) ∧
        HoonMap.get s2.g.tags q.o = some e.2))
  tags : ∀ o t, o < s2.g.bo → HoonMap.get s2.g.tags o = some t → HoonMap.get s7.g.tags o = some t
  ent_tag : ∀ x ∈ entries (A 0) nex.laz whole, ∃ t, HoonMap.get s7.g.tags x.o = some t ∧
    (region <:+ t ∨ ∃ e, (e ∈ entries (A 0) nex0.laz whole ∨ e ∈ entries (A 0) nex1.laz whole) ∧ e.o = x.o)
  lax : laxOK nex.laz = true
  norm : NormA nex.laz
  keys : KeysOK nex.laz

theorem Branches.eb0 {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) (v : Noun)
    (f : Form) (q : Req) (hq : q ∈ entries v nex0.laz f) : s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := by
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := B.e0 q' hq'
  rw [ho] at this
  exact ⟨this.1, unpM_lt B.ok this.2⟩

theorem Branches.eb1 {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) (v : Noun)
    (f : Form) (q : Req) (hq : q ∈ entries v nex1.laz f) : s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := by
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := B.e1 q' hq'
  rw [ho] at this
  exact ⟨this.1, unpM_lt B.ok this.2⟩

theorem ent_lazyRegs {v : Noun} {l : Lazy LS} {f : Form} {q : Req} (hq : q ∈ entries v l f) :
    ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs l := fun x hx => by
  obtain ⟨q', hq', _, hs⟩ := entries_o hq
  exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)

/-- The need of the fork of the two branches is tidy and keeps (LAXIN). -/
theorem Branches.tidy {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) :
    Tidy (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) ∧
      laxOK (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) = true := by
  refine tidy_side s2.g.bo s2.g.bo (s2.g.bo + 1) B.t0 B.t1 B.l0 B.l1 ?_
  have lt0 : ∀ x ∈ nex0.laz.ents.map (fun e => e.o), x < s2.g.bo := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_ents_o hx
    exact (B.eb0 _ _ q hq).2
  have lt1 : ∀ x ∈ nex1.laz.ents.map (fun e => e.o), x < s2.g.bo := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_ents_o hx
    exact (B.eb1 _ _ q hq).2
  refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨fun h => Nat.lt_irrefl _ (lt0 _ h), keysOK_iff.1 B.t0.1⟩,
    List.nodup_cons.2 ⟨fun h => by have := lt1 _ h; omega, keysOK_iff.1 B.t1.1⟩, fun a ha b hb e => ?_⟩
  rcases List.mem_cons.1 ha with ha | ha
  · rcases List.mem_cons.1 hb with hb | hb
    · omega
    · have := lt1 _ hb; omega
  · rcases List.mem_cons.1 hb with hb | hb
    · have := lt0 _ ha; omega
    · obtain ⟨q, hq, rfl⟩ := mem_ents_o ha
      obtain ⟨q', hq', hqo⟩ := mem_ents_o hb
      exact B.xe q hq q' hq' (by rw [hqo]; exact e)

set_option maxHeartbeats 1600000 in
/-- **The blocks `yes` and `nuh`** of the state between the branches and the test (`sixMid`).  The run from
`yes` under the need of the fork and the riders is the run of the state after the branches from `then` of the yes
branch under its need and the riders, the entries of the no branch held by another frame; and the same from `nuh`
for the no branch.  All requests of the two needs are in one form `fb`. -/
theorem mid_runs {s0 s2 : GenSf TM} (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1)
    {rb : List Nat} {s5 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (hsf2 : softFree s2 = true)
    (hl5 : NoLabel s5) (w : World σ) (subj : Noun) (fb : Form)
    (rs : List Rider) (hN : NeedsOK s0 (rs.map (·.1))) (bF : ∀ x ∈ w.frames, x.o < s0.g.bo)
    (hRA : RidersApart rs) :
    (Run w s5 (jmp0 s2.g.bo)
        (riders s2.g.bo ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs)) =
        RunNex { w with frames := entries subj nex1.laz fb ++ w.frames } s2 nex0 subj fb
          (riders nex0.th.there rs)) ∧
    (Run w s5 (jmp0 (s2.g.bo + 1))
        (riders (s2.g.bo + 1) ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs)) =
        RunNex { w with frames := entries subj nex0.laz fb ++ w.frames } s2 nex1 subj fb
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
  have eb0 := B.eb0
  have eb1 := B.eb1
  have bR := hN.ridersE_lt hok0
  have rR := hN.sure_lt
  -- the requests of the need of the fork, each sure need at the block of its branch
  have hEq : ∀ t, ReqEq (riders t ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs))
      ([(⟨t, Sure.bunt, subj, fb⟩ : Req)] ++
        ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders t rs)) := fun t => by
    rw [riders_cons, about_eq]
    exact ReqEq.append (A := [(⟨t, Sure.bunt, subj, fb⟩ : Req)]) (ReqEq.refl _)
      (ReqEq.append (side_reqEq subj fb _ _ _ _) (ReqEq.refl _))
  have hb1 : (s2.g.bo + 1 == s2.g.bo) = false := by simp
  have hb2 : (s2.g.bo == s2.g.bo + 1) = false := by simp
  have y0 : (entries subj nex0.laz fb).filter (·.o == s2.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := eb0 _ _ x hx; omega)
  have y1 : (entries subj nex1.laz fb).filter (·.o == s2.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := eb1 _ _ x hx; omega)
  have n0 : (entries subj nex0.laz fb).filter (·.o == s2.g.bo + 1) = [] :=
    filter_o_nil (fun x hx => by have := eb0 _ _ x hx; omega)
  have n1 : (entries subj nex1.laz fb).filter (·.o == s2.g.bo + 1) = [] :=
    filter_o_nil (fun x hx => by have := eb1 _ _ x hx; omega)
  refine ⟨?_, ?_⟩
  · -- the block `yes`: the need of the yes branch, the entries of the other branch held by another frame
      rw [show jmp0 s2.g.bo = (⟨[], s2.g.bo⟩ : Jmp) from rfl, Run_reqEq hsf5 hl5 w _ (hEq s2.g.bo)]
      have n2 : (riders s2.g.bo rs).filter (·.o == s2.g.bo) = ridersS s2.g.bo rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s2.g.bo) = [] := filter_o_nil (fun x hx => by have := bF x hx; omega)
      have k1 : (entries subj nex1.laz fb).filter (·.o == nex0.th.there) = [] :=
        filter_o_nil (fun x hx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hx
          rw [← ho]; exact B.x01 q' hq')
      have r0 : (riders s2.g.bo rs).filter (·.o == nex0.th.there) =
          (ridersE rs).filter (·.o == nex0.th.there) := riders_at_other _ _ rs (by omega)
      have hne : ¬ s2.g.bo = nex0.th.there := by omega
      have hne' : ¬ s2.g.bo + 1 = nex0.th.there := by omega
      have := Run_hop_need hsf2 hsf5 hl5 B.ok
        (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)]) s2.g.bo nex0.th.there bk0
        (by rw [U5, if_neg (by omega), if_pos rfl, renBlob_hop _ _ ha0]) hbk0 hpar0 w
        (entries subj nex1.laz fb ++ w.frames) subj fb nex0.laz rs
        ([(⟨s2.g.bo, Sure.bunt, subj, fb⟩ : Req)] ++
          ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders s2.g.bo rs)) []
        [⟨s2.g.bo, Sure.bunt, subj, fb⟩] [] ⟨s2.g.bo, nex0.laz.sure, subj, fb⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, y0, y1, n2, n3, hb1])
        (fun x hx m => by rw [List.mem_singleton.1 hx]; exact fillReq_bunt m _ _ _)
        (fun m => rfl)
        (by simp [List.filter_append, List.filter_cons, about_eq, k1, r0, hne, hne'])
        (fun m => rfl)
        hRA
        (fun r hr e he x hx hx' => by
          rw [List.append_nil] at he
          have a := rR r hr x hx
          have b := B.r0 x (ent_lazyRegs (List.mem_filter.1 he).1 x hx')
          omega)
        (fun x hx hxt m => by
          have r1 : (riders s2.g.bo rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nex0.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have hne1 : ¬ s2.g.bo = x := by omega
          have hne1' : ¬ s2.g.bo + 1 = x := by omega
          have hne2 : ¬ nex0.th.there = x := fun e => hxt e.symm
          congr 1
          by_cases hx0 : x < s0.g.bo
          · have z1 : (entries subj nex1.laz fb).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb1 _ _ y hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, r1, r2, z1, hne1, hne1', hne2]
          · have z2 : (ridersE rs).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bR y hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, r1, r2, z2, hne1, hne1', hne2])
      rw [RunNex_eta _ s2 nex0 subj fb _ ha0]
      exact this
  · -- the block `nuh`: the need of the no branch, the entries of the other branch held by another frame
      rw [show jmp0 (s2.g.bo + 1) = (⟨[], s2.g.bo + 1⟩ : Jmp) from rfl,
        Run_reqEq hsf5 hl5 w _ (hEq (s2.g.bo + 1))]
      have n2 : (riders (s2.g.bo + 1) rs).filter (·.o == s2.g.bo + 1) = ridersS (s2.g.bo + 1) rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s2.g.bo + 1) = [] :=
        filter_o_nil (fun x hx => by have := bF x hx; omega)
      have k1 : (entries subj nex0.laz fb).filter (·.o == nex1.th.there) = [] :=
        filter_o_nil (fun x hx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hx
          rw [← ho]; exact B.x10 q' hq')
      have r0 : (riders (s2.g.bo + 1) rs).filter (·.o == nex1.th.there) =
          (ridersE rs).filter (·.o == nex1.th.there) := riders_at_other _ _ rs (by omega)
      have hne : ¬ s2.g.bo + 1 = nex1.th.there := by omega
      have hne' : ¬ s2.g.bo = nex1.th.there := by omega
      have := Run_hop_need hsf2 hsf5 hl5 B.ok
        (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)]) (s2.g.bo + 1)
        nex1.th.there bk1 (by rw [U5, if_pos rfl, renBlob_hop _ _ ha1]) hbk1 hpar1 w
        (entries subj nex0.laz fb ++ w.frames) subj fb nex1.laz rs
        ([(⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩ : Req)] ++
          ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++
            riders (s2.g.bo + 1) rs)) []
        [⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩] [] ⟨s2.g.bo + 1, nex1.laz.sure, subj, fb⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, n0, n1, n2, n3, hb2])
        (fun x hx m => by rw [List.mem_singleton.1 hx]; exact fillReq_bunt m _ _ _)
        (fun m => rfl)
        (by simp [List.filter_append, List.filter_cons, about_eq, k1, r0, hne, hne'])
        (fun m => rfl)
        hRA
        (fun r hr e he x hx hx' => by
          rw [List.append_nil] at he
          have a := rR r hr x hx
          have b := B.r1 x (ent_lazyRegs (List.mem_filter.1 he).1 x hx')
          omega)
        (fun x hx hxt m => by
          have r1 : (riders (s2.g.bo + 1) rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nex1.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have hne1 : ¬ s2.g.bo + 1 = x := by omega
          have hne1' : ¬ s2.g.bo = x := by omega
          have hne2 : ¬ nex1.th.there = x := fun e => hxt e.symm
          by_cases hx0 : x < s0.g.bo
          · have z0 : (entries subj nex0.laz fb).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb0 _ _ y hy; omega)
            have z1 : (entries subj nex1.laz fb).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb1 _ _ y hy; omega)
            congr 1
            simp [List.filter_append, List.filter_cons, about_eq, r1, r2, z0, z1, hne1, hne1', hne2]
          · have z2 : (ridersE rs).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bR y hy; omega)
            have z3 : w.frames.filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bF y hy; omega)
            have e1 : (([(⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩ : Req)] ++
                ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++
                  riders (s2.g.bo + 1) rs)) ++ w.frames).filter (·.o == x) =
                (entries subj nex0.laz fb).filter (·.o == x) ++ (entries subj nex1.laz fb).filter (·.o == x) := by
              simp [List.filter_append, List.filter_cons, about_eq, r1, z2, z3, hne1, hne1']
            have e2' : ((about subj nex1.th.there nex1.laz fb ++ ([] ++ riders nex1.th.there rs)) ++
                (entries subj nex0.laz fb ++ w.frames)).filter (·.o == x) =
                (entries subj nex1.laz fb).filter (·.o == x) ++ (entries subj nex0.laz fb).filter (·.o == x) := by
              simp [List.filter_append, List.filter_cons, about_eq, r2, z2, z3, hne2]
            rw [e1, e2']
            exact fills_swap _ _ m (fun a ha b hb y hy hy' =>
              B.apart y (ent_lazyRegs (List.mem_filter.1 ha).1 y hy) (ent_lazyRegs (List.mem_filter.1 hb).1 y hy')))
      rw [RunNex_eta _ s2 nex1 subj fb _ ha1]
      exact this

/-- **What `+copy` may assume at the last step**: the `next` of the test and the need of the fork, in the state
after the test. -/
theorem tail_copyPre {s0 s2 s5 s6 : GenSf TM} {nex0 nex1 nexCond : NextL LS} {region rb : List Nat}
    (B : Branches s0 s2 nex0 nex1) (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (hok5 : StOK s5)
    (PC : Post s5 s6 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region nexCond) :
    CopyPre s6 nexCond (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) := by
  have hb5 : s5.g.bo = s2.g.bo + 2 := by rw [hs5]; rfl
  have hr5 : s5.g.re = s2.g.re := by rw [hs5]; rfl
  have hc5 : s5.g.cond = s2.g.cond := by rw [hs5]; rfl
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have hle56 : s2.g.bo + 2 ≤ s6.g.bo := by have := PC.bo_le; omega
  have hre56 : s2.g.re ≤ s6.g.re := by have := PC.re_le; omega
  have eb0 := B.eb0
  have eb1 := B.eb1
  have ebC : ∀ v f q, q ∈ entries v nexCond.laz f → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo := fun v f q hq => by
    have := PC.ent_o v f q hq; omega
  have ebP : ∀ v f q, q ∈ entries v (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) f → q.o < s2.g.bo + 2 :=
    fun v f q hq => by
      rcases sideNeed_blocks hq with h | h | h | h
      · omega
      · omega
      · have := eb0 v f q h; omega
      · have := eb1 v f q h; omega
  have rP : ∀ x, x ∈ lazyRegs (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) →
      s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rw [sideNeed_regs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  have hL5 : ∀ y ∈ entries (A 0) (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) whole,
      (HoonMap.get (unpM s5.g) y.o).isSome = true := by
    intro y hy
    rcases sideNeed_blocks hy with h | h | h | h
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
        rw [sideNeed_regs]
        refine List.nodup_append.2 ⟨PC.nodup, List.nodup_append.2 ⟨B.nd0, B.nd1,
          fun a ha b hb e => B.apart a ha (by rw [e]; exact hb)⟩, fun a ha b hb e => ?_⟩
        have h1 := (PC.regs a ha).1
        have h2 : b < s2.g.re := by
          rcases List.mem_append.1 hb with h | h
          · exact (B.r0 b h).2
          · exact (B.r1 b h).2
        omega
      ncond := fun x hx => by
        rw [sideNeed_regs] at hx
        rcases List.mem_append.1 hx with h | h
        · exact old6 x (B.r0 x h).2 (B.nc0 x h)
        · exact old6 x (B.r1 x h).2 (B.nc1 x h)
      merge := MergeOK.of_apart (fun q hq e he => by
        have a := ebC _ _ q hq
        have b := ebP _ _ e he
        omega) (pairOK_of_noPNN _ _ trivial) PC.lax B.tidy.2 }

set_option maxHeartbeats 1600000 in
/-- **The rest of the case after its two branches**: the blocks `yes` and `nuh` (`sixMid`), the test `p` toward
`[%pick yes nuh]`, and `+copy` of the need of the fork, when no soft call is open at the end.  From (RUN) for
`p`: what is handed back (`Tail`), and (RUN) for the `%6` toward any goal, given what each branch does from its
`next` in the state `s2` with its requests in any form (the entries of the other branch held by another frame):
the reference of the branch, then the goal in the state `s0`. -/
theorem six_tail (env : CallEnv) (code : Bell → Option Nomm) (rp : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p q r : Nomm) (hp : RunLawG rp env code p) (goal : CGoalL LS) (region rb : List Nat) {s0 s2 : GenSf TM}
    (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) {s5 : GenSf TM}
    {nexCond : NextL LS} {s6 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb)
    (hc : rp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 = some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM) (hsf6 : softFree s6 = true)
    (hlast : StOK s6 →
      liftS (copyL nexCond (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz)) s6 = some (nex, s7))
    (hrb : region <:+ rb) :
    Tail s2 s7 nex0 nex1 region nex ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s0 (rs.map (·.1)) → NeedsOK s0 (rs.map (·.1)) → RidersApart rs →
      OracleOK w.O code env.need → Fits code (Nomm.n6 p q r) subj →
      (∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true) →
      (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true →
      (∀ n fb, fuel = n + 1 → (nommF libT (A 0) code n w.trace subj q).isSome = true →
        ∃ f', RunSpec.blur (RunNex { w with frames := entries subj nex1.laz fb ++ w.frames } s2 nex0 subj fb
          (riders nex0.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
          | some (Tone.zero v) => K w s0 goal v f' rs
          | x => x)) →
      (∀ n fb, fuel = n + 1 → (nommF libT (A 0) code n w.trace subj r).isSome = true →
        ∃ f', RunSpec.blur (RunNex { w with frames := entries subj nex0.laz fb ++ w.frames } s2 nex1 subj fb
          (riders nex1.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
          | some (Tone.zero v) => K w s0 goal v f' rs
          | x => x)) →
      ∃ f', (eqRUN w code fuel s0 s7 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds) := by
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
  obtain ⟨softC, hpm⟩ := hp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 s6 nexCond hc trivial
  obtain ⟨PC, EC⟩ := hpm hsf6 hok5 hG5 (StatPre.of_flat rfl)
  have hsf5 : softFree s5 = true := softC hsf6
  have hsf2 : softFree s2 = true := by rw [← hsf5e]; exact hsf5
  have hl5 : NoLabel s5 := hok5.noLabel hsf5
  have hlast' := hlast PC.ok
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
  have eb0 := B.eb0
  have eb1 := B.eb1
  have ebC : ∀ v f q, q ∈ entries v nexCond.laz f → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo := fun v f q hq => by
    have := PC.ent_o v f q hq; omega
  have rP : ∀ x, x ∈ lazyRegs (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) →
      s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rw [sideNeed_regs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  have rPm : ∀ x, x ∈ lazyRegs (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) →
      x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz := fun x hx => by
    rw [sideNeed_regs] at hx
    exact List.mem_append.1 hx
  -- the need of the fork in the state before the test, and after it
  have entL : ∀ v f q, q ∈ entries v (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) f →
      q.o = s2.g.bo ∨ q.o = s2.g.bo + 1 ∨ q ∈ entries v nex0.laz f ∨ q ∈ entries v nex1.laz f :=
    fun v f q hq => sideNeed_blocks hq
  have hL5 : ∀ y ∈ entries (A 0) (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) whole,
      (HoonMap.get (unpM s5.g) y.o).isSome = true := by
    intro y hy
    rcases entL _ _ y hy with h | h | h | h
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
  have CP : CopyPre s6 nexCond (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) :=
    tail_copyPre B hs5 hok5 PC
  have L := copy_law hlast' hsf6 PC.ok CP
  have TY := copyPost_tidy hlast' ⟨PC.keys, PC.norm⟩ B.tidy.1 PC.lax B.tidy.2
  have hle67 : s6.g.bo ≤ s7.g.bo := L.bo_le
  have hre67 : s6.g.re ≤ s7.g.re := L.re_le
  have hth7 : s6.g.bo ≤ nex.th.there := L.th_new
  refine ⟨⟨L.ok, by omega, by omega, ?_, ?_, L.th_args, by omega, L.th_blk, ?_, ?_, L.nodup, L.ncond, ?_, ?_, ?_,
    TY.2, TY.1.2, TY.1.1⟩, ?_⟩
  · -- frame
    intro o ho hn0 hn1
    rw [L.frame o (by omega) (fun q hq => by
        rcases entL _ _ q hq with h | h | h | h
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
    · have := ebC _ _ e he
      exact Or.inl (by omega)
    · rcases entL _ _ e he with h | h | h | h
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
    · exact Or.inr (rPm x h)
  · -- the proxies
    intro k e h
    rcases L.cond k e h with h | ⟨hk, q, hq, htag⟩
    · rcases PC.cond k e h with h | h
      · rw [hc5] at h; exact Or.inl h
      · exact Or.inr ⟨by omega, Or.inl h.2⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rcases entL _ _ q hq with ho | ho | h0 | h1
      · rw [ho, tagY] at htag
        exact Or.inl (by rw [← Option.some.inj htag]; exact hrb)
      · rw [ho, tagN] at htag
        exact Or.inl (by rw [← Option.some.inj htag]; exact hrb)
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg0 q h0)
        have h6 := tag26 q.o t (eb0 _ _ q h0).2 ht
        rw [h6] at htag
        exact Or.inr ⟨q, Or.inl h0, by rw [ht]; exact htag⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg1 q h1)
        have h6 := tag26 q.o t (eb1 _ _ q h1).2 ht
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
    · rcases entL _ _ e he with ho | ho | h0 | h1
      · exact ⟨rb, by rw [ho]; exact tagY, Or.inl hrb⟩
      · exact ⟨rb, by rw [ho]; exact tagN, Or.inl hrb⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg0 e h0)
        exact ⟨t, tag26 e.o t (eb0 _ _ e h0).2 ht, Or.inr ⟨e, Or.inl h0, rfl⟩⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (B.tg1 e h1)
        exact ⟨t, tag26 e.o t (eb1 _ _ e h1).2 ht, Or.inr ⟨e, Or.inr h1, rfl⟩⟩
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hO hF hR hS HQ HR
    have bR := hN.ridersE_lt hok0
    have rR := hN.sure_lt
    have bF : ∀ x ∈ w.frames, x.o < s0.g.bo := fun x hx => (hW.frames x hx).1
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s0.g.re := fun l hl => (hN l hl).1
    -- the last step: the need of the test, the need of the fork riding, both in one form
    have hW6 : WOld w s6 (nexCond.laz :: sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz :: rs.map (·.1)) := by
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
    have hRA6 : RidersApart ((nexCond.laz, A 0, whole) ::
        (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, A 0, whole) :: rs) :=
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
    obtain ⟨fc, stepA⟩ := L.run w subj f rs hW6 hN6 hRA6
    -- the blocks `yes` and `nuh`
    obtain ⟨yesEq, nuhEq⟩ := mid_runs hok0 B hs5 hsf2 hl5 w subj fc rs hN bF hRA
    -- the premises of the call on the test
    obtain ⟨Pp, fa, hA, hPs⟩ := hF
    obtain ⟨⟨_, hAp⟩, _, _⟩ := annot_six hA rfl
    have hFp : Fits code p subj := ⟨Pp, _, hAp, hPs⟩
    have hRp : ∀ x ∈ (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs,
        ridesOn env.cod p x.1 x.2.1 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]
        show (hasParts Sure.bunt subj || _) = true
        simp [hasParts, fillReq_bunt]
      · exact ridesOn_sub env.cod _ p x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).1) (hR x hx)
    have hW5 : WOld w s5 (((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs).map (·.1)) := by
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
    have hN5 : NeedsOK s5 (((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs).map (·.1)) := by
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
    have hA5 : RidersApart ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs) :=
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
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNex w s6 nexCond subj fc
          (riders nexCond.th.there ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) => K w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
              ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs)
          | x => x) :=
      EC w subj ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs) n fc hW5 hN5 hA5
        (fun h => by cases h) hO hFp hRp hSp
    have lhsE : RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) => K w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
              ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs)
          | x => x) := by
      rw [← hpE]
      congr 1
    cases hpv : nommF libT (A 0) code n w.trace subj p with
    | none => rw [hpv] at hSp; cases hSp
    | some tp =>
      rw [hpv] at hS lhsE
      cases tp with
      | zero v =>
        simp only [tbind] at hS
        by_cases hv0 : v = A 0
        · subst hv0
          have hSq : (nommF libT (A 0) code n w.trace subj q).isSome = true := hS
          obtain ⟨f', hq⟩ := HQ n fc rfl hSq
          refine ⟨f', ?_⟩
          show RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) with
              | some (Tone.zero v) => K w s0 goal v f' rs
              | x => x)
          rw [lhsE, hn6, hpv]
          show RunSpec.blur (Run w s5 (jmp0 s2.g.bo)
              (riders s2.g.bo ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs))) =
            RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
              | some (Tone.zero v) => K w s0 goal v f' rs
              | x => x)
          rw [yesEq]
          exact hq
        · by_cases hv1 : v = A 1
          · subst hv1
            have hSr : (nommF libT (A 0) code n w.trace subj r).isSome = true := hS
            obtain ⟨f', hr⟩ := HR n fc rfl hSr
            refine ⟨f', ?_⟩
            show RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) with
                | some (Tone.zero v) => K w s0 goal v f' rs
                | x => x)
            rw [lhsE, hn6, hpv]
            show RunSpec.blur (Run w s5 (jmp0 (s2.g.bo + 1))
                (riders (s2.g.bo + 1) ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs))) =
              RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
                | some (Tone.zero v) => K w s0 goal v f' rs
                | x => x)
            rw [nuhEq]
            exact hr
          · have hK : K w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
                ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs) =
                some (Tone.two w.trace) := by
              simp only [K, hv0, hv1, if_false, crash]
            refine ⟨whole, ?_⟩
            show RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) with
                | some (Tone.zero v) => K w s0 goal v whole rs
                | x => x)
            rw [lhsE, hn6, hpv]
            show RunSpec.blur (K w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
                ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs)) = _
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
      | _ =>
        refine ⟨whole, ?_⟩
        show RunSpec.blur (RunNex w s7 nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) with
            | some (Tone.zero v) => K w s0 goal v whole rs
            | x => x)
        rw [lhsE, hn6, hpv]
        rfl

/-! ## The case under a goal without a need -/

theorem Flat.needs {goal : CGoalL LS} (h : Flat goal) : goalNeeds goal = [] := by
  cases goal with
  | next laz th => cases h
  | done => rfl
  | pick z o => rfl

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
  have eb0 : ∀ v f q, q ∈ entries v nex0.laz f → s1.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v f q hq => P0.ent_o v f q hq
  have eb1 : ∀ v f q, q ∈ entries v nex1.laz f → s0.g.bo ≤ q.o ∧ q.o < s1.g.bo := fun v f q hq => P1.ent_o v f q hq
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
      x01 := fun x hx => by have := eb1 _ _ x hx; omega
      x10 := fun x hx => by have := eb0 _ _ x hx; omega
      xe := fun x hx e he => by have := eb0 _ _ x hx; have := eb1 _ _ e he; omega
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
        rw [P0.tags _ t (eb1 _ _ x hx).2 ht]; rfl
      t0 := ⟨P0.keys, P0.norm⟩
      t1 := ⟨P1.keys, P1.norm⟩
      l0 := P0.lax
      l1 := P1.lax }

set_option maxHeartbeats 800000 in
/-- The case after its steps, when no soft call is open at the end: `Post` and `RunEq` of the `%6`.  The three
runs `rp`, `rq`, `rr` of the parts are any runs that have (RUN): the proof reads only `SixSteps`, the last step
and the three hypotheses. -/
theorem six_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawG rq env code q) (hr : RunLawG rr env code r) (goal : CGoalL LS) (region : List Nat)
    (s0 : GenSf TM) (hflat : Flat goal) (hok0 : StOK s0) (hG : GoalOK s0 goal) {nex1 : NextL LS} {s1 : GenSf TM}
    {nex0 : NextL LS} {s2 s5 : GenSf TM} {yes nuh : Nat} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps rp rq rr goal region s0 nex1 s1 nex0 s2 s5 yes nuh nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM) (hsf6 : softFree s6 = true)
    (hlast : StOK s6 → liftS (copyL nexCond (sideNeed yes nuh nex0.laz nex1.laz)) s6 = some (nex, s7)) :
    Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex := by
  obtain ⟨h1, h0, hmid, ha0, ha1, hc⟩ := st
  have hsf2 : softFree s2 = true := by
    rw [← softFree_congr hmid.soft]; exact (hp _ _ _ _ _ hc trivial).1 hsf6
  obtain ⟨soft0, hqm⟩ := hq goal region s1 s2 nex0 h0 hflat
  have hsf1 : softFree s1 = true := soft0 hsf2
  obtain ⟨soft1, hrm⟩ := hr goal region s0 s1 nex1 h1 hflat
  have hsf0 : softFree s0 = true := soft1 hsf1
  obtain ⟨P1, E1⟩ := hrm hsf1 hok0 hG (StatPre.of_flat hflat.needs)
  have hG1 : GoalOK s1 goal := GoalOK.frame hok0 hG P1.frame
  obtain ⟨P0, E0⟩ := hqm hsf2 P1.ok hG1 (StatPre.of_flat hflat.needs)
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
  have eb0 : ∀ v f q, q ∈ entries v nex0.laz f → s1.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v f q hq => P0.ent_o v f q hq
  have eb1 : ∀ v f q, q ∈ entries v nex1.laz f → s0.g.bo ≤ q.o ∧ q.o < s1.g.bo := fun v f q hq => P1.ent_o v f q hq
  have B : Branches s0 s2 nex0 nex1 := branches_flat hok0 hG P1 P0
  obtain ⟨T, ET⟩ := six_tail env code rp p q r hp goal region region hok0 B hs5 hc nex s7 hsf6 hlast
    (List.suffix_refl _)
  have hle27 := T.bo_le
  have hre27 := T.re_le
  refine ⟨⟨T.ok, by omega, by omega, ?_, T.th_args,
    Or.inl (by have := T.th_new; omega), T.th_blk, ?_, ?_, T.nodup, T.ncond, ?_, ?_, ?_, T.lax, T.norm, T.keys⟩,
    ?_⟩
  · intro o ho
    rw [T.frame o (by omega) (fun q hq => by have := eb0 _ _ q hq; omega)
      (fun q hq => by have := eb1 _ _ q hq; omega), P0.frame o (by omega), P1.frame o ho]
  · intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨?_, a⟩
    rcases b with b | ⟨e, he | he, heo⟩
    · omega
    · have := eb0 _ _ e he; omega
    · have := eb1 _ _ e he; omega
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
      rw [P0.tags _ t (eb1 _ _ q hq).2 ht] at htag
      exact Or.inr ⟨by omega, by rw [← Option.some.inj htag]; exact hreg⟩
  · intro o t ho h
    exact T.tags o t (by omega) (P0.tags o t (by omega) (P1.tags o t ho h))
  · intro x hx
    obtain ⟨t, ht, h⟩ := T.ent_tag x hx
    refine ⟨t, ht, ?_⟩
    rcases h with h | ⟨e, he | he, heo⟩
    · exact h
    · obtain ⟨t0, ht0, hreg⟩ := P0.ent_tag e he
      have h7 := T.tags e.o t0 (eb0 _ _ e he).2 ht0
      rw [heo, ht] at h7
      rw [Option.some.inj h7]; exact hreg
    · obtain ⟨t1, ht1', hreg⟩ := P1.ent_tag e he
      have h7 := T.tags e.o t1 (by have := eb1 _ _ e he; omega) (P0.tags _ t1 (eb1 _ _ e he).2 ht1')
      rw [heo, ht] at h7
      rw [Option.some.inj h7]; exact hreg
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hDR hO hF hR hS
    refine ET w subj rs fuel f hW hN hRA hO hF hR hS ?_ ?_
    · -- the yes branch
      intro n fb _ hSq
      -- what the goal does is the same in the state before the no branch
      have Kq : ∀ v' f', K { w with frames := entries subj nex1.laz fb ++ w.frames } s1 goal v' f' rs =
          K w s0 goal v' f' rs := by
        intro v' f'
        cases goal with
        | next laz th => cases hflat
        | done => rfl
        | pick z o =>
          obtain ⟨_, _, ⟨bz, hbz, _⟩, ⟨bo, hbo, _⟩⟩ := hG
          have hz : z.there < s0.g.bo := unpM_lt hok0 (by rw [hbz]; rfl)
          have ho' : o.there < s0.g.bo := unpM_lt hok0 (by rw [hbo]; rfl)
          have fr : ∀ (t : Jmp), t.there < s0.g.bo →
              Run { w with frames := entries subj nex1.laz fb ++ w.frames } s1 t (riders t.there rs) =
                Run w s0 t (riders t.there rs) := fun t ht =>
            Run_frame hsf0 hsf1 (P1.ok.noLabel hsf1) hok0 P1.frame w
              { w with frames := entries subj nex1.laz fb ++ w.frames } rfl rfl rfl rfl _ _ (fun x hx m => by
              have z1 : (entries subj nex1.laz fb).filter (·.o == x) = [] :=
                filter_o_nil (fun y hy => by have := eb1 _ _ y hy; omega)
              rw [List.filter_append, List.filter_append, List.filter_append, z1, List.nil_append]) t ht
          simp only [K, fr z hz, fr o ho', crash]
      obtain ⟨Pp, fa, hA, hPs⟩ := hF
      obtain ⟨_, ⟨_, hAq⟩, _⟩ := annot_six hA rfl
      have hFq : Fits code q subj := ⟨Pp, _, hAq, hPs⟩
      have hRq : ∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true := fun x hx =>
        ridesOn_sub env.cod _ q x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).2.1) (hR x hx)
      have hWq : WOld ({ w with frames := entries subj nex1.laz fb ++ w.frames } : World σ) s1
          (rs.map (·.1)) := by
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
      obtain ⟨f', hqE⟩ : ∃ f', RunSpec.blur (RunNex { w with frames := entries subj nex1.laz fb ++ w.frames }
            s2 nex0 subj fb (riders nex0.th.there rs)) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
            | some (Tone.zero v) => K { w with frames := entries subj nex1.laz fb ++ w.frames } s1 goal v f' rs
            | x => x) :=
        E0 _ subj rs n fb hWq hN1 hRA hDR hO hFq hRq hSq
      refine ⟨f', ?_⟩
      rw [hqE]
      cases nommF libT (A 0) code n w.trace subj q with
      | none => rfl
      | some tq =>
        cases tq with
        | zero v' => show RunSpec.blur (K _ s1 goal v' f' rs) = RunSpec.blur (K w s0 goal v' f' rs); rw [Kq]
        | _ => rfl
    · -- the no branch: the entries of the yes branch are at blocks made after it
      intro n fb _ hSr
      obtain ⟨Pp, fa, hA, hPs⟩ := hF
      obtain ⟨_, _, ⟨_, hAr⟩⟩ := annot_six hA rfl
      have hFr : Fits code r subj := ⟨Pp, _, hAr, hPs⟩
      have hRr : ∀ x ∈ rs, ridesOn env.cod r x.1 x.2.1 = true := fun x hx =>
        ridesOn_sub env.cod _ r x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).2.2) (hR x hx)
      have tr : RunNex { w with frames := entries subj nex0.laz fb ++ w.frames } s2 nex1 subj fb
            (riders nex1.th.there rs) = RunNex w s1 nex1 subj fb (riders nex1.th.there rs) :=
        Run_frame hsf1 hsf2 (P0.ok.noLabel hsf2) P1.ok P0.frame w
          { w with frames := entries subj nex0.laz fb ++ w.frames } rfl rfl rfl
          rfl _ _ (fun x hx m => by
          have z1 : (entries subj nex0.laz fb).filter (·.o == x) = [] :=
            filter_o_nil (fun y hy => by have := eb0 _ _ y hy; omega)
          simp only [List.filter_append, z1, List.nil_append]) nex1.th ht1
      rw [tr]
      exact E1 w subj rs n fb hW hN hRA hDR hO hFr hRr hSr

/-- **(RUN) for `[%6 p q r]` toward every goal without a need, `mono` `|`**, from (RUN) for `p`, `q` and `r`
toward the goals without a need. -/
theorem six_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLaw env snd code sup p) (hq : RunLaw env snd code sup q)
    (hr : RunLaw env snd code sup r) : RunLaw env snd code sup (Nomm.n6 p q r) := by
  intro goal region s0 s7 nex h hflat
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6, st, hb⟩ :=
    six_steps env snd sup p q r goal region s0 s7 nex h hflat
  have hsf6 : softFree s7 = true → softFree s6 = true := fun hsf => (twin_copyLS _ _).1 _ _ _ hb hsf
  refine ⟨fun hsf => st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ st.h0 hflat).1
    (hr _ _ _ _ _ st.h1 hflat).1 (hsf6 hsf), fun hsf hok hG _ => ?_⟩
  exact six_main env code _ _ _ p q r hp hq hr goal region s0 hflat hok hG st nex s7 (hsf6 hsf)
    (fun hok6 => ((twin_copyLS _ _).toLift hb hsf hok6).2)

/-- **The same at `mono` `&`** (`runLCHR`). -/
theorem six_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLawH env snd code sup p) (hq : RunLawH env snd code sup q)
    (hr : RunLawH env snd code sup r) : RunLawH env snd code sup (Nomm.n6 p q r) := by
  intro goal region s0 s7 nex h hflat
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6, st, hb⟩ :=
    six_steps_H env snd sup p q r goal region s0 s7 nex h hflat
  have hsf6 : softFree s7 = true → softFree s6 = true := fun hsf => by
    rw [← softFree_congr (liftS_soft hb).1]; exact hsf
  refine ⟨fun hsf => st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ st.h0 hflat).1
    (hr _ _ _ _ _ st.h1 hflat).1 (hsf6 hsf), fun hsf hok hG _ => ?_⟩
  exact six_main env code _ _ _ p q r hp hq hr goal region s0 hflat hok hG st nex s7 (hsf6 hsf) (fun _ => hb)

end Formalization.SkaModel.RunSpec
