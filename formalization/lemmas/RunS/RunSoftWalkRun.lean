import lemmas.RunS.RunSoftEmitFlagSeg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The run law of `+soft-walk-emit` and of `+soft-walks` (Hoon lines 5878, 5862)

Track RL2, run two (Fable 5.2, 2026-12-20): step 1 of the debt (WALK-LAW) of the Hoon round of 2026-12-20.

Since the round `+soft-cons` hands on a noun of `tom` WALKED along the callee's need where that need has a part
with nothing in it: the blocks of `+soft-walk-emit` (`softWalkM` of `lemmas/Run/Model/Ska/CoerceSoft.lean`) run
in front of the block of the ops of `+soft-cons`.  Here:

* `walkN n k v`, the meaning of a walk on nouns, is of `RunSoftEmitCons.lean` (with `subjectOfW`, the subject
  of the cold path with every part handed on walked).
* `soft_walk_run`: the blocks of `softWalkM src ned k res nxt` run from the block it produces to `nxt`, put
  `walkN ned k x` into `res` where `x` is the noun in `src`, crash nowhere, call nothing, and keep every other
  register below the old `re-gen`.
* `soft_walks_run`: the same for the fold `softWalksM` over the walks of one soft call.

No block is named by an offset from `bo-gen`: a law that has `softWalksM wal fail0` from a state `s` to `(fail,
s')` reads the head `fail` and the exit `fail0` off that equation.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The text of `+soft-walk-emit` -/

/-- Where no part of the need has nothing `+soft-walk-emit` makes no block. -/
theorem softWalkM_whole (src : Nat) (ned : Need) (k : Sock) (res nxt : Nat) (h : needHasNone ned = false) :
    (softWalkM src ned k res nxt : CM TM Nat) = pure nxt := by
  rw [softWalkM.eq_def]
  simp [h]

/-- `+soft-walk-emit` at a need with nothing in it. -/
theorem softWalkM_none (src : Nat) (c : Cape) (d : Noun) (res nxt : Nat) :
    (softWalkM src Need.none (Sock.mk c d) res nxt : CM TM Nat) =
      emit ⟨[], [Pole.imm d res], Termin.hop (jmp0 nxt)⟩ := by
  rw [softWalkM.eq_def]
  simp [needHasNone]

/-- `+soft-walk-emit` at a pair with a part that has nothing in it. -/
theorem softWalkM_pair (src : Nat) (h t : Need) (k : Sock) (res nxt : Nat)
    (hn : needHasNone (Need.pair h t) = true) :
    (softWalkM src (Need.pair h t) k res nxt : CM TM Nat) = (do
      let mer ← emit ⟨[res], [], Termin.hop (jmp0 nxt)⟩
      let atm ← emit ⟨[], [], Termin.hop ⟨[some src], mer⟩⟩
      let rh ← re
      let rt ← re
      let ph ← (if needHasNone h then re else pure rh : CM TM Nat)
      let pt ← (if needHasNone t then re else pure rt : CM TM Nat)
      let c ← re
      let con ← emit ⟨[], [Pole.con ph pt c], Termin.hop ⟨[some c], mer⟩⟩
      let wt ← softWalkM rt t (So.tel k) pt con
      let wh ← softWalkM rh h (So.hed k) ph wt
      let cel ← emit ⟨[], (if h = Need.none then [] else [Pole.hed src rh]) ++
        (if t = Need.none then [] else [Pole.tal src rt]), Termin.hop (jmp0 wh)⟩
      emit ⟨[], [], Termin.clq src (jmp0 cel) (jmp0 atm)⟩) := by
  rw [softWalkM.eq_def]
  simp [hn]

/-! ## 2. The blocks of a walk, one step each -/

/-- The block `[~ ~[[%imm d r]] %hop j]` entered without arguments, no request at it. -/
theorem blockStep_imm1 (O : Oracle σ) (scry : Noun) (d : Noun) (r : Nat) (j : Jmp) (st : σ) (m : Regs)
    (tr : Trace) (t : Nat) :
    blockStep O scry ⟨[], [Pole.imm d r], Termin.hop j⟩ [] st m tr ⟨[], t⟩ =
      some (.inr (st, HoonMap.put m r (some d), tr, j)) := by
  simp [blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, store]

/-- The block `[~ ~[[%con h t d]] %hop j]` entered without arguments, no request at it. -/
theorem blockStep_con1 (O : Oracle σ) (scry : Noun) (h t d : Nat) (j : Jmp) (st : σ) (m : Regs) (tr : Trace)
    (lab : Nat) (a b : Noun) (hh : read h m = some a) (ht : read t m = some b) :
    blockStep O scry ⟨[], [Pole.con h t d], Termin.hop j⟩ [] st m tr ⟨[], lab⟩ =
      some (.inr (st, HoonMap.put m d (some (Noun.cell a b)), tr, j)) := by
  simp [blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, store, hh, ht]

/-- What the block of the cell branch of a walk leaves: the halves that the need has something for. -/
def celStore (h t : Need) (rh rt : Nat) (a b : Noun) (m : Regs) : Regs :=
  if t = Need.none then (if h = Need.none then m else HoonMap.put m rh (some a))
  else HoonMap.put (if h = Need.none then m else HoonMap.put m rh (some a)) rt (some b)

theorem celStore_out (h t : Need) (rh rt : Nat) (a b : Noun) (m : Regs) (y : Nat) (h1 : y ≠ rh) (h2 : y ≠ rt) :
    HoonMap.get (celStore h t rh rt a b m) y = HoonMap.get m y := by
  unfold celStore
  by_cases e1 : h = Need.none <;> by_cases e2 : t = Need.none <;> simp [e1, e2, HoonMap.get_put, h1, h2]

theorem celStore_hed (h t : Need) (rh rt : Nat) (a b : Noun) (m : Regs) (e1 : h ≠ Need.none) (hne : rh ≠ rt) :
    read rh (celStore h t rh rt a b m) = some a := by
  unfold celStore
  by_cases e2 : t = Need.none <;> simp [e1, e2, read, HoonMap.get_put, hne]

theorem celStore_tal (h t : Need) (rh rt : Nat) (a b : Noun) (m : Regs) (e2 : t ≠ Need.none) :
    read rt (celStore h t rh rt a b m) = some b := by
  unfold celStore
  by_cases e1 : h = Need.none <;> simp [e1, e2, read, HoonMap.get_put]

/-- The block of the cell branch of a walk, on a cell. -/
theorem blockStep_cel (O : Oracle σ) (scry : Noun) (h t : Need) (src rh rt : Nat) (j : Jmp) (st : σ) (m : Regs)
    (tr : Trace) (lab : Nat) (a b : Noun) (hr : read src m = some (Noun.cell a b)) (hne : src ≠ rh) :
    blockStep O scry ⟨[], (if h = Need.none then [] else [Pole.hed src rh]) ++
        (if t = Need.none then [] else [Pole.tal src rt]), Termin.hop j⟩ [] st m tr ⟨[], lab⟩ =
      some (.inr (st, celStore h t rh rt a b m, tr, j)) := by
  have hr2 : read src (HoonMap.put m rh (some a)) = some (Noun.cell a b) := by
    rw [read_put_ne _ _ _ _ hne]; exact hr
  by_cases e1 : h = Need.none <;> by_cases e2 : t = Need.none <;>
    simp [celStore, e1, e2, blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, hr, hr2, store]

/-- The block `[~[res] ~ %hop j]` entered with the register `a`, which holds `v`. -/
theorem blockStep_mer1 (O : Oracle σ) (scry : Noun) (res a : Nat) (j : Jmp) (lab : Nat) (st : σ) (m : Regs)
    (tr : Trace) (v : Noun) (hne : a ≠ res) (hv : read a m = some v) :
    blockStep O scry ⟨[res], [], Termin.hop j⟩ [] st m tr ⟨[some a], lab⟩ =
      some (.inr (st, HoonMap.put m res (some v), tr, j)) := by
  refine blockStep_pass O scry [res] j [some a] lab st m _ tr ?_
  rw [evalPass_ok _ _ _ (by intro r hr; simp at hr; subst hr; simpa using hne)]
  exact evalPassLoop_one a res m v (get_of_read hv)

/-- A register that `+re` gave, or one that was there. -/
theorem ifRe_spec {c : Bool} {r0 p : Nat} {s s' : GenSf TM} (hok : StOK s)
    (h : liftS (if c = true then re else pure r0 : CM TM Nat) s = some (p, s')) :
    MonoExt s s' ∧ s'.g.bo = s.g.bo ∧ s'.g.blocks = s.g.blocks ∧
      ((c = true ∧ p = s.g.re ∧ s'.g.re = s.g.re + 1) ∨ (c = false ∧ p = r0 ∧ s'.g.re = s.g.re)) := by
  cases c with
  | true =>
    have h' : liftS re s = some (p, s') := h
    cases (re_eq s).symm.trans h'
    exact ⟨MonoExt.re hok, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | false =>
    have h' : some (r0, s) = some (p, s') := h
    cases h'
    exact ⟨MonoExt.refl hok, rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-! ## 3. The run of one walk -/

/-- **What one call of `+soft-walk-emit` gives** (`softWalkM src ned k res nxt` from the state `s`: the block `n`
to enter and the state `s'`).  Nothing old is changed.  `n` is a new block, or `nxt` where no part of the need
has nothing.  And in any code `bl` that has the new blocks, with no hook and no request at them: the run from
`n`, with a noun `x` in the register `src` (read through `cond.gen`), is the run from `nxt` on a store that has
`walkN ned k x` in `res` and holds every other register below `re-gen` of `s`, or from `re-gen` of `s'` up, as it
was.  It crashes nowhere and
calls nothing. -/
def WalkConc (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat) (s s' : GenSf TM) (n : Nat) : Prop :=
  MonoExt s s' ∧ (∀ y, y < s.g.bo → HoonMap.get s'.g.blocks y = HoonMap.get s.g.blocks y) ∧
  (n = nxt ∨ (s.g.bo ≤ n ∧ n < s'.g.bo)) ∧
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
    (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
      rq.filter (·.o == y) = []) →
    ∀ (st : σ) (m : Regs) (tr : Trace) (x : Noun),
      (ned ≠ Need.none → read (unproxy s.g.cond src) m = some x) →
      ∃ m' w, walkN ned k x = some w ∧
        runSoft O bl X rq scry st m tr ⟨[], n⟩ = runSoft O bl X rq scry st m' tr ⟨[], nxt⟩ ∧
        read res m' = some w ∧
        ∀ y, (y < s.g.re ∨ s'.g.re ≤ y) → y ≠ res → HoonMap.get m' y = HoonMap.get m y

/-- Where no part of the need has nothing: no block, and the noun is where it was. -/
theorem soft_walk_whole {ned : Need} {src : Nat} {k : Sock} {res nxt : Nat} {s s' : GenSf TM} {n : Nat}
    (hrun : liftS (softWalkM src ned k res nxt) s = some (n, s')) (hok : StOK s)
    (hn : needHasNone ned = false) (hres : res = unproxy s.g.cond src) : WalkConc ned src k res nxt s s' n := by
  rw [softWalkM_whole _ _ _ _ _ hn] at hrun
  have e : some (nxt, s) = some (n, s') := hrun
  cases e
  refine ⟨MonoExt.refl hok, fun _ _ => rfl, Or.inl rfl, ?_⟩
  intro σ O scry bl X rq _ st m tr x hx
  have hne : ned ≠ Need.none := fun e => by rw [e] at hn; cases hn
  exact ⟨m, x, walkN_whole ned k x hn, rfl, by rw [hres]; exact hx hne, fun _ _ _ => rfl⟩

set_option maxHeartbeats 6400000 in
/-- **The run law of `+soft-walk-emit`** (Hoon line 5878; the round of 2026-12-20). -/
theorem soft_walk_run : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat) (s s' : GenSf TM) (n : Nat),
    liftS (softWalkM src ned k res nxt) s = some (n, s') → StOK s →
    HoonMap.get s.soft nxt = none → nxt < s.g.bo → src < s.g.re → res < s.g.re →
    ((needHasNone ned = true ∧ HoonMap.get s.g.cond res = none ∧ unproxy s.g.cond src ≠ res) ∨
      (needHasNone ned = false ∧ res = unproxy s.g.cond src)) →
    WalkConc ned src k res nxt s s' n
  | Need.this r, src, k, res, nxt, s, s', n, hrun, hok, _, _, _, _, hres => by
    rcases hres with ⟨h, _⟩ | ⟨h, e⟩
    · cases h
    · exact soft_walk_whole hrun hok h e
  | Need.both r _ _, src, k, res, nxt, s, s', n, hrun, hok, _, _, _, _, hres => by
    rcases hres with ⟨h, _⟩ | ⟨h, e⟩
    · cases h
    · exact soft_walk_whole hrun hok h e
  | Need.lax _ _ _ _, src, k, res, nxt, s, s', n, hrun, hok, _, _, _, _, hres => by
    rcases hres with ⟨h, _⟩ | ⟨h, e⟩
    · cases h
    · exact soft_walk_whole hrun hok h e
  | Need.none, src, k, res, nxt, s, s', n, hrun, hok, hsn, hnx, hsrc, hrs, hres => by
    rcases hres with ⟨_, hcr, hne⟩ | ⟨h, _⟩
    case inr => cases h
    cases k with
    | void =>
      rw [softWalkM.eq_def] at hrun
      simp [needHasNone, liftS, crashM] at hrun
    | mk c d =>
      rw [softWalkM_none] at hrun
      cases (emit_eq s _ hok.nodrop).symm.trans hrun
      have hX := MonoExt.emit' hok ⟨[], [Pole.imm d res], Termin.hop (jmp0 nxt)⟩
        (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsn)
        (by intro t ht; simp [finTargets, jmp0] at ht; omega)
        (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
        (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega)
      have hblk : HoonMap.get (unpM (emitS s ⟨[], [Pole.imm d res], Termin.hop (jmp0 nxt)⟩).g) s.g.bo =
          some ⟨[], [Pole.imm d res], Termin.hop ⟨[], nxt⟩⟩ :=
        get_unpM_emit_self' s _ _ (by
          simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, unproxy_fix hcr])
      refine ⟨hX, fun y hy => ?_, Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, ?_⟩
      · show HoonMap.get (HoonMap.put s.g.blocks s.g.bo _) y = _
        rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hy)]
      intro σ O scry bl X rq H st m tr x _
      obtain ⟨hb, hI, hf⟩ := H s.g.bo (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [hblk] at hb
      refine ⟨HoonMap.put m res (some d), d, rfl, ?_, read_put _ _ _, fun y _ hy => by
        rw [HoonMap.get_put, if_neg hy]⟩
      rw [runSoft_stepI (j := ⟨[], s.g.bo⟩) hb hI, hf, blockStep_imm1]
      rfl
  | Need.pair h t, src, k, res, nxt, s, s', n, hrun, hok, hsn, hnx, hsrc, hrs, hres => by
    rcases hres with ⟨hn, hcr, hne⟩ | ⟨hn, e⟩
    case inr => exact soft_walk_whole hrun hok hn e
    rw [softWalkM_pair _ _ _ _ _ _ hn] at hrun
    have hus : unproxy s.g.cond src < s.g.re := unproxy_lt' hok hsrc
    -- the block of the merge, the block of the atom
    obtain ⟨mer, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq s _ hok.nodrop).symm.trans h1
    have X1 := MonoExt.emit' hok ⟨[res], [], Termin.hop (jmp0 nxt)⟩
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsn)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx; simp [Opt.blockDefs] at hx; omega)
      (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx)
    obtain ⟨atm, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq _ _ X1.ok.nodrop).symm.trans h2
    have X2 := MonoExt.emit' X1.ok ⟨[], [], Termin.hop ⟨[some src], s.g.bo⟩⟩
      (by intro t ht; simp [finTargets] at ht; rw [ht]; exact soft_none_of_ge hok (Nat.le_refl _))
      (by intro t ht; simp [finTargets] at ht; rw [ht]; exact Nat.lt_succ_self _)
      (by intro x hx; simp [Opt.blockDefs] at hx)
      (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs] at hx; rw [hx]; exact hsrc)
    -- the registers
    obtain ⟨rh, s3, h3, hrun⟩ := liftS_bind_some hrun
    cases (re_eq _).symm.trans h3
    obtain ⟨rt, s4, h4, hrun⟩ := liftS_bind_some hrun
    cases (re_eq _).symm.trans h4
    have ok4 := StOK_re (StOK_re X2.ok)
    obtain ⟨ph, sA, h5, hrun⟩ := liftS_bind_some hrun
    obtain ⟨XA, boA, blA, fA⟩ := ifRe_spec ok4 h5
    obtain ⟨pt, sB, h6, hrun⟩ := liftS_bind_some hrun
    obtain ⟨XB, boB, blB, fB⟩ := ifRe_spec XA.ok h6
    obtain ⟨c, sC, h7, hrun⟩ := liftS_bind_some hrun
    cases (re_eq sB).symm.trans h7
    have okC := StOK_re XB.ok
    have e4re : (reS (reS (emitS (emitS s ⟨[res], [], Termin.hop (jmp0 nxt)⟩)
        ⟨[], [], Termin.hop ⟨[some src], s.g.bo⟩⟩))).g.re = s.g.re + 2 := rfl
    have e4bo : (reS (reS (emitS (emitS s ⟨[res], [], Termin.hop (jmp0 nxt)⟩)
        ⟨[], [], Termin.hop ⟨[some src], s.g.bo⟩⟩))).g.bo = s.g.bo + 2 := rfl
    have e2re : (emitS (emitS s ⟨[res], [], Termin.hop (jmp0 nxt)⟩)
        ⟨[], [], Termin.hop ⟨[some src], s.g.bo⟩⟩).g.re = s.g.re := rfl
    have e3re : (reS (emitS (emitS s ⟨[res], [], Termin.hop (jmp0 nxt)⟩)
        ⟨[], [], Termin.hop ⟨[some src], s.g.bo⟩⟩)).g.re = s.g.re + 1 := rfl
    rw [e4re, e2re] at fA
    rw [e3re] at fB
    rw [e4bo] at boA
    have eBbo : sB.g.bo = s.g.bo + 2 := boB.trans boA
    have hcA : sA.g.cond = s.g.cond := XA.cond
    have hcB : sB.g.cond = s.g.cond := XB.cond.trans hcA
    -- what the registers are
    have hph : s.g.re ≤ ph ∧ ph < sB.g.re ∧ ph ≠ s.g.re + 1 := by
      have := XB.re_le
      rcases fA with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> omega
    have hpt : s.g.re + 1 ≤ pt ∧ pt < sB.g.re + 1 ∧ pt ≠ ph ∧ sB.g.re ≠ pt := by
      rcases fA with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> rcases fB with ⟨_, a', b'⟩ | ⟨_, a', b'⟩ <;> omega
    have hBre : s.g.re + 2 ≤ sB.g.re := by
      have := XB.re_le
      rcases fA with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> omega
    have ufix : ∀ y, s.g.re ≤ y → unproxy s.g.cond y = y := fun y hy => unproxy_fix (cond_none_of_ge hok hy)
    -- the block of the cons
    obtain ⟨con, sK, h8, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq (reS sB) _ okC.nodrop).symm.trans h8
    have XK := MonoExt.emit' okC ⟨[], [Pole.con ph pt sB.g.re], Termin.hop ⟨[some sB.g.re], s.g.bo⟩⟩
      (by intro t ht; simp [finTargets] at ht; rw [ht]
          show HoonMap.get sB.soft s.g.bo = none
          rw [XB.soft, XA.soft]; exact soft_none_of_ge hok (Nat.le_refl _))
      (by intro t ht; simp [finTargets] at ht; rw [ht]; show s.g.bo < sB.g.bo; omega)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; rw [hx]; exact Nat.lt_succ_self _)
      (by intro x hx
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx
          show x < sB.g.re + 1
          omega)
    have okK := XK.ok
    have eKre : (emitS (reS sB) ⟨[], [Pole.con ph pt sB.g.re], Termin.hop ⟨[some sB.g.re], s.g.bo⟩⟩).g.re =
        sB.g.re + 1 := rfl
    have eKbo : (emitS (reS sB) ⟨[], [Pole.con ph pt sB.g.re], Termin.hop ⟨[some sB.g.re], s.g.bo⟩⟩).g.bo =
        sB.g.bo + 1 := rfl
    have hcK : (emitS (reS sB) ⟨[], [Pole.con ph pt sB.g.re], Termin.hop ⟨[some sB.g.re], s.g.bo⟩⟩).g.cond =
        s.g.cond := hcB
    -- the walk of the tail, the walk of the head
    obtain ⟨wt, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨XT, frT, DT, PT⟩ := soft_walk_run t (s.g.re + 1) (So.tel k) pt sB.g.bo _ sT wt hlt okK
      (soft_none_of_ge okC (Nat.le_refl _)) (by rw [eKbo]; exact Nat.lt_succ_self _)
      (by rw [eKre]; omega) (by rw [eKre]; omega)
      (by
        rw [hcK, ufix _ (Nat.le_succ _)]
        rcases fB with ⟨a, a', _⟩ | ⟨a, a', _⟩
        · exact Or.inl ⟨a, cond_none_of_ge hok (by omega), by omega⟩
        · exact Or.inr ⟨a, a'⟩)
    have hcT : sT.g.cond = s.g.cond := XT.cond.trans hcK
    have hot : wt < sT.g.bo := by
      have := XT.bo_le
      rcases DT with e | ⟨_, h'⟩
      · rw [e, eKbo] at *; omega
      · exact h'
    have hsot : HoonMap.get sT.soft wt = none := by
      rw [XT.soft]
      rcases DT with e | ⟨h', _⟩
      · rw [e]; exact soft_none_of_ge okC (Nat.le_refl _)
      · exact soft_none_of_ge okK h'
    obtain ⟨wh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    have hreT : sB.g.re + 1 ≤ sT.g.re := XT.re_le
    obtain ⟨XH, frH, DH, PH⟩ := soft_walk_run h s.g.re (So.hed k) ph wt sT sH wh hlh XT.ok hsot hot
      (by omega) (by omega)
      (by
        rw [hcT, ufix _ (Nat.le_refl _)]
        rcases fA with ⟨a, a', _⟩ | ⟨a, a', _⟩
        · exact Or.inl ⟨a, cond_none_of_ge hok (by omega), by omega⟩
        · exact Or.inr ⟨a, a'⟩)
    have hcH : sH.g.cond = s.g.cond := XH.cond.trans hcT
    have hoh : wh < sH.g.bo := by
      have := XH.bo_le
      rcases DH with e | ⟨_, h'⟩
      · rw [e]; omega
      · exact h'
    have hsoh : HoonMap.get sH.soft wh = none := by
      rw [XH.soft]
      rcases DH with e | ⟨h', _⟩
      · rw [e]; exact hsot
      · exact soft_none_of_ge XT.ok h'
    have hreH : sT.g.re ≤ sH.g.re := XH.re_le
    have hboT : sB.g.bo + 1 ≤ sT.g.bo := XT.bo_le
    have hboH : sT.g.bo ≤ sH.g.bo := XH.bo_le
    -- the block of the cell, the block of the test
    obtain ⟨cel, s5, h9, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq sH _ XH.ok.nodrop).symm.trans h9
    have XS := MonoExt.emit' XH.ok ⟨[], (if h = Need.none then [] else [Pole.hed src s.g.re]) ++
        (if t = Need.none then [] else [Pole.tal src (s.g.re + 1)]), Termin.hop (jmp0 wh)⟩
      (by intro t' ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsoh)
      (by intro t' ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx
          by_cases e1 : h = Need.none <;> by_cases e2 : t = Need.none <;>
            simp [e1, e2, Opt.blockDefs, Opt.aliasDst] at hx <;> omega)
      (by intro x hx
          by_cases e1 : h = Need.none <;> by_cases e2 : t = Need.none <;>
            simp [e1, e2, Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx <;> omega)
    cases (emit_eq _ _ XS.ok.nodrop).symm.trans hrun
    have XC := MonoExt.emit' XS.ok ⟨[], [], Termin.clq src (jmp0 sH.g.bo) (jmp0 (s.g.bo + 1))⟩
      (by intro t' ht
          simp [finTargets, jmp0] at ht
          rcases ht with e | e
          · rw [e]; exact soft_none_of_ge XH.ok (Nat.le_refl _)
          · rw [e]
            show HoonMap.get sH.soft (s.g.bo + 1) = none
            rw [XH.soft, XT.soft]
            show HoonMap.get sB.soft (s.g.bo + 1) = none
            rw [XB.soft, XA.soft]; exact soft_none_of_ge hok (Nat.le_succ _))
      (by intro t' ht
          simp [finTargets, jmp0] at ht
          show t' < sH.g.bo + 1
          omega)
      (by intro x hx; simp [Opt.blockDefs] at hx)
      (by intro x hx
          simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          show x < sH.g.re
          omega)
    -- nothing old is changed
    have XR := (MonoExt.re X2.ok).trans (MonoExt.re (StOK_re X2.ok))
    have ZH := XS.trans XC
    have ZT := XH.trans ZH
    have ZK := XT.trans ZT
    have ZB := (MonoExt.re XB.ok).trans (XK.trans ZK)
    have Z2 := XR.trans (XA.trans (XB.trans ZB))
    have Z1 := X2.trans Z2
    -- the five blocks, as the finished code has them
    have bMer := (Z1.frame s.g.bo (Nat.lt_succ_self _)).trans (get_unpM_emit_self' s _
      ⟨[res], [], Termin.hop ⟨[], nxt⟩⟩
      (by simp only [renBlob, renFin, renJmp, jmp0, List.map, unproxy_fix hcr]))
    have bAtm := (Z2.frame (s.g.bo + 1) (Nat.lt_succ_self _)).trans (get_unpM_emit_self'
      (emitS s ⟨[res], [], Termin.hop (jmp0 nxt)⟩) _
      ⟨[], [], Termin.hop ⟨[some (unproxy s.g.cond src)], s.g.bo⟩⟩ rfl)
    have bCon := (ZK.frame sB.g.bo (Nat.lt_succ_self _)).trans (get_unpM_emit_self' (reS sB) _
      ⟨[], [Pole.con ph pt sB.g.re], Termin.hop ⟨[some sB.g.re], s.g.bo⟩⟩
      (by
        show renBlob (unproxy sB.g.cond) _ = _
        rw [hcB]
        simp only [renBlob, renPole, renFin, renJmp, List.map, Option.map, ufix ph hph.1,
          ufix pt (by omega), ufix sB.g.re (by omega)]))
    have bCel := (XC.frame sH.g.bo (Nat.lt_succ_self _)).trans (get_unpM_emit_self' sH _
      ⟨[], (if h = Need.none then [] else [Pole.hed (unproxy s.g.cond src) s.g.re]) ++
        (if t = Need.none then [] else [Pole.tal (unproxy s.g.cond src) (s.g.re + 1)]), Termin.hop ⟨[], wh⟩⟩
      (by
        rw [hcH]
        by_cases e1 : h = Need.none <;> by_cases e2 : t = Need.none <;>
          simp [e1, e2, renBlob, renPole, renFin, renJmp, jmp0, ufix _ (Nat.le_refl _),
            ufix _ (Nat.le_succ _)]))
    have bClq := get_unpM_emit_self' (emitS sH ⟨[], (if h = Need.none then [] else [Pole.hed src s.g.re]) ++
        (if t = Need.none then [] else [Pole.tal src (s.g.re + 1)]), Termin.hop (jmp0 wh)⟩)
      ⟨[], [], Termin.clq src (jmp0 sH.g.bo) (jmp0 (s.g.bo + 1))⟩
      ⟨[], [], Termin.clq (unproxy s.g.cond src) ⟨[], sH.g.bo⟩ ⟨[], s.g.bo + 1⟩⟩
      (by show renBlob (unproxy sH.g.cond) _ = _; rw [hcH]; rfl)
    have rawF : ∀ y, y < s.g.bo → HoonMap.get sH.g.blocks y = HoonMap.get s.g.blocks y := by
      intro y hy
      rw [frH y (by omega), frT y (by rw [eKbo]; omega)]
      show HoonMap.get (HoonMap.put sB.g.blocks sB.g.bo _) y = _
      rw [HoonMap.get_put, if_neg (by omega), blB, blA]
      show HoonMap.get (HoonMap.put (HoonMap.put s.g.blocks s.g.bo _) (s.g.bo + 1) _) y = _
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]
    refine ⟨X1.trans Z1, fun y hy => ?_, Or.inr ⟨?_, Nat.lt_succ_self _⟩, ?_⟩
    · show HoonMap.get (HoonMap.put (HoonMap.put sH.g.blocks sH.g.bo _) (sH.g.bo + 1) _) y = _
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]
      exact rawF y hy
    · show s.g.bo ≤ sH.g.bo + 1
      omega
    intro σ O scry bl X rq H st m tr x hx
    have hx := hx (fun e => by cases e)
    have H' : ∀ y, s.g.bo ≤ y → y < sH.g.bo + 2 → HoonMap.get bl y = HoonMap.get (unpM _) y ∧ X.Inert y ∧
        rq.filter (·.o == y) = [] := H
    obtain ⟨hbQ, hIQ, hfQ⟩ := H' (sH.g.bo + 1) (by omega) (by omega)
    replace hbQ := hbQ.trans bClq
    obtain ⟨hbM, hIM, hfM⟩ := H' s.g.bo (Nat.le_refl _) (by omega)
    replace hbM := hbM.trans bMer
    obtain ⟨hbA, hIA, hfA⟩ := H' (s.g.bo + 1) (Nat.le_succ _) (by omega)
    replace hbA := hbA.trans bAtm
    obtain ⟨hbK, hIK, hfK⟩ := H' sB.g.bo (by omega) (by omega)
    replace hbK := hbK.trans bCon
    obtain ⟨hbL, hIL, hfL⟩ := H' sH.g.bo (by omega) (by omega)
    replace hbL := hbL.trans bCel
    cases x with
    | atom v =>
      refine ⟨HoonMap.put m res (some (Noun.atom v)), Noun.atom v, by simp [walkN], ?_, read_put _ _ _,
        fun y _ hy => by rw [HoonMap.get_put, if_neg hy]⟩
      show runSoft O bl X rq scry st m tr ⟨[], sH.g.bo + 1⟩ = _
      rw [runSoft_stepI (j := ⟨[], sH.g.bo + 1⟩) hbQ hIQ, hfQ, blockStep_clq O scry _ _ _ st m tr _ _ hx]
      show runSoft O bl X rq scry st m tr ⟨[], s.g.bo + 1⟩ = _
      rw [runSoft_stepI (j := ⟨[], s.g.bo + 1⟩) hbA hIA, hfA, blockStep_hop0]
      show runSoft O bl X rq scry st m tr ⟨[some (unproxy s.g.cond src)], s.g.bo⟩ = _
      rw [runSoft_stepI (j := ⟨[some (unproxy s.g.cond src)], s.g.bo⟩) hbM hIM, hfM,
        blockStep_mer1 O scry _ _ _ _ st m tr _ hne hx]
      rfl
    | cell a b =>
      have hsr : unproxy s.g.cond src ≠ s.g.re := by omega
      obtain ⟨mH, wa, hwa, rH, hpa, fH⟩ := PH O scry bl X rq
        (fun y h1 h2 => by
          obtain ⟨e, i, f⟩ := H' y (by omega) (by omega)
          exact ⟨e.trans (ZH.frame y h2), i, f⟩)
        st (celStore h t s.g.re (s.g.re + 1) a b m) tr a
        (fun e1 => by rw [hcT, ufix _ (Nat.le_refl _)]; exact celStore_hed h t _ _ a b m e1 (by omega))
      obtain ⟨mT, wb, hwb, rT, hpb, fT⟩ := PT O scry bl X rq
        (fun y h1 h2 => by
          obtain ⟨e, i, f⟩ := H' y (by rw [eKbo] at h1; omega) (by omega)
          exact ⟨e.trans (ZT.frame y h2), i, f⟩)
        st mH tr b
        (fun e2 => by
          rw [hcK, ufix _ (Nat.le_succ _), read_congr (fH (s.g.re + 1) (by omega) (by omega))]
          exact celStore_tal h t _ _ a b m e2)
      have hpa' : read ph mT = some wa := by
        rw [read_congr (fT ph (by rw [eKre]; omega) (by omega))]
        exact hpa
      refine ⟨HoonMap.put (HoonMap.put mT sB.g.re (some (Noun.cell wa wb))) res (some (Noun.cell wa wb)),
        Noun.cell wa wb, by simp [walkN, hwa, hwb], ?_, read_put _ _ _, fun y hy hyr => ?_⟩
      · show runSoft O bl X rq scry st m tr ⟨[], sH.g.bo + 1⟩ = _
        rw [runSoft_stepI (j := ⟨[], sH.g.bo + 1⟩) hbQ hIQ, hfQ, blockStep_clq O scry _ _ _ st m tr _ _ hx]
        show runSoft O bl X rq scry st m tr ⟨[], sH.g.bo⟩ = _
        rw [runSoft_stepI (j := ⟨[], sH.g.bo⟩) hbL hIL, hfL,
          blockStep_cel O scry h t _ _ _ _ st m tr _ a b hx hsr]
        show runSoft O bl X rq scry st (celStore h t s.g.re (s.g.re + 1) a b m) tr ⟨[], wh⟩ = _
        rw [rH, rT, runSoft_stepI (j := ⟨[], sB.g.bo⟩) hbK hIK, hfK,
          blockStep_con1 O scry _ _ _ _ st mT tr _ wa wb hpa' hpb]
        show runSoft O bl X rq scry st (HoonMap.put mT sB.g.re (some (Noun.cell wa wb))) tr
          ⟨[some sB.g.re], s.g.bo⟩ = _
        rw [runSoft_stepI (j := ⟨[some sB.g.re], s.g.bo⟩) hbM hIM, hfM,
          blockStep_mer1 O scry _ _ _ _ st _ tr _ (by omega) (read_put _ _ _)]
        rfl
      · have hy' : y < s.g.re ∨ sH.g.re ≤ y := hy
        rw [HoonMap.get_put, if_neg hyr, HoonMap.get_put, if_neg (by omega),
          fT y (by rw [eKre]; omega) (by omega), fH y (by omega) (by omega)]
        exact celStore_out h t _ _ a b m y (by omega) (by omega)

/-! ## 4. The run of the walks of a soft call -/

theorem softWalksM_cons (j : SoftWalk) (l : List SoftWalk) (nxt : Nat) :
    (softWalksM (j :: l) nxt : CM TM Nat) =
      softWalksM l nxt >>= fun n => softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n := by
  show List.foldrM (fun (j : SoftWalk) n => softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: l) = _
  rw [List.foldrM_cons]
  rfl

/-- **What the walks ask of the state they are emitted from**: the registers of each are below `re-gen`, each
need has a part with nothing in it, no result is a proxy, no source (read through `cond.gen`) is a result, and
no two results are one register. -/
def WalksPre (s : GenSf TM) (wal : List SoftWalk) : Prop :=
  (∀ j ∈ wal, j.1 < s.g.re ∧ j.2.2.2 < s.g.re ∧ needHasNone j.2.1 = true ∧
    HoonMap.get s.g.cond j.2.2.2 = none) ∧
  (∀ j ∈ wal, ∀ j' ∈ wal, unproxy s.g.cond j.1 ≠ j'.2.2.2) ∧
  (wal.map (·.2.2.2)).Nodup

/-- **The run of the walks of a soft call in a code `bl`**, from the block `n` to the block `nxt`: on a store
that has a noun in the source of every walk whose need is not nothing (the sources are read through `u`), the
run from `n` is the run from `nxt` on a store that has in the result of each walk `walkN` of its source, and
holds every other register below `N`, or from `M` up, as it was.  It crashes nowhere and calls nothing. -/
def WalksRun (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) (u : Nat → Nat) (N M : Nat)
    (wal : List SoftWalk) (n nxt : Nat) : Prop :=
  ∀ (st : σ) (m : Regs) (tr : Trace),
    (∀ j ∈ wal, j.2.1 ≠ Need.none → ∃ x, read (u j.1) m = some x) →
    ∃ m', runSoft O bl X rq scry st m tr ⟨[], n⟩ = runSoft O bl X rq scry st m' tr ⟨[], nxt⟩ ∧
      (∀ y, (y < N ∨ M ≤ y) → (∀ j ∈ wal, y ≠ j.2.2.2) → HoonMap.get m' y = HoonMap.get m y) ∧
      ∀ j ∈ wal, ∀ x, (j.2.1 ≠ Need.none → read (u j.1) m = some x) →
        ∃ w, walkN j.2.1 j.2.2.1 x = some w ∧ read j.2.2.2 m' = some w

/-- **What `+soft-walks` gives** (`softWalksM wal nxt` from the state `s`: the block `n` to enter and the state
`s'`).  Nothing old is changed.  `n` is a new block, or `nxt` where there is no walk.  And any code `bl` that
has the new blocks, with no hook and no request at them, runs the walks from `n` to `nxt` (`WalksRun`, the
sources read through `cond.gen`, the frame below `re-gen` of `s` and from `re-gen` of `s'` up). -/
def WalksConc (wal : List SoftWalk) (nxt : Nat) (s s' : GenSf TM) (n : Nat) : Prop :=
  MonoExt s s' ∧ (∀ y, y < s.g.bo → HoonMap.get s'.g.blocks y = HoonMap.get s.g.blocks y) ∧
  (n = nxt ∨ (s.g.bo ≤ n ∧ n < s'.g.bo)) ∧
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
    (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
      rq.filter (·.o == y) = []) →
    WalksRun O scry bl X rq (unproxy s.g.cond) s.g.re s'.g.re wal n nxt

/-- **The run law of `+soft-walks`** (Hoon line 5862; the round of 2026-12-20). -/
theorem soft_walks_run : ∀ (wal : List SoftWalk) (nxt : Nat) (s s' : GenSf TM) (n : Nat),
    liftS (softWalksM wal nxt) s = some (n, s') → StOK s → HoonMap.get s.soft nxt = none → nxt < s.g.bo →
    WalksPre s wal → WalksConc wal nxt s s' n
  | [], nxt, s, s', n, hrun, hok, _, _, _ => by
    have e : some (nxt, s) = some (n, s') := hrun
    cases e
    exact ⟨MonoExt.refl hok, fun _ _ => rfl, Or.inl rfl, fun O scry bl X rq _ st m tr _ =>
      ⟨m, rfl, fun _ _ _ => rfl, fun j hj => nomatch hj⟩⟩
  | j :: l, nxt, s, s', n, hrun, hok, hsn, hnx, ⟨hP, hD, hN⟩ => by
    rw [softWalksM_cons] at hrun
    obtain ⟨n1, s1, h1, h2⟩ := liftS_bind_some hrun
    obtain ⟨hNj, hNl⟩ := List.nodup_cons.mp hN
    obtain ⟨X1, fr1, D1, P1⟩ := soft_walks_run l nxt s s1 n1 h1 hok hsn hnx
      ⟨fun j' hj' => hP j' (List.mem_cons_of_mem _ hj'),
        fun a ha b hb => hD a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb), hNl⟩
    obtain ⟨hjs, hjr, hjn, hjc⟩ := hP j List.mem_cons_self
    have hsn1 : HoonMap.get s1.soft n1 = none := by
      rcases D1 with e | ⟨a, _⟩
      · rw [e, X1.soft]; exact hsn
      · rw [X1.soft]; exact soft_none_of_ge hok a
    have hn1 : n1 < s1.g.bo := by
      have := X1.bo_le
      rcases D1 with e | ⟨_, b⟩
      · rw [e]; omega
      · exact b
    obtain ⟨X2, fr2, D2, P2⟩ := soft_walk_run j.2.1 j.1 j.2.2.1 j.2.2.2 n1 s1 s' n h2 X1.ok hsn1 hn1
      (Nat.lt_of_lt_of_le hjs X1.re_le) (Nat.lt_of_lt_of_le hjr X1.re_le)
      (Or.inl ⟨hjn, by rw [X1.cond]; exact hjc, by rw [X1.cond]; exact hD j List.mem_cons_self j List.mem_cons_self⟩)
    refine ⟨X1.trans X2, fun y hy => (fr2 y (Nat.lt_of_lt_of_le hy X1.bo_le)).trans (fr1 y hy), ?_, ?_⟩
    · rcases D2 with e | ⟨a, b⟩
      · rw [e]
        rcases D1 with e1 | ⟨a, b⟩
        · exact Or.inl e1
        · exact Or.inr ⟨a, Nat.lt_of_lt_of_le b X2.bo_le⟩
      · exact Or.inr ⟨Nat.le_trans X1.bo_le a, b⟩
    intro σ O scry bl X rq H st m tr hx
    have hxj : ∃ x, j.2.1 ≠ Need.none → read (unproxy s1.g.cond j.1) m = some x := by
      by_cases e : j.2.1 = Need.none
      · exact ⟨A 0, fun h => absurd e h⟩
      · obtain ⟨x, hx'⟩ := hx j List.mem_cons_self e
        exact ⟨x, fun _ => by rw [X1.cond]; exact hx'⟩
    obtain ⟨x0, hx0⟩ := hxj
    obtain ⟨m1, w, hw, r2, hrw, f2⟩ := P2 O scry bl X rq (fun y a b => H y (Nat.le_trans X1.bo_le a) b)
      st m tr x0 hx0
    have keep : ∀ j' ∈ l, HoonMap.get m1 (unproxy s.g.cond j'.1) = HoonMap.get m (unproxy s.g.cond j'.1) :=
      fun j' hj' => f2 _ (Or.inl (Nat.lt_of_lt_of_le (unproxy_lt' hok (hP j' (List.mem_cons_of_mem _ hj')).1)
        X1.re_le))
        (hD j' (List.mem_cons_of_mem _ hj') j List.mem_cons_self)
    obtain ⟨m', r1, f1, W1⟩ := P1 O scry bl X rq
      (fun y a b => by
        obtain ⟨e, i, f⟩ := H y a (Nat.lt_of_lt_of_le b X2.bo_le)
        exact ⟨e.trans (X2.frame y b), i, f⟩)
      st m1 tr
      (fun j' hj' hne => by
        obtain ⟨x, hx'⟩ := hx j' (List.mem_cons_of_mem _ hj') hne
        exact ⟨x, by rw [read_congr (keep j' hj')]; exact hx'⟩)
    refine ⟨m', r2.trans r1, fun y hy hyn => ?_, fun j' hj' x hx' => ?_⟩
    · rw [f1 y (hy.elim Or.inl (fun h => Or.inr (Nat.le_trans X2.re_le h)))
          (fun j' hj' => hyn j' (List.mem_cons_of_mem _ hj')),
        f2 y (hy.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h X1.re_le)) Or.inr) (hyn j List.mem_cons_self)]
    · rcases List.mem_cons.mp hj' with e | hm
      · subst e
        refine ⟨w, ?_, ?_⟩
        · by_cases e : j'.2.1 = Need.none
          · rw [e, walkN_none_any _ x x0, ← e]; exact hw
          · have h1 := hx' e
            have h2 := hx0 e
            rw [X1.cond] at h2
            cases h1.symm.trans h2
            exact hw
        · rw [read_congr (f1 j'.2.2.2 (Or.inl hjr) (fun j'' hj'' e => hNj (by
            show j'.2.2.2 ∈ List.map (fun x : SoftWalk => x.2.2.2) l
            rw [e]; exact List.mem_map_of_mem (f := fun x : SoftWalk => x.2.2.2) hj'')))]
          exact hrw
      · exact W1 j' hm x (fun hne => by rw [read_congr (keep j' hm)]; exact hx' hne)

/-- **The walks that `+soft-cons` gives can be emitted**: where the results are registers that `+re` gave from
`R` on, at or above `re-gen` of a well formed state `s`, and the sources are below `R`, a later state `sP` with
the `cond.gen` of `s` meets `WalksPre`. -/
theorem walksPre_of {s sP : GenSf TM} (hok : StOK s) (hc : sP.g.cond = s.g.cond) {wal : List SoftWalk} {R : Nat}
    (hR : s.g.re ≤ R)
    (h : ∀ j ∈ wal, j.1 < R ∧ R ≤ j.2.2.2 ∧ j.2.2.2 < sP.g.re ∧ needHasNone j.2.1 = true)
    (hN : (wal.map (·.2.2.2)).Nodup) : WalksPre sP wal := by
  have hu : ∀ j ∈ wal, unproxy s.g.cond j.1 < R := by
    intro j hj
    by_cases hlt : j.1 < s.g.re
    · exact Nat.lt_of_lt_of_le (unproxy_lt hok hlt) hR
    · rw [unproxy_ge hok (by omega)]; exact (h j hj).1
  refine ⟨fun j hj => ?_, fun j hj j' hj' => ?_, hN⟩
  · obtain ⟨a, b, c, d⟩ := h j hj
    exact ⟨by omega, c, d, by rw [hc]; exact cond_none_of_ge hok (by omega)⟩
  · rw [hc]
    have := hu j hj
    have := (h j' hj').2.1
    omega

/-- **The walks of a soft call, emitted behind `+soft-cons`**: from a well formed state `sP0` behind `+soft-cons`
(the `cond.gen` of `s`, `re-gen` that of `+soft-cons`, no soft call open), `+soft-walks` in front of an old block
`nxt` gives `WalksConc`.  `hwS`, `hwN` are the static half of the law of `+soft-cons` (`ConsConc`). -/
theorem walks_of_cons {s : GenSf TM} (hok : StOK s) {tom : List (Nat × Nat)} {g1 g2 : Gen TM}
    {wal : List SoftWalk}
    (hwS : ∀ j ∈ wal, g1.re ≤ j.2.2.2 ∧ j.2.2.2 < g2.re ∧ needHasNone j.2.1 = true ∧
      ∃ a, tom.lookup a = some j.1)
    (hwN : (wal.map (·.2.2.2)).Nodup)
    (htom : ∀ a r, tom.lookup a = some r → r < g1.re) (hre1 : s.g.re ≤ g1.re)
    {sP0 : GenSf TM} (hokP : StOK sP0) (hcond : sP0.g.cond = s.g.cond) (hre : g2.re ≤ sP0.g.re)
    (hsoft : ∀ x, HoonMap.get sP0.soft x = none) {nxt fail : Nat} {gW : Gen TM} (hnx : nxt < sP0.g.bo)
    (hw : softWalksM wal nxt sP0.g = some (fail, gW)) :
    WalksConc wal nxt sP0 ⟨gW, sP0.soft, sP0.sofp⟩ fail := by
  have hl : liftS (softWalksM wal nxt) sP0 = some (fail, ⟨gW, sP0.soft, sP0.sofp⟩) := by
    unfold liftS
    rw [hw]
    rfl
  refine soft_walks_run wal nxt sP0 _ fail hl hokP (hsoft _) hnx (walksPre_of hok hcond hre1 (fun j hj => ?_) hwN)
  obtain ⟨a, b, c, x, hx⟩ := hwS j hj
  exact ⟨htom x _ hx, a, Nat.lt_of_lt_of_le b hre, c⟩

/-! ## 5. The ops of `+soft-cons` behind the walks -/

/-- **The ops `kon` of `+soft-cons` behind the walks leave `S` in `rub`**, as the hypothesis (SUBJ) of the laws
of `+soft-emit` states it.  `mE` is the store of the closed code in front of the walks: the source of every walk
whose need is not nothing holds a noun there; and on every store `mW` that the walks can leave (it holds what
`mE` holds below `N`, and the result of each walk holds `walkN` of the noun of its source) the ops return and
`rub` holds `S`. -/
def KonOK (O : Oracle σ) (scry : Noun) (u : Nat → Nat) (N : Nat) (wal : List SoftWalk) (kon : List Pole)
    (rub : Nat) (st : σ) (tr : Trace) (mE : Regs) (S : Noun) : Prop :=
  (∀ j ∈ wal, j.2.1 ≠ Need.none → ∃ x, read (u j.1) mE = some x) ∧
  ∀ mW, (∀ y, y < N → HoonMap.get mW y = HoonMap.get mE y) →
    (∀ j ∈ wal, ∀ x, (j.2.1 ≠ Need.none → read (u j.1) mE = some x) →
      ∃ w, walkN j.2.1 j.2.2.1 x = some w ∧ read j.2.2.2 mW = some w) →
    ∃ m2, runOps O scry st mW tr kon = some (Tone.zero (A 0), m2, tr, st) ∧ read rub m2 = some S

/-- **The walks, then the ops of `+soft-cons`**: a store `m'` that holds what `mE` holds below `B` runs the
walks from `fail` to `fail0`, and the ops on the store that they leave put `S` in `rub`. -/
theorem walks_kon {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {u : Nat → Nat}
    {N B M : Nat} {wal : List SoftWalk} {kon : List Pole} {rub fail fail0 : Nat}
    (hWR : WalksRun O scry bl X rq u B M wal fail fail0)
    (hsrc : ∀ j ∈ wal, u j.1 < B) (hres : ∀ j ∈ wal, N ≤ j.2.2.2) (hNB : N ≤ B)
    {st : σ} {tr : Trace} {mE : Regs} {S : Noun} (hK : KonOK O scry u N wal kon rub st tr mE S)
    (m' : Regs) (hag : ∀ y, y < B → HoonMap.get m' y = HoonMap.get mE y) :
    ∃ mW m2, runSoft O bl X rq scry st m' tr ⟨[], fail⟩ = runSoft O bl X rq scry st mW tr ⟨[], fail0⟩ ∧
      (∀ y, (y < B ∨ M ≤ y) → (∀ j ∈ wal, y ≠ j.2.2.2) → HoonMap.get mW y = HoonMap.get m' y) ∧
      runOps O scry st mW tr kon = some (Tone.zero (A 0), m2, tr, st) ∧ read rub m2 = some S := by
  obtain ⟨hs, hk⟩ := hK
  have rd : ∀ j ∈ wal, read (u j.1) m' = read (u j.1) mE := fun j hj => read_congr (hag _ (hsrc j hj))
  obtain ⟨mW, r, f, w⟩ := hWR st m' tr (fun j hj hne => by rw [rd j hj]; exact hs j hj hne)
  obtain ⟨m2, k2, r2⟩ := hk mW
    (fun y hy => (f y (by omega) (fun j hj e => by have := hres j hj; omega)).trans (hag y (by omega)))
    (fun j hj x hx => w j hj x (fun hne => by rw [rd j hj]; exact hx hne))
  exact ⟨mW, m2, r, f, k2, r2⟩

end Formalization.SkaModel.RunSpec
