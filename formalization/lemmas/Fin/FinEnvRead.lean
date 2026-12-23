import lemmas.Fin.FinEnvStat

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SURE-READ) of the driver's environment, reduced to (SURE-OF) of one compile (track FIN, run eight, 2026-12-20)

Item E, the reduction.  `SureRead env code` says of every callee: a subject that fits its bell and is an atom at
a node that `env.sure` knows to be a cell crashes the callee at once.  For the driver's environment `env.sure`
is `sure.cache`, and an entry of `sure.cache` is written by `member` (Hoon 3567 to 3572): the `+sure-of` of the
compile, or, at `keep`, what the sweeps found (the final pass) or its `+meet-sure` with what was there (a sweep).

What is proved here:

* `sureAt_meet`: **`+meet-sure` only forgets**: a node that `+sure-at` answers `&` at in `(meet-sure a w)` it
  answers `&` at in `w` (`w` with no `%lax`).  So (SURE-READ) of an entry is kept by a sweep at `keep`
  (`sureReadAt_kept`).
* The induction over the compiles IN TIME ORDER (no fixed point): `compileAll_rd`.  With (SURE-OF) of one compile
  as the hypothesis, every entry of `sure.cache` satisfies (SURE-READ) at every step, so `SureRead` and `EnvOK`
  hold at every compile that the run logged: `env_of_run`, `env_of_unary`.

The hypotheses, all in `RdHyp T`: `HotOK` (the jets, an input), (CAPE-NORM) of the bells of the code table,
(PURE) of the table (`PureTab`), and the two that nobody has proved, OPEN, owner "the law of `+run-shape`":

* `SureOfDone T`: (SURE-OF) of `+run`: in an environment of the driver with `EnvOK` and `SureRead`, the
  `+sure-of` of `member` at `%done` (`.sur` of `memberRes`) satisfies (SURE-READ) of the bell.
* `SureOfSweep T`: the same of `+run-shape` (`.sur` of `sweepRes`).

Both are stated at EVERY state of the driver that is under the two invariants of the induction (`StOK`: no
`%lax` and the socks; `ReadOK`: (SURE-READ) of the entries of `sure.cache`) and whose environment has `EnvOK` and
`SureRead`, NOT only at the states a run reaches (the laws of `+run` are stated at every environment with
`EnvOK` too).  Both carry (INLINE): the compile is of `T.inl b`, the claim is about the nomm of the code table.
They are hypotheses, not results, and `RdHyp T` has NO MODEL proved here: its conclusion was executed at the
states that the runs of the tie reach (report, 49.2: `SureRead` 486 points, 0 false), nothing was executed at a
state no run reaches.  If (SURE-OF) fails at such a state, the hypothesis is false and `env_of_run` is empty at
that table; the remedy is to state it at the logged compiles only (the fold then has to carry that the log only
grows). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap consOrd)

/-! ## `+meet-sure` only forgets -/

theorem cellSure_none_le (s : NeedOrd) (k : Sock) (h : cellSure NeedOrd.none k = some true) :
    cellSure s k = some true := by
  cases s <;> simp_all [cellSure]

/-- Where `+sure-at` answers `&` at `[%none ~]` (the sock knows a cell), it answers `&` at every shape. -/
theorem sureAt_none_le : ∀ (z : Nat) (s : NeedOrd) (k : Sock), sureAt z NeedOrd.none k = some true →
    sureAt z s k = some true := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro s k h
    by_cases h1 : z = 1
    · subst h1
      rw [sureAt_one] at h ⊢
      exact cellSure_none_le s k h
    · by_cases h0 : z = 0
      · subst h0
        rw [sureAt] at h
        simp at h
      · have hz : 2 ≤ z := by omega
        rw [sureAt_step hz] at h ⊢
        by_cases hc : cap z = 2
        · rw [if_pos hc] at h ⊢
          exact ih (mas z) (mas_lt z hz) _ _ h
        · rw [if_neg hc] at h ⊢
          exact ih (mas z) (mas_lt z hz) _ _ h

theorem sureAt_this_le (z : Nat) (s : NeedOrd) (k : Sock) (h : sureAt z NeedOrd.this k = some true) :
    sureAt z s k = some true := by
  apply sureAt_none_le
  by_cases h1 : z = 1
  · subst h1
    rw [sureAt_one] at h ⊢
    exact h
  · by_cases h0 : z = 0
    · subst h0
      rw [sureAt] at h
      simp at h
    · have hz : 2 ≤ z := by omega
      rw [sureAt_step hz] at h ⊢
      exact h

theorem meetEnd_cases (bb : Bool) (h t : NeedOrd) :
    meetEnd bb h t = NeedOrd.this ∨ meetEnd bb h t = NeedOrd.pair h t ∨ meetEnd bb h t = NeedOrd.both h t := by
  by_cases hc : h = NeedOrd.none ∧ t = NeedOrd.none
  · simp [meetEnd, consOrd, hc]
  · cases bb <;> simp [meetEnd, consOrd, hc]

/-- **`+meet-sure` only forgets**: a node that is sure in the meet is sure in what was met. -/
theorem sureAt_meet : ∀ (z : Nat) (a w : NeedOrd) (k : Sock), ordNoLax w = true →
    sureAt z (meetSure a w) k = some true → sureAt z w k = some true := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro a w k hw h
    rw [meetSure_eq] at h
    by_cases e1 : a = w
    · rw [if_pos e1] at h; subst e1; exact h
    · rw [if_neg e1] at h
      by_cases e2 : a = NeedOrd.none ∨ w = NeedOrd.none
      · rw [if_pos e2] at h; exact sureAt_none_le z w k h
      · rw [if_neg e2] at h
        by_cases e3 : a = NeedOrd.this ∨ w = NeedOrd.this
        · rw [if_pos e3] at h; exact sureAt_this_le z w k h
        · rw [if_neg e3] at h
          have hcell : cellSure w k = some true := by
            cases w with
            | none => exact absurd (Or.inr rfl) e2
            | this => exact absurd (Or.inr rfl) e3
            | lax _ _ => simp [ordNoLax] at hw
            | pair _ _ => rfl
            | both _ _ => rfl
          rcases meetEnd_cases (ordBoth a && ordBoth w) (meetSure (ordHed a) (ordHed w))
            (meetSure (ordTel a) (ordTel w)) with hm | hm | hm
          · rw [hm] at h; exact sureAt_this_le z w k h
          all_goals
            rw [hm] at h
            by_cases h1 : z = 1
            · subst h1; rw [sureAt_one]; exact hcell
            · by_cases h0 : z = 0
              · subst h0
                rw [sureAt] at h
                simp at h
              · have hz : 2 ≤ z := by omega
                rw [sureAt_step hz] at h ⊢
                by_cases hc : cap z = 2
                · rw [if_pos hc] at h ⊢
                  exact ih (mas z) (mas_lt z hz) _ _ _ (nl_hed hw) h
                · rw [if_neg hc] at h ⊢
                  exact ih (mas z) (mas_lt z hz) _ _ _ (nl_tel hw) h

/-- (SURE-READ) of an entry is kept by the meet with it. -/
theorem sureReadAt_meet {code : Bell → Option Nomm} {b : Bell} (a : NeedOrd) {w : NeedOrd}
    (hw : ordNoLax w = true) (h : SureReadAt (gul := gul) code b w) : SureReadAt (gul := gul) code b (meetSure a w) :=
  fun nb hcb x hx z a' hs => h nb hcb x hx z a' (sureAt_meet z a w b.less hw hs)

/-- **(SURE-READ) of the entry that `member` writes**, from that of what was there and of the `+sure-of` of the
compile. -/
theorem sureReadAt_kept {code : Bell → Option Nomm} {b : Bell} {done keep : Bool} {was : Option NeedOrd}
    {sur : NeedOrd} (hw : ∀ w, was = some w → ordNoLax w = true ∧ SureReadAt (gul := gul) code b w)
    (hs : SureReadAt (gul := gul) code b sur) : SureReadAt (gul := gul) code b (keptSur done keep was sur) := by
  unfold keptSur
  cases was with
  | none => exact hs
  | some w =>
    have h1 := (hw w rfl).2
    have h2 := sureReadAt_meet (gul := gul) sur (hw w rfl).1 h1
    cases keep <;> cases done <;> simp <;> assumption

/-! ## What `member` puts into `sure.cache` -/

theorem memberSweep_sur {senv : ShapeEnv} {b : Bell} {nm : Nomm} {must keep : Bool} {was prev : Option NeedOrd}
    {topB : NeedOrd} {o : SweepOut} (h : memberSweep senv b nm must keep was prev topB = some o) :
    ∃ r, sweepRes senv must nm b.less = some r ∧ o.sur = keptSur false keep was r.sur := by
  unfold memberSweep at h
  cases hl : b.less with
  | void => rw [hl] at h; cases h
  | mk cape k =>
    rw [hl] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    refine ⟨r, hr, ?_⟩
    cases prev with
    | none =>
      simp only [Option.some.injEq] at h
      subst h
      rfl
    | some p =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨np, -, rfl⟩ := h
      rfl

theorem memberDone_sur {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm keep was prev topB = some out) :
    ∃ r st, memberRes env snd nm b.less = some (r, st) ∧ out.sur = keptSur true keep was r.sur := by
  unfold memberDone at h
  cases hl : b.less with
  | void => rw [hl] at h; cases h
  | mk cape k =>
    rw [hl] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨r, st⟩, hr, h⟩ := h
    refine ⟨r, st, hr, ?_⟩
    cases prev with
    | none =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, -, rfl⟩ := h
      rfl
    | some p =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨np, -, s, -, rfl⟩ := h
      rfl

/-! ## The hypotheses -/

/-- **(PURE) of a table**: `PureOK` of the driver's environment, which reads the flags and the code only. -/
def PureTab (T : Tab) (gul : Noun := A 0) : Prop := PureOK (gul := gul) (envOf T [] [] [] ⟨[], []⟩) T.code

theorem pureOK_envOf {T : Tab} (h : PureTab (gul := gul) T) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) :
    PureOK (gul := gul) (envOf T scc ml top c) T.code := h

/-- Every entry of `sure.cache` satisfies (SURE-READ). -/
abbrev ReadOK (T : Tab) (c : Cache) (gul : Noun := A 0) : Prop := ∀ b sur, get c.sure b = some sur → SureReadAt (gul := gul) T.code b sur

/-- **(SURE-OF) of `+run`**: the `+sure-of` of a compile of the final pass is read first.  RESTATED in run
fourteen OVER THE DRIVER'S COMPILES: at a state under the totality track's statics of a compile by arguments
(`DrvAt`, `FinEnvStat.lean`), which every final compile of a run of the driver has (`compileAll_rd` hands them
over).  A THEOREM downstream: `sureOfDone_of_stat` (`FinShapeFix.lean`), from (SHAPE-SIM) at that compile
(`simAt_member`) and (SURE-OF) of `+run-shape`. -/
def SureOfDone (T : Tab) (gul : Noun := A 0) : Prop :=
  ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm) (r : MemRes LS) (st : GenSf TM),
    T.inl b = some nm → StOK scc ml [] c → ReadOK (gul := gul) T c → EnvOK (gul := gul) (envOf T scc ml [] c) (sndOf T.code) T.code →
    SureRead (gul := gul) (envOf T scc ml [] c) T.code → DrvAt T scc ml c b →
    memberRes (envOf T scc ml [] c) (sndOf T.code) nm b.less = some (r, st) → SureReadAt (gul := gul) T.code b r.sur

/-- **(SURE-OF) of `+run-shape`**, OPEN: the `+sure-of` of a compile of a sweep is read first. -/
def SureOfSweep (T : Tab) (gul : Noun := A 0) : Prop :=
  ∀ (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm) (must : Bool) (r : SweepRes),
    T.inl b = some nm → StOK scc ml top c → ReadOK (gul := gul) T c →
    EnvOK (gul := gul) (envOf T scc ml top c) (sndOf T.code) T.code → SureRead (gul := gul) (envOf T scc ml top c) T.code →
    sweepRes (senvOf T scc ml top c) must nm b.less = some r → SureReadAt (gul := gul) T.code b r.sur

/-- What the induction takes of the table. -/
structure RdHyp (T : Tab) (gul : Noun := A 0) : Prop where
  hot : HotOK T
  norm : ∀ b nb, T.code b = some nb → sockNorm b.less = true
  pure : PureTab (gul := gul) T
  done : SureOfDone (gul := gul) T
  sweep : SureOfSweep (gul := gul) T

/-- (ENV) at a state under the two invariants. -/
theorem st_env {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} {ml top : Tbl NeedOrd} {c : Cache}
    (hs : StOK scc ml top c) (hr : ReadOK (gul := gul) T c) :
    EnvOK (gul := gul) (envOf T scc ml top c) (sndOf T.code) T.code ∧ SureRead (gul := gul) (envOf T scc ml top c) T.code :=
  have hsr := sureRead_envOf (gul := gul) T scc ml top c H.norm hr
  ⟨envOK_envOf T scc ml top c (pureOK_envOf H.pure scc ml top c) hsr (stOK_need H.hot hs)
    (fun b _ _ => cacheOK_sure hs.c b), hsr⟩

theorem readOK_put {T : Tab} {c : Cache} (hr : ReadOK (gul := gul) T c) (b : Bell) {sur : NeedOrd}
    (h : SureReadAt (gul := gul) T.code b sur) : ∀ k s, get (put c.sure b sur) k = some s → SureReadAt (gul := gul) T.code k s := by
  intro k s hg
  rw [get_put] at hg
  by_cases e : b = k
  · rw [if_pos e] at hg; cases hg; subst e; exact h
  · rw [if_neg e] at hg; exact hr k s hg

theorem sweepMember_read {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd}
    {b : Bell} {ml : Tbl NeedOrd} {c : Cache} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml', c')) (hs : StOK scc ml top c)
    (hr : ReadOK (gul := gul) T c) : ReadOK (gul := gul) T c' := by
  obtain ⟨hen, hsr⟩ := st_env (gul := gul) H hs hr
  unfold sweepMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, hnm, o', ho, rfl, rfl, rfl⟩ := h
  obtain ⟨r, hr', hsur⟩ := memberSweep_sur ho
  have hraw := H.sweep scc ml top c b nm must r hnm hs hr hen hsr hr'
  have key : SureReadAt (gul := gul) T.code b o'.sur := by
    rw [hsur]
    exact sureReadAt_kept (gul := gul) (fun w hw => ⟨hs.c.sure b w hw, hr b w hw⟩) hraw
  exact readOK_put (gul := gul) hr b key

theorem doneMember_read {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd}
    {c : Cache} {o : MemOut TM} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : doneMember T scc keep b ml c = some (o, ml', c')) (hs : StOK scc ml [] c) (hr : ReadOK (gul := gul) T c)
    (hd : DrvAt T scc ml c b) : ReadOK (gul := gul) T c' := by
  obtain ⟨hen, hsr⟩ := st_env (gul := gul) H hs hr
  unfold doneMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, hnm, o', ho, rfl, rfl, rfl⟩ := h
  obtain ⟨r, st, hr', hsur⟩ := memberDone_sur ho
  have hraw := H.done scc ml c b nm r st hnm hs hr hen hsr hd hr'
  have key : SureReadAt (gul := gul) T.code b o'.sur := by
    rw [hsur]
    exact sureReadAt_kept (gul := gul) (fun w hw => ⟨hs.c.sure b w hw, hr b w hw⟩) hraw
  exact readOK_put (gul := gul) hr b key

/-! ## The induction over the compiles in time order -/

/-- (ENV) at every compile of a log. -/
abbrev LogRd (T : Tab) (log : List Ev) (gul : Noun := A 0) : Prop :=
  ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code

abbrev SwRd (T : Tab) (x : SwSt) (gul : Noun := A 0) : Prop := SwOK x ∧ ReadOK (gul := gul) T x.2.1 ∧ LogRd (gul := gul) T x.2.2

abbrev FinRd (T : Tab) (x : FinSt) (gul : Noun := A 0) : Prop := FinOK x ∧ ReadOK (gul := gul) T x.2.2.1 ∧ LogRd (gul := gul) T x.2.2.2

theorem mayOne_rd {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (x : SwSt)
    (b : Bell) (x' : SwSt) (hx : SwRd (gul := gul) T x) (h : mayOne T scc x b = some x') : SwRd (gul := gul) T x' := by
  refine ⟨mayOne_ok hmem x b x' hx.1 h, ?_⟩
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  have hst : StOK scc x.1 [] x.2.1 := ⟨hmem, hx.1.1, tblOK_nil, hx.1.2.1⟩
  refine ⟨sweepMember_read H hs hst hx.2.1, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env (gul := gul) H hst hx.2.1
  · exact hx.2.2 e he

theorem sweepOne_rd {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} {top : Tbl NeedOrd}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (htop : TblOK top) (x : Tick × SwSt) (b : Bell) (x' : Tick × SwSt)
    (hx : SwRd (gul := gul) T x.2) (h : sweepOne T scc top x b = some x') : SwRd (gul := gul) T x'.2 := by
  refine ⟨sweepOne_ok hmem htop x b x' hx.1 h, ?_⟩
  have hst : StOK scc x.2.1 top x.2.2.1 := ⟨hmem, hx.1.1, htop, hx.1.2.1⟩
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    refine ⟨sweepMember_read H hs hst hx.2.1, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact st_env (gul := gul) H hst hx.2.1
    · exact hx.2.2 e he
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, if_true] at h; cases h; exact hx.2
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      refine ⟨sweepMember_read H hs hst hx.2.1, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact st_env (gul := gul) H hst hx.2.1
      · exact hx.2.2 e he

theorem sweepLoop_rd {T : Tab} (H : RdHyp (gul := gul) T) {scc order : List Bell} {top : Tbl NeedOrd}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (htop : TblOK top) :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwRd (gul := gul) T x → sweepLoop T scc order top k st x = some x' → SwRd (gul := gul) T x'
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwRd (gul := gul) T r.2 := foldlM_inv (sweepOne T scc top) (fun y => SwRd (gul := gul) T y.2)
      (fun s a s' hs hh => sweepOne_rd (gul := gul) H hmem htop s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [if_pos ha] at h; cases h; exact hx
    · rw [if_neg ha] at h; exact sweepLoop_rd H hmem htop k _ r.2 x' hr' h

theorem finalOne_rd {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} {keep : Bool}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (x : FinSt) (b : Bell) (x' : FinSt) (hx : FinRd (gul := gul) T x)
    (hd : DrvAt T scc x.1 x.2.2.1 b) (h : finalOne T scc keep x b = some x') : FinRd (gul := gul) T x' := by
  refine ⟨finalOne_ok hmem x b x' hx.1 h, ?_⟩
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  have hst : StOK scc x.1 [] x.2.2.1 := ⟨hmem, hx.1.1, tblOK_nil, hx.1.2.2.1⟩
  refine ⟨doneMember_read H hs hst hx.2.1 hd, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env (gul := gul) H hst hx.2.1
  · exact hx.2.2 e he

theorem final_rd {T : Tab} (H : RdHyp (gul := gul) T) {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache}
    {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (hml : TblOK ml) (hc : CacheOK c) (hl : LogOK log)
    (hr : ReadOK (gul := gul) T c) (hlr : LogRd (gul := gul) T log) {order : List Bell} {c0 : Cache} (hmb : Total.Members T order)
    (ho : Total.OrderOK T scc order c0.nary) (hsame : ∀ b ∈ scc, b ∈ order) (hmln : MlN ml)
    (hc0 : c.nary = c0.nary) (h : final T scc keep ml c log = some (fin, c', log')) :
    ReadOK (gul := gul) T c' ∧ LogRd (gul := gul) T log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : FinRd (gul := gul) T (ml1, fin1, c1, log1) ∧ MlN ml1 ∧ c1.nary = c0.nary :=
    foldlM_inv_mem (finalOne T scc keep) (fun x : FinSt => FinRd (gul := gul) T x ∧ MlN x.1 ∧ x.2.2.1.nary = c0.nary)
      scc (ml, [], c, log) _
      (fun s a s' ha hs hh =>
        have hst := finalOne_stat hs.2.1 hh
        ⟨finalOne_rd H hmem s a s' hs.1 ⟨order, c0, hmb, ho, hsame a ha, hs.2.1, hs.2.2⟩ hh, hst.1,
          hst.2.1.trans hs.2.2⟩)
      ⟨⟨⟨hml, strOK_nil, hc, hl⟩, hr, hlr⟩, hmln, hc0⟩ hf
  exact ⟨hh.1.2.1, hh.1.2.2⟩

theorem compileScc_rd {T : Tab} (H : RdHyp (gul := gul) T) {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hc : CacheOK c) (hl : LogOK log)
    (hr : ReadOK (gul := gul) T c) (hlr : LogRd (gul := gul) T log) (ht : Total.TabOK T) (hmb : Total.Members T order)
    (ho : Total.OrderOK T scc order c.nary) (hsame : ∀ b ∈ scc, b ∈ order)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    ReadOK (gul := gul) T c' ∧ LogRd (gul := gul) T log' := by
  have hmem := compileScc_mem hc h
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hr, hlr⟩
  · rw [if_neg hall] at h
    by_cases hal : alone T scc = true
    · rw [if_pos hal] at h
      exact final_rd (gul := gul) H hmem tblOK_nil hc hl hr hlr hmb ho hsame (fun _ _ h => by cases h) rfl h
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : SwRd (gul := gul) T m := foldlM_inv (mayOne T scc) (SwRd (gul := gul) T)
        (fun s a s' hs hh => mayOne_rd (gul := gul) H hmem s a s' hs hh) order ([], c, log) m
        ⟨⟨tblOK_nil, hc, hl⟩, hr, hlr⟩ hm
      have h2 : SwRd (gul := gul) T x := sweepLoop_rd (gul := gul) H hmem h1.1.1 fuel _ ([], m.2.1, m.2.2) x
        ⟨⟨tblOK_nil, h1.1.2.1, h1.1.2.2⟩, h1.2.1, h1.2.2⟩ hx
      obtain ⟨hxn, hxc⟩ := sweeps_stat ht hmb ho hm hx
      exact final_rd (gul := gul) H hmem h2.1.1 h2.1.2.1 h2.1.2.2 h2.2.1 h2.2.2 hmb ho hsame hxn hxc hf

theorem compileAll_rd {T : Tab} (H : RdHyp (gul := gul) T) (ht : Total.TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache)
    (log : List Ev) (c' : Cache) (log' : List Ev), CacheOK c → LogOK log → ReadOK (gul := gul) T c → LogRd (gul := gul) T log →
    (∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) → ListStat T l c →
    compileAll T fuel l c log = some (c', log') → (CacheOK c' ∧ LogOK log') ∧ ReadOK (gul := gul) T c' ∧ LogRd (gul := gul) T log'
  | [], c, log, c', log', hc, hl, hr, hlr, _, _, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨hc, hl⟩, hr, hlr⟩
  | (scc, order) :: l, c, log, c', log', hc, hl, hr, hlr, hsame, hls, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    obtain ⟨-, hc1, hl1⟩ := compileScc_ok hc hl h1
    obtain ⟨hr1, hlr1⟩ := compileScc_rd (gul := gul) H hc hl hr hlr ht (hls.mem _ List.mem_cons_self) hls.order
      (hsame _ List.mem_cons_self) h1
    exact compileAll_rd H ht l c1 log1 c' log' hc1 hl1 hr1 hlr1
      (fun so hso => hsame so (List.mem_cons_of_mem _ hso)) (hls.tail ht h1) h2

/-! ## The result -/

/-- **(ENV) at every compile of a run of the driver**: `EnvOK` and `SureRead` of its environment, from `HotOK`,
(CAPE-NORM), (PURE) of the table and (SURE-OF) of one compile, with the totality track's statics of the table
and of the list (`Total.TabOK`, (L-SAME), (T-MEMBER), (L-ORDER)). -/
theorem env_of_run {T : Tab} (H : RdHyp (gul := gul) T) (ht : Total.TabOK T) {fuel : Nat} {l : List (List Bell × List Bell)}
    {c : Cache} {log : List Ev} (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2)
    (hmb : ∀ so, so ∈ l → Total.Members T so.2) (hord : Total.ListOrder T l (fun _ => False))
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  (compileAll_rd (gul := gul) H ht l _ _ c log cacheOK_empty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ h => by cases h) hsame (listStat_empty hmb hord) h).2.2

/-- The same at the compile of the code by subject on the cache of a run. -/
theorem env_of_unary {T : Tab} (H : RdHyp (gul := gul) T) (ht : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c : Cache}
    {log : List Ev} {scc order : List Bell} {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Ev}
    (hsame : ∀ so ∈ l ++ [(scc, order)], ∀ b ∈ so.1, b ∈ so.2)
    (hmb : ∀ so, so ∈ l ++ [(scc, order)] → Total.Members T so.2)
    (hord : Total.ListOrder T (l ++ [(scc, order)]) (fun _ => False))
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log))
    (hu : compileUnary T fuel scc order func c log = some (s, c', log')) :
    ∀ e ∈ log', EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code := by
  have hls := listStat_empty hmb hord
  have hlu := hls.run ht h
  obtain ⟨⟨hc, hl⟩, hr, hlr⟩ := compileAll_rd (gul := gul) H ht l _ _ c log cacheOK_empty (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by cases h) (fun so hso => hsame so (List.mem_append_left _ hso))
    hls.left h
  have hmem : ∀ b ∈ scc, b.less ≠ Sock.void := by
    unfold compileUnary at hu
    simp only [Option.bind_eq_some_iff] at hu
    obtain ⟨r, h1, -⟩ := hu
    exact compileScc_mem hc h1
  unfold compileUnary at hu
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨⟨fin, c1, log1⟩, h1, nm, -, hu⟩ := hu
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨s', -, -, rfl, rfl⟩ := hu
  obtain ⟨hf, hc1, hl1⟩ := compileScc_ok hc hl h1
  obtain ⟨hr1, hlr1⟩ := compileScc_rd (gul := gul) H hc hl hr hlr ht (hlu.mem _ List.mem_cons_self) hlu.order
    (hsame _ (List.mem_append_right _ List.mem_cons_self)) h1
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env (gul := gul) H ⟨hmem, tblOK_map hf, tblOK_nil, hc1⟩ hr1
  · exact hlr1 e he

end Drv
end Formalization.SkaModel.RunSpec
