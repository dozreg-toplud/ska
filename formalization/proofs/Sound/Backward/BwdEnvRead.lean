import proofs.Sound.Backward.BwdMine
import proofs.Sound.Backward.BwdShapeRun
import proofs.Sound.Compile.FinShapeFix
import proofs.Sound.Compile.FinShapeStart

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SURE-READ-T) of the driver's environment

(SURE-READ-T): where the sure need of a bell says "cell at the axis `z`" and the subject has an atom there, the
reference of the bell RETURNS the crash with the trace it was entered with (`SureReadAtT`, `BwdSure.lean`).  It is the
fact behind (SURE-T), which the converse of the contract takes where the compiled code crashes at a call without
entering the callee.  Here it is a theorem at every compile of a run of the driver, on the pattern of the forward
(SURE-READ) (`proofs/Sound/Compile/FinEnvRead.lean`), and beside it: the forward facts are those of
`proofs/Sound/Compile`, the total ones ride with them in pairs.

* `SureReadT env code`: (SURE-READ-T) of every bell at the sure need the environment reads.
* `sureOfSweepT_of`: (SURE-OF-T) of `+run-shape` from (SHAPE-SURE-T) (`runShape_sureT`).
* `sureOfDoneT_of_stat`: (SURE-OF-T) of `+run` at the driver's final compiles, by (SHAPE-SIM).
* `env_of_run_start2`, `env_of_unary_start2`: at every compile of a run from a start cache, (ENV) and with it
  `PureOKT` and `SureReadT` of the environment of the compile (`Env2`).

The text of the induction over the compiles (section 3) is that of the forward proof, taken by a script. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap consOrd)

/-! ## 1. (SURE-READ-T) of an environment -/

/-- **(SURE-READ-T) of an environment**: of every bell, at the sure need the environment reads for it. -/
def SureReadT (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop := ∀ b, SureReadAtT (gul := gul) code b (env.sure b)

theorem sureReadAtT_none (code : Bell → Option Nomm) (b : Bell) (hn : sockNorm b.less = true) :
    SureReadAtT (gul := gul) code b NeedOrd.none :=
  fun _ _ x hx z a h1 h2 _ => (sureAt_none_cell z b.less x a hn hx h1 h2).elim

theorem sureReadAtT_meet {code : Bell → Option Nomm} {b : Bell} (a : NeedOrd) {w : NeedOrd}
    (hw : ordNoLax w = true) (h : SureReadAtT (gul := gul) code b w) : SureReadAtT (gul := gul) code b (meetSure a w) :=
  fun nb hcb x hx z a' hs => h nb hcb x hx z a' (sureAt_meet z a w b.less hw hs)

theorem sureReadAtT_kept {code : Bell → Option Nomm} {b : Bell} {done keep : Bool} {was : Option NeedOrd}
    {sur : NeedOrd} (hw : ∀ w, was = some w → ordNoLax w = true ∧ SureReadAtT (gul := gul) code b w)
    (hs : SureReadAtT (gul := gul) code b sur) : SureReadAtT (gul := gul) code b (keptSur done keep was sur) := by
  unfold keptSur
  cases was with
  | none => exact hs
  | some w =>
    have h1 := (hw w rfl).2
    have h2 := sureReadAtT_meet (gul := gul) sur (hw w rfl).1 h1
    cases keep <;> cases done <;> simp <;> assumption

/-- Every entry of `sure.cache` satisfies (SURE-READ-T). -/
abbrev ReadOKT (T : Tab) (c : Cache) (gul : Noun := A 0) : Prop := ∀ b sur, get c.sure b = some sur → SureReadAtT (gul := gul) T.code b sur

/-- The two invariants of `sure.cache`: the forward one and the total one. -/
abbrev ReadOK2 (T : Tab) (c : Cache) (gul : Noun := A 0) : Prop := ReadOK (gul := gul) T c ∧ ReadOKT (gul := gul) T c

theorem sureReadT_envOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache)
    (hcn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hent : ReadOKT (gul := gul) T c) :
    SureReadT (gul := gul) (envOf T scc ml top c) T.code := by
  intro b nb hcb x hx z a hs
  have key : SureReadAtT (gul := gul) T.code b (sureOf T c b) := by
    unfold sureOf
    split
    · exact sureReadAtT_none (gul := gul) _ _ (hcn b nb hcb)
    · cases hg : get c.sure b with
      | none => exact sureReadAtT_none (gul := gul) _ _ (hcn b nb hcb)
      | some sur => exact hent b sur hg
  exact key nb hcb x hx z a hs

theorem pureOKT_envOf {T : Tab} (h : PureTabT (gul := gul) T) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) :
    PureOKT (gul := gul) (envOf T scc ml top c) T.code := h

/-- **What a compile has of its environment**: (ENV) (`EnvOK`, `SureRead`), (PURE-T), (SURE-READ-T). -/
abbrev EnvT (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  (EnvOK (gul := gul) env (sndOf code) code ∧ SureRead (gul := gul) env code) ∧ PureOKT (gul := gul) env code ∧ SureReadT (gul := gul) env code

/-- `EnvT` at a compile of a log. -/
abbrev Env2 (T : Tab) (e : Ev) (gul : Noun := A 0) : Prop := EnvT (gul := gul) (e.env T) T.code

/-! ## 2. (SURE-OF-T) of one compile -/

/-- **(SURE-OF-T) of `+run-shape`**: the `+sure-of` of a compile of a sweep is read first, and the reference
returns the crash. -/
def SureOfSweepT (T : Tab) (gul : Noun := A 0) : Prop :=
  ∀ (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm) (mi : Rets) (must : Bool)
    (r : SweepRes),
    T.inl b = some nm → StOK scc ml top c → EnvT (gul := gul) (envOf T scc ml top c) T.code →
    (envOf T scc ml top c).rets b = some mi →
    sweepRes ((senvOf T scc ml top c).withMine mi) must nm b.less (T.held b).1 (T.held b).2 = some r →
    SureReadAtT (gul := gul) T.code b r.sur

/-- **(SURE-OF-T) of `+run`** at the driver's final compiles. -/
def SureOfDoneT (T : Tab) (gul : Noun := A 0) : Prop :=
  ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm) (mi : Rets) (r : MemRes LS)
    (st : GenSf TM),
    T.inl b = some nm → StOK scc ml [] c → EnvT (gul := gul) (envOf T scc ml [] c) T.code → DrvAt T scc ml c b →
    (envOf T scc ml [] c).rets b = some mi →
    memberRes ((envOf T scc ml [] c).withMine mi) (sndOf T.code) nm b.less (T.held b).1 (T.held b).2 = some (r, st) →
    SureReadAtT (gul := gul) T.code b r.sur

/-- The environment of `+run-shape` at a state of the driver satisfies what (SHAPE-SURE-T) takes. -/
theorem shEnvT_senvOf {T : Tab} (hc : CodeOK libT T.code) {scc : List Bell} {ml top : Tbl NeedOrd} {c : Cache}
    (he : EnvT (gul := gul) (envOf T scc ml top c) T.code) : ShEnvT (gul := gul) (senvOf T scc ml top c) where
  hc := hc
  pure := fun b hb nb hnb x hx t => by
    obtain ⟨m, v, hv⟩ := he.2.1 b nb (Or.inr hb) hnb x hx t
    exact ⟨v, Ev.nommF hv⟩
  sure := fun b nb hnb x hx z a h1 h2 t => he.2.2 b nb hnb x hx z a h1 h2 t
  nolax := he.1.1.nolax

/-- **(SURE-OF-T) of `+run-shape`**: from `CodeOK`, (CAPE-NORM) and (INLINE). -/
theorem sureOfSweepT_of {T : Tab} (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hi : InlAnnot T) : SureOfSweepT (gul := gul) T := by
  intro scc ml top c b nm mi must r hinl _ he hmi hsw nb hnb x hx z a h1 h2 t
  unfold sweepRes at hsw
  cases hless : b.less with
  | void => rw [hless] at hsw; cases hsw
  | mk cape d =>
    rw [hless] at hsw
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsw
    obtain ⟨⟨l, st⟩, hrun, col, -, shape, -, sur, hsur, rfl⟩ := hsw
    have H := (shEnvT_senvOf (gul := gul) hc he).withMine mi
    have hnot : ¬ HasS l.sure x :=
      sureOfS_read (d := d) hsur (by rw [← hless]; exact hn b nb hnb) (by rw [← hless]; exact hx)
        (by rw [← hless]; exact h1) h2
    have hA := hi b nm hinl
    obtain ⟨r', hr', ho⟩ := runShape_sureT H hrun ⟨_, _, hA, hx⟩ hnot t
    obtain ⟨m', hm'⟩ := hr'.exists
    have hmk := (nomm_agree libT gul T.code hc hA hx t r').mpr ⟨m', hm'⟩
    obtain ⟨m, hm⟩ := (nomm_agree libT gul T.code hc (hc b nb hnb) hx t r').mp hmk
    rcases ho with e | ⟨v, e, hl⟩
    · exact ⟨m, by rw [← e]; exact hm⟩
    · -- the product has the pairs of the shape of the member (the field `rets` of `EnvOK`), so it does not lack
      -- the goal `%done`
      rw [e] at hm
      exact absurd hl (lacks_done (he.1.1.rets b mi hmi nb hnb x hx m t v hm))

/-- **(SURE-OF-T) of `+run` at the driver's final compiles**, from (SHAPE-SIM) at the compile (`simAt_member`,
`sur_of_sum`) and (SURE-OF-T) of `+run-shape`. -/
theorem sureOfDoneT_of_stat {T : Tab} (hT : HotOK T) (htb : Total.TabOK T) (hsw : SureOfSweepT (gul := gul) T) :
    SureOfDoneT (gul := gul) T := by
  intro scc ml c b nm mi r st hinl hst he hd hmi hm
  obtain ⟨order, c0, hmb, hoo, hb, hml, hc, hR⟩ := hd
  obtain ⟨rs, hrs, hw⟩ := simAt_member hT htb hmb hoo hb hml hc hR hst hinl hm
  have e := sur_of_sum hrs hm hw
  rw [← e]
  exact hsw scc ml [] c b nm mi true rs hinl hst he hmi hrs

/-- What the induction takes of the table: `RdHyp` and its total counterparts. -/
structure RdHyp2 (T : Tab) (gul : Noun := A 0) : Prop where
  fwd : RdHyp (gul := gul) T
  pureT : PureTabT (gul := gul) T
  doneT : SureOfDoneT (gul := gul) T
  sweepT : SureOfSweepT (gul := gul) T

/-- `RdHyp2` from the statics of the table, (PURE) and (PURE-T) of the table, and (INLINE). -/
theorem rdHyp2_of {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hp : PureTab (gul := gul) T) (hpT : PureTabT (gul := gul) T)
    (hi : InlAnnot T) (htb : Total.TabOK T) : RdHyp2 (gul := gul) T :=
  ⟨⟨hT, hn, hp, sureOfDone_of_stat hT htb (sureOfSweep_of hc hn hi), sureOfSweep_of hc hn hi⟩, hpT,
    sureOfDoneT_of_stat hT htb (sureOfSweepT_of hc hn hi), sureOfSweepT_of hc hn hi⟩

/-- `EnvT` at a state under the invariants. -/
theorem st_env2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} {ml top : Tbl NeedOrd} {c : Cache}
    (hs : StOK scc ml top c) (hr : ReadOK2 (gul := gul) T c) : EnvT (gul := gul) (envOf T scc ml top c) T.code :=
  ⟨st_env H.fwd hs hr.1, pureOKT_envOf H.pureT scc ml top c, sureReadT_envOf T scc ml top c H.fwd.norm hr.2⟩

/-- `EnvT` in the environment of a compile that the driver ran (`Ev.env`: the environment of the state with the
shape of the member as `mine.gen`), at a state under the invariants. -/
theorem st_env2E {T : Tab} (H : RdHyp2 (gul := gul) T) {e : Ev} (hs : StOK e.scc e.ml e.top e.c)
    (hr : ReadOK2 (gul := gul) T e.c) : Env2 (gul := gul) T e :=
  have h := st_env2 (gul := gul) H hs hr
  ⟨⟨h.1.1.withMine e.mine, (sureRead_withMine (gul := gul) _ e.mine T.code).2 h.1.2⟩, h.2.1, h.2.2⟩

theorem readOKT_put {T : Tab} {c : Cache} (hr : ReadOKT (gul := gul) T c) (b : Bell) {sur : NeedOrd}
    (h : SureReadAtT (gul := gul) T.code b sur) : ∀ k s, get (put c.sure b sur) k = some s → SureReadAtT (gul := gul) T.code k s := by
  intro k s hg
  rw [get_put] at hg
  by_cases e : b = k
  · rw [ite_eq_left e] at hg; cases hg; subst e; exact h
  · rw [ite_eq_right e] at hg; exact hr k s hg

theorem sweepMember_read2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd}
    {b : Bell} {ml : Tbl NeedOrd} {c : Cache} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml', c')) (hs : StOK scc ml top c)
    (hr : ReadOK2 (gul := gul) T c) : ReadOK2 (gul := gul) T c' := by
  refine ⟨sweepMember_read H.fwd h hs hr.1, ?_⟩
  have he := st_env2 (gul := gul) H hs hr
  unfold sweepMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, hnm, mi, hmi, o', ho, rfl, rfl, rfl⟩ := h
  obtain ⟨r, hr', hsur⟩ := memberSweep_sur ho
  have hraw := H.sweepT scc ml top c b nm mi must r hnm hs he hmi hr'
  have key : SureReadAtT (gul := gul) T.code b o'.sur := by
    rw [hsur]
    exact sureReadAtT_kept (gul := gul) (fun w hw => ⟨hs.c.sure b w hw, hr.2 b w hw⟩) hraw
  exact readOKT_put (gul := gul) hr.2 b key

theorem doneMember_read2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd}
    {c : Cache} {o : MemOut TM} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : doneMember T scc keep b ml c = some (o, ml', c')) (hs : StOK scc ml [] c) (hr : ReadOK2 (gul := gul) T c)
    (hd : DrvAt T scc ml c b) : ReadOK2 (gul := gul) T c' := by
  refine ⟨doneMember_read H.fwd h hs hr.1 hd, ?_⟩
  have he := st_env2 (gul := gul) H hs hr
  unfold doneMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, hnm, mi, hmi, o', ho, rfl, rfl, rfl⟩ := h
  obtain ⟨r, st, hr', hsur⟩ := memberDone_sur ho
  have hraw := H.doneT scc ml c b nm mi r st hnm hs he hd hmi hr'
  have key : SureReadAtT (gul := gul) T.code b o'.sur := by
    rw [hsur]
    exact sureReadAtT_kept (gul := gul) (fun w hw => ⟨hs.c.sure b w hw, hr.2 b w hw⟩) hraw
  exact readOKT_put (gul := gul) hr.2 b key

/-! ## The induction over the compiles in time order -/

/-- (ENV) at every compile of a log. -/
abbrev LogRd2 (T : Tab) (log : List Ev) (gul : Noun := A 0) : Prop :=
  ∀ e ∈ log, Env2 (gul := gul) T e

abbrev SwRd2 (T : Tab) (x : SwSt) (gul : Noun := A 0) : Prop := SwOK x ∧ ReadOK2 (gul := gul) T x.2.1 ∧ LogRd2 (gul := gul) T x.2.2

abbrev FinRd2 (T : Tab) (x : FinSt) (gul : Noun := A 0) : Prop := FinOK x ∧ ReadOK2 (gul := gul) T x.2.2.1 ∧ LogRd2 (gul := gul) T x.2.2.2

theorem mayOne_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (x : SwSt)
    (b : Bell) (x' : SwSt) (hx : SwRd2 (gul := gul) T x) (h : mayOne T scc x b = some x') : SwRd2 (gul := gul) T x' := by
  refine ⟨mayOne_ok hmem x b x' hx.1 h, ?_⟩
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  have hst : StOK scc [] x.1 x.2.1 := ⟨hmem, tblOK_nil, hx.1.1, hx.1.2.1⟩
  refine ⟨sweepMember_read2 H hs hst hx.2.1, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env2E (gul := gul) H hst hx.2.1
  · exact hx.2.2 e he

theorem sweepOne_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} {top : Tbl NeedOrd}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (htop : TblOK top) (x : Tick × SwSt) (b : Bell) (x' : Tick × SwSt)
    (hx : SwRd2 (gul := gul) T x.2) (h : sweepOne T scc top x b = some x') : SwRd2 (gul := gul) T x'.2 := by
  refine ⟨sweepOne_ok hmem htop x b x' hx.1 h, ?_⟩
  have hst : StOK scc x.2.1 top x.2.2.1 := ⟨hmem, hx.1.1, htop, hx.1.2.1⟩
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    refine ⟨sweepMember_read2 H hs hst hx.2.1, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact st_env2E (gul := gul) H hst hx.2.1
    · exact hx.2.2 e he
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, ite_true] at h; cases h; exact hx.2
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      refine ⟨sweepMember_read2 H hs hst hx.2.1, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact st_env2E (gul := gul) H hst hx.2.1
      · exact hx.2.2 e he

theorem sweepLoop_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc order : List Bell} {top : Tbl NeedOrd}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (htop : TblOK top) :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwRd2 (gul := gul) T x → sweepLoop T scc order top k st x = some x' → SwRd2 (gul := gul) T x'
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwRd2 (gul := gul) T r.2 := foldlM_inv (sweepOne T scc top) (fun y => SwRd2 (gul := gul) T y.2)
      (fun s a s' hs hh => sweepOne_rd2 (gul := gul) H hmem htop s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha] at h; cases h; exact hx
    · rw [ite_eq_right ha] at h; exact sweepLoop_rd2 H hmem htop k _ r.2 x' hr' h

theorem finalOne_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} {keep : Bool}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (x : FinSt) (b : Bell) (x' : FinSt) (hx : FinRd2 (gul := gul) T x)
    (hd : DrvAt T scc x.1 x.2.2.1 b) (h : finalOne T scc keep x b = some x') : FinRd2 (gul := gul) T x' := by
  refine ⟨finalOne_ok hmem x b x' hx.1 h, ?_⟩
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  have hst : StOK scc x.1 [] x.2.2.1 := ⟨hmem, hx.1.1, tblOK_nil, hx.1.2.2.1⟩
  refine ⟨doneMember_read2 H hs hst hx.2.1 hd, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env2E (gul := gul) H hst hx.2.1
  · exact hx.2.2 e he

theorem final_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache}
    {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (hml : TblOK ml) (hc : CacheOK c) (hl : LogOK log)
    (hr : ReadOK2 (gul := gul) T c) (hlr : LogRd2 (gul := gul) T log) {order : List Bell} {c0 : Cache} (hmb : Total.Members T order)
    (ho : Total.OrderOK T scc order c0.nary) (hsame : ∀ b ∈ scc, b ∈ order) (hmln : MlN ml)
    (hc0 : c.nary = c0.nary) (hR : RetsCover T c order) (h : final T scc keep ml c log = some (fin, c', log')) :
    ReadOK2 (gul := gul) T c' ∧ LogRd2 (gul := gul) T log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : FinRd2 (gul := gul) T (ml1, fin1, c1, log1) ∧ MlN ml1 ∧ c1.nary = c0.nary ∧
      RetsCover T c1 order :=
    foldlM_inv_mem (finalOne T scc keep) (fun x : FinSt => FinRd2 (gul := gul) T x ∧ MlN x.1 ∧ x.2.2.1.nary = c0.nary ∧
        RetsCover T x.2.2.1 order)
      scc (ml, [], c, log) _
      (fun s a s' ha hs hh =>
        have hst := finalOne_stat hs.2.1 hh
        ⟨finalOne_rd2 H hmem s a s' hs.1 ⟨order, c0, hmb, ho, hsame a ha, hs.2.1, hs.2.2.1, hs.2.2.2⟩ hh, hst.1,
          hst.2.1.trans hs.2.2.1, hs.2.2.2.of_rets (finalOne_rets hh)⟩)
      ⟨⟨⟨hml, strOK_nil, hc, hl⟩, hr, hlr⟩, hmln, hc0, hR⟩ hf
  exact ⟨hh.1.2.1, hh.1.2.2⟩

theorem compileScc_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hc : CacheOK c) (hl : LogOK log)
    (hr : ReadOK2 (gul := gul) T c) (hlr : LogRd2 (gul := gul) T log) (ht : Total.TabOK T) (hmb : Total.Members T order)
    (ho : Total.OrderOK T scc order c.nary) (hR : RetsCover T c order) (hsame : ∀ b ∈ scc, b ∈ order)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    ReadOK2 (gul := gul) T c' ∧ LogRd2 (gul := gul) T log' := by
  have hmem := compileScc_mem hc h
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hr, hlr⟩
  · rw [ite_eq_right hall] at h
    by_cases hal : alone T scc = true
    · rw [ite_eq_left hal] at h
      exact final_rd2 (gul := gul) H hmem tblOK_nil hc hl hr hlr hmb ho hsame (fun _ _ h => by cases h) rfl hR h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : SwRd2 (gul := gul) T m := foldlM_inv (mayOne T scc) (SwRd2 (gul := gul) T)
        (fun s a s' hs hh => mayOne_rd2 (gul := gul) H hmem s a s' hs hh) (order ++ order) ([], c, log) m
        ⟨⟨tblOK_nil, hc, hl⟩, hr, hlr⟩ hm
      have h2 : SwRd2 (gul := gul) T x := sweepLoop_rd2 (gul := gul) H hmem h1.1.1 fuel _ ([], m.2.1, m.2.2) x
        ⟨⟨tblOK_nil, h1.1.2.1, h1.1.2.2⟩, h1.2.1, h1.2.2⟩ hx
      obtain ⟨hxn, hxc⟩ := sweeps_stat ht hmb ho hm hx
      exact final_rd2 (gul := gul) H hmem h2.1.1 h2.1.2.1 h2.1.2.2 h2.2.1 h2.2.2 hmb ho hsame hxn hxc
        (hR.of_rets (sweeps_rets hm hx)) hf

theorem compileAll_rd2 {T : Tab} (H : RdHyp2 (gul := gul) T) (ht : Total.TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache)
    (log : List Ev) (c' : Cache) (log' : List Ev), CacheOK c → LogOK log → ReadOK2 (gul := gul) T c → LogRd2 (gul := gul) T log →
    (∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) → ListStat T l c →
    compileAll T fuel l c log = some (c', log') → (CacheOK c' ∧ LogOK log') ∧ ReadOK2 (gul := gul) T c' ∧ LogRd2 (gul := gul) T log'
  | [], c, log, c', log', hc, hl, hr, hlr, _, _, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨hc, hl⟩, hr, hlr⟩
  | (scc, order) :: l, c, log, c', log', hc, hl, hr, hlr, hsame, hls, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    obtain ⟨-, hc1, hl1⟩ := compileScc_ok hc hl h1
    obtain ⟨hr1, hlr1⟩ := compileScc_rd2 (gul := gul) H hc hl hr hlr ht (hls.mem _ List.mem_cons_self) hls.order
      hls.cover
      (hsame _ List.mem_cons_self) h1
    exact compileAll_rd2 H ht l c1 log1 c' log' hc1 hl1 hr1 hlr1
      (fun so hso => hsame so (List.mem_cons_of_mem _ hso)) (hls.tail ht h1) h2

/-! ## 4. The result -/

/-- **`EnvT` at every compile of a run of the driver from a start cache**: (ENV), (PURE-T) and (SURE-READ-T) of the
environment of the compile. -/
theorem env_of_run_start2 {T : Tab} (H : RdHyp2 (gul := gul) T) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK2 (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, Env2 (gul := gul) T e :=
  (compileAll_rd2 (gul := gul) H htb l _ _ c log hc0 (fun _ h => by cases h) hr0 (fun _ h => by cases h) hsame hls h).2.2

/-- **(ENV) at every compile of the run and of `+compile-unary` behind it, from a start cache.** -/
theorem env_of_unary_start2 {T : Tab} (H : RdHyp2 (gul := gul) T) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)}
    {c0 c : Cache} {log : List Ev} {scc order : List Bell} {func : Bell} {s : Straight TM} {c' : Cache}
    {log' : List Ev} (hsame : ∀ so ∈ l ++ [(scc, order)], ∀ b ∈ so.1, b ∈ so.2)
    (hls : ListStat T (l ++ [(scc, order)]) c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK2 (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log))
    (hu : compileUnary T fuel scc order func c log = some (s, c', log')) :
    ∀ e ∈ log', Env2 (gul := gul) T e := by
  have hlu := hls.run htb h
  obtain ⟨⟨hc, hl⟩, hr, hlr⟩ := compileAll_rd2 (gul := gul) H htb l _ _ c log hc0 (fun _ h => by cases h) hr0
    (fun _ h => by cases h) (fun so hso => hsame so (List.mem_append_left _ hso)) hls.left h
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
  obtain ⟨hr1, hlr1⟩ := compileScc_rd2 (gul := gul) H hc hl hr hlr htb (hlu.mem _ List.mem_cons_self) hlu.order
    hlu.cover
    (hsame _ (List.mem_append_right _ List.mem_cons_self)) h1
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env2 (gul := gul) H ⟨hmem, tblOK_map hf, tblOK_nil, hc1⟩ hr1
  · exact hlr1 e he

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms
