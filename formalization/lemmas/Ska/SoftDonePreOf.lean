import lemmas.Ska.DownParVEmit
import lemmas.Ska.RawInvSoftEmit

/-!
# `ArgLt` as a run fact (track W28)

C6's `SoftDonePre` (`Ska/DownParVEmit.lean`) asks, where `+soft-done` starts, `ArgLt g3.g.blocks
g3.g.re`: every jump argument is below `re` (EXECUTED by `checks/Ska/DownParDistCheck.lean`).  It is
not a fact every step keeps on its own: the thread of `+sect` passes as arguments the sources of the
proxies its branches made (`cond`), and `+proxy` records any register as a source.  With the sources
it is: `Comp.ArgC` (`Ska/RunTotal.lean`: every jump argument and every source of `cond` below `re`)
is a field of every growth (`Comp.UpP.arg`): `+emit` of a block with `BlkN` (whose jumps pass
registers below `re`, `blkN_hopP`), `+emir` (the kids of `+fork-need` pass its fresh registers),
`+insert-hop`, `+proxy` of a register below `re` (`+fork`'s test register, the register of
`+collapse-lazy-atom`), the thread of `+sect` (`sectFold_lt`: the accumulator holds old arguments,
sources of `cond`, fresh registers; `branchesT` reads the sources at the snapshot `condBetween`).

* `ArgC.argLt`, `argC_gen0`, `argLt_quiet`;
* **`argLt_softDone`**: `ArgLt` where `+soft-done` starts, from `RunPre` and `SoftCases` (the run's
  `UpW` from the empty state, `Comp.runLCS2_ret`; `+need-ord-alloc-regs` and `+coerce-lazy` are quiet);
* `argLt_of_up`, **`argLt_forkStart`** (track W28b): `ArgLt` where `+fork` starts (C8's premise (iv)),
  at the state after the `%6`'s `+re`, from `ArgC` at a state the run grew from (`argC_gen0`);
* **`softDonePre_of`** (track W28b): `SoftDonePre` with `ArgLt` and `head ≠ last` discharged, from
  `RunPre`, `SoftCases`, `CovNode`, and, per entry where its `+soft-emit` starts, `hl` and `MeanRub`;
* (track W28g) `softCutM_reg`, `softCutsM_reg`, `softConsM_reg`: the registers `+soft-cut` and
  `+soft-cons` hand on; **`meanRub_of`**: `MeanRub` from its `OkAt` half `MeanRubOk` where the sources of
  `req` and the need's registers are below `re`; `SoftEmitAsk` is `MeanRubOk` alone.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

theorem getJmps_eq_finJumps (f : Termin) : getJmps f = finJumps f := by cases f <;> rfl

/-- `Comp.ArgC` gives C6's `ArgLt`. -/
theorem ArgC.argLt {g : Comp.Gen Map} (h : ArgC g) : ArgLt g.blocks g.re :=
  fun y b j r e hj hr => h.1 y b j r e (by rw [← getJmps_eq_finJumps]; exact hj) hr

theorem argC_gen0 : ArgC (gen0 : Comp.Gen Map) :=
  ⟨fun _ _ _ _ e => by simp [gen0, HoonMap.get_empty] at e, fun _ _ e => by simp [gen0, HoonMap.get_empty] at e⟩

/-- A quiet step keeps `ArgLt` along a growth of `re`. -/
theorem argLt_quiet {g g' : Comp.Gen Map} (h : ArgLt g.blocks g.re) (q : Quiet g g') (hr : g.re ≤ g'.re) :
    ArgLt g'.blocks g'.re := fun k b' j r hb' hj hr' =>
  Nat.lt_of_lt_of_le (allB_quiet (PB := fun _ f => ∀ j ∈ getJmps f, ∀ r, some r ∈ j.args → r < g.re)
    (fun k b hb j hj r hr => h k b j r hb hj hr) q k b' hb' j hj r hr') hr

/-- **`ArgLt` where `+soft-done` starts** (track W28; the first conjunct of `SoftDonePre`): the run
keeps `ArgC` (`UpP.arg`) from the empty state; `+need-ord-alloc-regs` and `+coerce-lazy` are quiet
and grow `re`. -/
theorem argLt_softDone {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need} {g2 : Comp.Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2))
    (h3 : coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3)) :
    ArgLt g3.g.blocks g3.g.re := by
  obtain ⟨π', w, -⟩ := (Comp.runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hC (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)).at h1
  have A1 : ArgC g1.g := w.1.arg argC_gen0
  have q2 := (kdl_qm_needOrd ord).q _ _ _ h2
  have r2 := ((nrk_needOrdAllocRegs ord).rb g1.g _ g2 h2).1
  have hC' : CoerceOK S Map := coerceOK_holds
  exact argLt_quiet (argLt_quiet (ArgC.argLt A1) q2 r2) ((qs_coerceLazyLS nedFinal less _ _).q _ _ _ h3)
    (hC'.re _ _ _ _ _ _ _ h3)

/-- **`ArgLt` at every state a growth reaches** from a state with `ArgC` (`ArgC` is the field
`UpP.arg` of every growth). -/
theorem argLt_of_up {g0 g : Comp.Gen Map} {P : Comp.Gen Map → Prop} (h0 : ArgC g0) (u : Up g0 g P) :
    ArgLt g.blocks g.re :=
  ArgC.argLt (u.arg h0)

/-- **`ArgLt` where `+fork` starts** (track W28b; C8's premise (iv), `hA : ArgLt g.blocks g.re` of
`downParV_forkL` / `downParV_forkStack` at the state `+fork` is handed): `sixNextForkT` takes `+re` at
the `%6`'s start `g` and hands the state after it, `ga`, to `forkL nex rc` with `rc` the register just
taken.  The run grows from the empty state (`argC_gen0`) to `g` (`Up`, the run's `UpW` up to the `%6`,
e.g. `w.1` of `runLCS2_ret`'s steps), so `ArgLt` holds at `ga`, and `rc` is below its `re` (the premise
`rc < re` of `forkL_ret`). -/
theorem argLt_forkStart {g0 g ga : Comp.Gen Map} {P : Comp.Gen Map → Prop} {rc : Nat} (h0 : ArgC g0)
    (u : Up g0 g P) (e : (re : CM Map Nat) g = some (rc, ga)) : ArgLt ga.blocks ga.re ∧ rc < ga.re := by
  obtain ⟨r, g', e', rfl, u', hre, -⟩ := ret_re' g
  rw [e'] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨ArgC.argLt (u'.arg (u.arg h0)), by omega⟩

/-! ## `hl` (track W28c) -/

/-- `RSince` gives C6's reach. -/
theorem _root_.Formalization.SkaModel.Comp.RSince.rfrom {g : Comp.Gen Map} {L x z : Nat} (h : RSince g L x z) : RFrom g.blocks x z := by
  induction h with
  | refl => exact RFrom.refl _
  | step _ _ hb hj _ ih => exact RFrom.step hb (by rw [getJmps_eq_finJumps]; exact hj) ih

/-- **`hl` where `+soft-done` starts** (track W28c): at every entry of the soft map, the head reaches
`last` through blocks made after `last` (`SoftEntG.hl`, made at `+soft-bond`, kept by `UpP.reach`). -/
theorem softHl_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need} {g2 : Comp.Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz)
    (h3 : coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3)) :
    ∀ k s, HoonMap.get g3.soft k = some s → RSince g3.g (s.last + 1) s.head s.last :=
  fun k s hs => ((Comp.softEnt_fin hpre hC h1 h2 hcov h3).2.1 k s hs).hl

/-- **A path is kept by a step that keeps the blocks it passes** (track W28c): those reached from `x0`
before `z`. -/
theorem rsince_keep {g g' : Comp.Gen Map} {L x0 : Nat} (hbo : g.bo ≤ g'.bo) {x z : Nat} (hp : RSince g L x z) :
    RSince g L x0 x →
    (∀ y, RSince g L x0 y → y ≠ z → y < g.bo → HoonMap.get g'.blocks y = HoonMap.get g.blocks y) →
    RSince g' L x z := by
  induction hp with
  | refl => exact fun _ _ => RSince.refl _
  | @step x z b j hL hlt hb hj _ ih =>
    intro hx hk
    by_cases e : x = z
    · subst e; exact RSince.refl _
    · exact RSince.step hL (Nat.lt_of_lt_of_le hlt hbo) (by rw [hk x hx e hlt]; exact hb) hj
        (ih (hx.trans (RSince.step hL hlt hb hj (RSince.refl _))) hk)

/-- **`+soft-done`'s loop over entries keeps every block off their labels** (track W28c; K1's
`wo_softEmit`: `+soft-emit` writes at its entry's labels and fresh ones). -/
theorem softDoneL_keep [MapKeys Map] (K : Nat → Prop) : ∀ (pre : List (Nat × SoftCall)) {g g' : Comp.Gen Map} {u : Unit},
    (∀ p ∈ pre, ∀ y, K y → ¬ SoftLab p.2 y) → (softDoneL softEmit pre : CM Map Unit) g = some (u, g') →
    g.bo ≤ g'.bo ∧ ∀ y, K y → y < g.bo → HoonMap.get g'.blocks y = HoonMap.get g.blocks y
  | [], g, g', u, _, e => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | (o, s) :: rest, g, g', u, hK, e => by
    obtain ⟨u1, g1, e1, k1⟩ := bind_some e
    obtain ⟨b1, f1⟩ := (wo_softEmit o s).wo _ _ _ e1
    obtain ⟨b2, f2⟩ := softDoneL_keep K rest (fun p hp => hK p (List.mem_cons_of_mem _ hp)) k1
    exact ⟨Nat.le_trans b1 b2, fun y hy hlt => (f2 y hy (Nat.lt_of_lt_of_le hlt b1)).trans
      (f1 y hlt (hK _ List.mem_cons_self y hy))⟩

/-- **`hl` where each `+soft-emit` starts** (track W28c), from `hl` where `+soft-done` starts
(`softHl_fin`) and a fact of that state: no label the head reaches before `last` through blocks made
after `last` (track W28f: the key `last + 1` on) is a label of an earlier entry (`softDoneL_keep`,
`rsince_keep`). -/
theorem hl_softDoneL [MapKeys Map] {g3 g : Comp.Gen Map} {s : SoftCall} {pre : List (Nat × SoftCall)}
    (hl : RSince g3 (s.last + 1) s.head s.last)
    (hA : ∀ y, RSince g3 (s.last + 1) s.head y → y ≠ s.last → ∀ p ∈ pre, ¬ SoftLab p.2 y)
    (hd : (softDoneL softEmit pre : CM Map Unit) g3 = some ((), g)) : RFrom g.blocks s.head s.last := by
  obtain ⟨hbo, hk⟩ := softDoneL_keep (fun y => RSince g3 (s.last + 1) s.head y ∧ y ≠ s.last) pre
    (fun p hp y hy => hA y hy.1 hy.2 p hp) hd
  exact (rsince_keep hbo hl (RSince.refl _) fun y hy hne hlt => hk y ⟨hy, hne⟩ hlt).rfrom

/-! ## `MeanRub` by the sources of `rub` (track W28g)

`+soft-cons` answers, at the axis `1` of the callee's subject, the register of the top `+soft-cut`
handed on at that axis (a source of `req`, or a register the cut took), else the root register of
the entry's need (`%this`, `%both`), else a register it takes.  So `rub < re` is a run fact (the
sources of `req`, `softSrc_fin`, and the need's registers, `SoftEntP.nb`, are below `re`), and
`MeanRub` is its `OkAt` half (`MeanRubOk`) alone (`meanRub_of`). -/

/-- **A top of `+soft-cut` passes its source or a register the cut took** (track W28g). -/
theorem softCutM_reg (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need) (g : Comp.Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutM axs sur k src ned : CM Map _) g = some (x, g') →
        g.re ≤ g'.re ∧ ∀ t ∈ x.2, t.2.1 = src ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re)
  | _, Need.none, g, x, g', e => by
    unfold softCutM at e
    simp only [pure_apply] at e; cases e
    exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
  | src, Need.this r, g, x, g', e => by
    unfold softCutM at e
    rcases hl : axs.lookup r with _ | q
    · simp only [hl] at e
      split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
    · simp only [hl] at e
      simp only [pure_apply] at e; cases e
      exact ⟨Nat.le_refl _, fun t ht => Or.inl (by rw [List.mem_singleton.mp ht])⟩
  | src, Need.pair a b, g, x, g', e => by
    have go : ∀ g x g', ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') →
          g.re ≤ g'.re ∧ ∀ t ∈ x.2, t.2.1 = src ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re) := by
      intro g x g' e
      obtain ⟨rh, g1, e1, e⟩ := bind_some e
      obtain ⟨rt, g2, e2, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      obtain ⟨rfl, rfl⟩ := re_eq e1
      obtain ⟨rfl, rfl⟩ := re_eq e2
      obtain ⟨m3, t3⟩ := softCutM_reg axs sur k _ a _ _ _ e3
      obtain ⟨m4, t4⟩ := softCutM_reg axs sur k _ b _ _ _ e4
      simp only at m3 t3 m4 t4 ⊢
      refine ⟨by omega, fun t ht => Or.inr ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · rcases t3 t ht with h | h <;> omega
      · rcases t4 t ht with h | h <;> omega
    unfold softCutM at e
    split at e
    · simp only [pure_apply] at e; cases e
      exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
    · split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        exact ⟨Nat.le_refl _, fun t ht => Or.inl (by rw [List.mem_singleton.mp ht])⟩
      · exact go g x g' e
    · exact go g x g' e
  | src, Need.both r a b, g, x, g', e => by
    have go : ∀ g x g', ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') →
          g.re ≤ g'.re ∧ ∀ t ∈ x.2, t.2.1 = src ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re) := by
      intro g x g' e
      split at e
      · cases e
      obtain ⟨rh, g1, e1, e⟩ := bind_some e
      obtain ⟨rt, g2, e2, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      obtain ⟨rfl, rfl⟩ := re_eq e1
      obtain ⟨rfl, rfl⟩ := re_eq e2
      obtain ⟨m3, t3⟩ := softCutM_reg axs sur k _ a _ _ _ e3
      obtain ⟨m4, t4⟩ := softCutM_reg axs sur k _ b _ _ _ e4
      simp only at m3 t3 m4 t4 ⊢
      refine ⟨by omega, fun t ht => Or.inr ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · rcases t3 t ht with h | h <;> omega
      · rcases t4 t ht with h | h <;> omega
    unfold softCutM at e
    rcases hs : softAxis axs (Need.both r a b) with _ | _ | q
    · simp only [hs] at e; simp only [pure_apply] at e; cases e
      exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
    · simp only [hs] at e; exact go g x g' e
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq] at e; cases e
      · simp only [hs, hq] at e; simp only [pure_apply] at e; cases e
        exact ⟨Nat.le_refl _, fun t ht => Or.inl (by rw [List.mem_singleton.mp ht])⟩
      · simp only [hs, hq] at e; exact go g x g' e

/-- **A top of the loop over `req`** is one of the accumulator, or passes a source of `req` or a
register the loop took (track W28g). -/
theorem softCutsM_reg (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Comp.Gen Map)
      (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutsM axs sur k req acc : CM Map _) g = some (x, g') → g.re ≤ g'.re ∧
        ∀ t ∈ x.2, t ∈ acc.2 ∨ (∃ p ∈ req, t.2.1 = p.1) ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re)
  | [], acc, g, x, g', e => by
    unfold softCutsM at e
    simp only [pure_apply] at e; cases e
    exact ⟨Nat.le_refl _, fun t ht => Or.inl ht⟩
  | (src, ned) :: rest, acc, g, x, g', e => by
    unfold softCutsM at e
    obtain ⟨⟨o, tp⟩, g1, e1, e⟩ := bind_some e
    obtain ⟨m1, t1⟩ := softCutM_reg axs sur k src ned g (o, tp) g1 e1
    obtain ⟨m2, t2⟩ := softCutsM_reg axs sur k rest _ g1 x g' e
    refine ⟨Nat.le_trans m1 m2, fun t ht => ?_⟩
    rcases t2 t ht with h | ⟨p, hp, h⟩ | h
    · rcases List.mem_append.mp h with h | h
      · rcases t1 t h with h | h
        · exact Or.inr (Or.inl ⟨_, List.mem_cons_self, h⟩)
        · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, List.mem_cons_of_mem _ hp, h⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

/-- **The register `+soft-cons` answers** (track W28g): the one `tom` has at the axis, else the
need's root register, else one it took. -/
theorem softConsM_reg (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g : Comp.Gen Map) (x : List Pole × Nat) (g' : Comp.Gen Map),
      (softConsM tom ned axe k : CM Map _) g = some (x, g') → g.re ≤ g'.re ∧
        (tom.lookup axe = some x.2 ∨ NMem ned x.2 ∨ (g.re ≤ x.2 ∧ x.2 < g'.re))
  | ned, axe, k, g, x, g', e => by
    unfold softConsM at e
    rcases hl : tom.lookup axe with _ | r
    · simp only [hl] at e
      cases ned with
      | this r => simp only [pure_apply] at e; cases e; exact ⟨Nat.le_refl _, Or.inr (Or.inl rfl)⟩
      | both r h t => simp only [pure_apply] at e; cases e; exact ⟨Nat.le_refl _, Or.inr (Or.inl (Or.inl rfl))⟩
      | none =>
        obtain ⟨r, g1, e1, e⟩ := bind_some e
        obtain ⟨rfl, rfl⟩ := re_eq e1
        cases k with
        | mk _ d =>
          simp only [pure_apply] at e; cases e
          exact ⟨by simp, Or.inr (Or.inr ⟨Nat.le_refl _, by simp⟩)⟩
        | void => cases e
      | pair h t =>
        obtain ⟨⟨oh, rh⟩, g1, e1, e⟩ := bind_some e
        obtain ⟨⟨ot, rt⟩, g2, e2, e⟩ := bind_some e
        obtain ⟨r, g3, e3, e⟩ := bind_some e
        simp only [pure_apply] at e; cases e
        obtain ⟨rfl, rfl⟩ := re_eq e3
        have m1 := (softConsM_reg tom _ _ _ _ _ _ e1).1
        have m2 := (softConsM_reg tom _ _ _ _ _ _ e2).1
        exact ⟨by simp; omega, Or.inr (Or.inr ⟨by omega, by simp⟩)⟩
    · simp only [hl, pure_apply] at e; cases e; exact ⟨Nat.le_refl _, Or.inl rfl⟩

theorem mem_of_lookup {l : List (Nat × Nat)} {a b : Nat} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    obtain ⟨p1, p2⟩ := p
    by_cases e : a = p1
    · subst e
      simp [List.lookup] at h
      subst h; exact List.mem_cons_self
    · have hb : (a == p1) = false := by simp [e]
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **The `OkAt` half of `MeanRub`** (track W28g): at a `%mean` call with tries, the register
`+soft-cons` answers, when old, is safe below `out`.  Open (C-track dataflow: the register is a
source of `req` or the root of the entry's need, and no parameter, real or virtual, below `out`). -/
def MeanRubOk (V : Nat → List Nat) (g : Comp.Gen Map) (s : SoftCall) : Prop :=
  s.kin = 2 → ∀ x g1, (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) : CM Map _) g = some (x, g1) →
    ¬ softTriesP x.2 = [] → ∀ kon rub g5,
      (softConsM (x.2.map fun (q, r, _) => (q, r)).reverse s.ned 1 s.b.less : CM Map _) g1 = some ((kon, rub), g5) →
      rub < g.re → ∀ z, RFrom g.blocks s.out z → OkAt g.blocks V rub z

/-- **`MeanRub` from its `OkAt` half** (track W28g), where the sources of `req` and the registers of
the need are below `re`: `rub` is one of them, or a register taken since. -/
theorem meanRub_of {V : Nat → List Nat} {g : Comp.Gen Map} {s : SoftCall} (hq : ∀ p ∈ s.req, p.1 < g.re)
    (hn : NB g.re s.ned) (h : MeanRubOk V g s) : MeanRub V g s := by
  intro hk x g1 e1 ht kon rub g5 e5
  obtain ⟨m1, t1⟩ := softCutsM_reg _ _ _ _ _ _ _ _ e1
  obtain ⟨m5, t5⟩ := softConsM_reg _ _ _ _ _ _ _ e5
  refine ⟨?_, h hk x g1 e1 ht kon rub g5 e5⟩
  simp only at t5
  rcases t5 with hl | hr | hr
  · obtain ⟨⟨q, r, n⟩, ht', et⟩ := List.mem_map.mp (List.mem_reverse.mp (mem_of_lookup hl))
    simp only [Prod.mk.injEq] at et
    obtain ⟨-, rfl⟩ := et
    rcases t1 _ ht' with h0 | ⟨p, hp, hp'⟩ | h0
    · exact absurd h0 List.not_mem_nil
    · have := hq p hp; simp only at hp'; omega
    · simp only at h0; omega
  · have := hn _ hr; omega
  · omega

/-- `+soft-done`'s loop over entries raises `re`. -/
theorem softDoneL_re : ∀ (pre : List (Nat × SoftCall)) {g g' : Comp.Gen Map} {u : Unit},
    (softDoneL softEmit pre : CM Map Unit) g = some (u, g') → g.re ≤ g'.re
  | [], g, g', u, e => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact Nat.le_refl _
  | (x, s) :: rest, g, g', u, e => by
    obtain ⟨u1, g1, e1, k1⟩ := bind_some e
    exact Nat.le_trans ((gm_softEmit (o := 0) x s).re _ _ _ e1) (softDoneL_re rest k1)

/-- **What `SoftDonePre` still asks** (track W28c), per entry `s` of `tapS`: `MeanRub`'s `OkAt` half
(`MeanRubOk`) where its `+soft-emit` starts.  (Track W28g: the other clause, no label the head reaches
through blocks made after `last` is a label of an earlier entry, is the run's `SoftRegApart`,
`softEnt_fin`; `MeanRub`'s `rub < re` is a run fact, `meanRub_of`.) -/
def SoftEmitAsk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ∀ pre o s rest, tapS g3.soft = pre ++ (o, s) :: rest →
      ∀ g, (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g) → MeanRubOk (softV g3.soft) g s

/-- **`SoftDonePre` from the earlier entries' labels off each path and `MeanRub`** (track W28b; track
W28c: `hl` is a theorem but for one fact of the state where `+soft-done` starts): `ArgLt` where
`+soft-done` starts is `argLt_softDone`; `head ≠ last` at each entry is `SoftEntG.ne` where `+soft-done`
starts (`softEnt_fin`; a fact of the labels, which `+soft-emit` does not change); `hl` where each
`+soft-emit` starts is `hl_softDoneL` from `softHl_fin`.  Left as the named premise `hE`, per entry:
where `+soft-done` starts, no label its head reaches before `last` through blocks made since `last` is
a label of an earlier entry of `tapS`, and `MeanRub` where its `+soft-emit` starts. -/
theorem softDonePre_of [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hcov : ∀ nex g1 nedFinal g2,
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
      Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hE : SoftEmitAsk (S := S) (Map := Map) env snd tapS nm ord less) :
    SoftDonePre (S := S) (Map := Map) env snd tapS nm ord less := by
  intro nex g1 nedFinal g2 u g3 h1 h2 h3
  refine ⟨argLt_softDone hpre hC h1 h2 h3, fun pre o s rest g ht hd => ?_⟩
  have hr := hE nex g1 nedFinal g2 u g3 h1 h2 h3 pre o s rest ht
  have F := Comp.softEnt_fin hpre hC h1 h2 (hcov nex g1 nedFinal g2 h1 h2) h3
  have hs : HoonMap.get g3.soft o = some s := hT _ (o, s) (by rw [ht]; exact List.mem_append_right _ List.mem_cons_self)
  have G := F.2.1 o s hs
  -- (track W28f) an earlier entry is at another key (`hN`); its labels are off the region
  -- (`SoftRegApart`; track W28g: the epilogue too)
  have hne : ∀ p ∈ pre, p.1 ≠ o := fun p hp e => by
    have n := hN g3.soft
    rw [ht, List.map_append, List.map_cons] at n
    exact (List.nodup_append.mp n).2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self e
  have hA' : s.req ≠ [] → ∀ y, RSince g3.g (s.last + 1) s.head y → y ≠ s.last → ∀ p ∈ pre, ¬ SoftLab p.2 y :=
    fun _ y p _ q hq' hl => F.2.2.2 o s q.1 q.2 hs (hT _ q (by rw [ht]; exact List.mem_append_left _ hq'))
      (Ne.symm (hne q hq')) id y p hl
  -- (track W28g) `rub < re`: the sources of `req` (`softSrc_fin`) and the need's registers
  -- (`SoftEntP.nb`) are below `re` where `+soft-done` starts, and `+soft-emit` raises it
  have r3 := softDoneL_re pre hd
  exact ⟨fun _ => G.ne, fun hq => hl_softDoneL G.hl (hA' hq) hd,
    meanRub_of (fun p hp => Nat.lt_of_lt_of_le (Comp.softSrc_fin hpre hC h1 h2 h3 o s hs p hp) r3)
      (G.nb.mono r3) (hr g hd)⟩

#check @getJmps_eq_finJumps
#check @ArgC.argLt
#check @argC_gen0
#check @argLt_quiet
#check @argLt_softDone
#check @argLt_of_up
#check @argLt_forkStart
#check @Comp.RSince.rfrom
#check @softHl_fin
#check @rsince_keep
#check @softDoneL_keep
#check @hl_softDoneL
#check @softCutM_reg
#check @softCutsM_reg
#check @softConsM_reg
#check @mem_of_lookup
#check @MeanRubOk
#check @meanRub_of
#check @softDoneL_re
#check @SoftEmitAsk
#check @softDonePre_of
#print axioms argLt_softDone
#print axioms argLt_forkStart
#print axioms softDonePre_of
#print axioms meanRub_of
#print axioms softHl_fin
#print axioms hl_softDoneL

end Raw
end SkaModel
end Formalization
