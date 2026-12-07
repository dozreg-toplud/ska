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
  `RunPre`, `SoftCases`, `CovNode`, and, per entry where its `+soft-emit` starts, `hl` and `MeanRub`.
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
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below trivial (softHeads_ofGen gen0)).at h1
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

/-- **What `SoftDonePre` still asks** (track W28c), per entry `s` of `tapS` where `+soft-done` starts:
no label the head reaches through blocks made after `last` is the epilogue of an earlier entry (track
W28f: its head, `last` and `plain` are `SoftRegApart`, a field of the run's invariant), and `MeanRub`
where its `+soft-emit` starts. -/
def SoftEmitAsk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ∀ pre o s rest, tapS g3.soft = pre ++ (o, s) :: rest →
      (s.req ≠ [] → ∀ y, RSince g3.g (s.last + 1) s.head y → ∀ p ∈ pre, ∀ body, p.2.aux ≠ some (y, body)) ∧
      ∀ g, (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g) → MeanRub (softV g3.soft) g s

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
  obtain ⟨hA, hr⟩ := hE nex g1 nedFinal g2 u g3 h1 h2 h3 pre o s rest ht
  have F := Comp.softEnt_fin hpre hC h1 h2 (hcov nex g1 nedFinal g2 h1 h2) h3
  have hs : HoonMap.get g3.soft o = some s := hT _ (o, s) (by rw [ht]; exact List.mem_append_right _ List.mem_cons_self)
  have G := F.2.1 o s hs
  -- (track W28f) an earlier entry is at another key (`hN`); its call labels are off the region
  -- (`SoftRegApart`), its epilogue by `hA`
  have hne : ∀ p ∈ pre, p.1 ≠ o := fun p hp e => by
    have n := hN g3.soft
    rw [ht, List.map_append, List.map_cons] at n
    exact (List.nodup_append.mp n).2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self e
  have hA' : s.req ≠ [] → ∀ y, RSince g3.g (s.last + 1) s.head y → y ≠ s.last → ∀ p ∈ pre, ¬ SoftLab p.2 y :=
    fun hq y p _ q hq' hl => by
      rcases hl with h | h | h | ⟨body, h⟩
      · exact F.2.2.2 o s q.1 q.2 hs (hT _ q (by rw [ht]; exact List.mem_append_left _ hq'))
          (Ne.symm (hne q hq')) id y p (Or.inl h)
      · exact F.2.2.2 o s q.1 q.2 hs (hT _ q (by rw [ht]; exact List.mem_append_left _ hq'))
          (Ne.symm (hne q hq')) id y p (Or.inr (Or.inl h))
      · exact F.2.2.2 o s q.1 q.2 hs (hT _ q (by rw [ht]; exact List.mem_append_left _ hq'))
          (Ne.symm (hne q hq')) id y p (Or.inr (Or.inr h))
      · exact hA hq y p q hq' body h
  exact ⟨fun _ => G.ne, fun hq => hl_softDoneL G.hl (hA' hq) hd, hr g hd⟩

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
#check @SoftEmitAsk
#check @softDonePre_of
#print axioms argLt_softDone
#print axioms argLt_forkStart
#print axioms softDonePre_of
#print axioms softHl_fin
#print axioms hl_softDoneL

end Raw
end SkaModel
end Formalization
