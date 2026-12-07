import lemmas.Ska.DownParVEmit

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

/-- **`SoftDonePre` from `hl` and `MeanRub` along `+soft-done`** (track W28b): `ArgLt` where
`+soft-done` starts is `argLt_softDone`; `head ≠ last` at each entry is `SoftEntG.ne` where `+soft-done`
starts (`softEnt_fin`; a fact of the labels, which `+soft-emit` does not change); left as the named
premise `hE`, at each entry, at the state its `+soft-emit` starts: `head` reaches `last` (C4's `hl`) and
`MeanRub`. -/
theorem softDonePre_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hcov : ∀ nex g1 nedFinal g2,
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
      Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hE : ∀ nex g1 nedFinal g2 u g3,
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
      coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
      ∀ pre o s rest g, tapS g3.soft = pre ++ (o, s) :: rest →
        (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g) →
        (s.req ≠ [] → RFrom g.blocks s.head s.last) ∧ MeanRub (softV g3.soft) g s) :
    SoftDonePre (S := S) (Map := Map) env snd tapS nm ord less := by
  intro nex g1 nedFinal g2 u g3 h1 h2 h3
  refine ⟨argLt_softDone hpre hC h1 h2 h3, fun pre o s rest g ht hd => ?_⟩
  obtain ⟨hl, hr⟩ := hE nex g1 nedFinal g2 u g3 h1 h2 h3 pre o s rest g ht hd
  have G := (Comp.softEnt_fin hpre hC h1 h2 (hcov nex g1 nedFinal g2 h1 h2) h3).2.1 o s
    (hT _ (o, s) (by rw [ht]; exact List.mem_append_right _ List.mem_cons_self))
  exact ⟨fun _ => G.ne, hl, hr⟩

#check @getJmps_eq_finJumps
#check @ArgC.argLt
#check @argC_gen0
#check @argLt_quiet
#check @argLt_softDone
#check @argLt_of_up
#check @argLt_forkStart
#check @softDonePre_of
#print axioms argLt_softDone
#print axioms argLt_forkStart
#print axioms softDonePre_of

end Raw
end SkaModel
end Formalization
