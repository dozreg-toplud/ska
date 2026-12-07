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
  `UpW` from the empty state, `Comp.runLCS2_ret`; `+need-ord-alloc-regs` and `+coerce-lazy` are quiet).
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

#check @getJmps_eq_finJumps
#check @ArgC.argLt
#check @argC_gen0
#check @argLt_quiet
#check @argLt_softDone
#print axioms argLt_softDone

end Raw
end SkaModel
end Formalization
