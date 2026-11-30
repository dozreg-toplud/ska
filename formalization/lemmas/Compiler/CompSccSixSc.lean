import lemmas.Compiler.CompStraightMapSix
import lemmas.Compiler.CompShapeColL2i
import lemmas.Compiler.CompCoerceLazyGen

/-!
# The top on `SixOk` with the `ord` of `+shape-collapse`

The chain of `CompSccSix.lean` (`cu_gate_scc_one_six`) without `FinSure`:
the final pass may leave forks and bonds in its `laz`.

1. `+coerce-lazy` on any lazy need: `comp_coerce_lazy_all` in place of
   `cz_gate_L` (`fin_gate_ts_L`, `fin_gate_finishLF_six_L`);
2. the `laz` noun of `+collapse-shape` read by `mem_final` is `[[ned lok]
   forks bonds]` for any forks and bonds (`lazy_toNoun_eta`,
   `mem_to_finish_six_L`, `mem_gate_six_L`);
3. `+sure-of` of the sure part (what goes into `sure.cache`) succeeds and is
   `sccSur` without `FinSure` (`scc_sur_six_L`);
4. the `ord` of the n-ary entry is any `ordOf nex` that `+shape-collapse`
   returns (`ScAt`, `NoBakeOneO`; `csi_gate_scc_one_m_six_L`,
   `mem_gate_none_six_L`, `csi_gate_scc_one_f_six_L`,
   `cu_gate_scc_one_six_q_L`);
5. with `ordOf := scOrd fuel · cape` (the model's `shapeCol`), `ScAt`
   follows from `sc_gate` when the model returns at `fuel` (`ScRet`):
   **`cu_gate_scc_one_six_sc`** and **`cu_gate_scc_one_six_fol_sc`**, with
   `+to-straight` by `tsMapAt_holds`.

The example at the end is the bare `[6 [0 2] [0 3] [1 0]]` as the SCC's
nomm, the case where `sccSur` was not the Hoon's `ord`; its `#guard` runs
the model's final pass and `shapeCol` and finds the Hoon's `[[%this ~] %this ~]`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The named hypotheses -/

/-- **`+shape-collapse` returns `ordOf nex`** on the `laz` of the final pass
of `nm`. -/
def ScAt (env : CallEnv) (nm : Nomm) (ordOf : NextL CSet → NeedOrd) (cape : Cape) : Prop :=
  ∀ nex g1, runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1) →
    nock (C scBody (C (C nex.laz.toNoun cape.toNoun) compK)) scBody = some (ordOf nex).toNoun

/-- The `ord` of the model: `shapeCol` at `fuel`. -/
noncomputable def scOrd (fuel : Nat) (nex : NextL CSet) (cape : Cape) : NeedOrd :=
  (shapeCol fuel nex.laz cape).getD NeedOrd.none

/-- **The model's `+shape-collapse` returns at `fuel`** on the `laz` of the
final pass of `nm`. -/
def ScRet (env : CallEnv) (nm : Nomm) (cape : Cape) (fuel : Nat) : Prop :=
  ∀ nex g1, runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1) →
    (shapeCol fuel nex.laz cape).isSome

/-- `ScAt` of the model's `ord` from `sc_gate`. -/
theorem scAt_of_scRet (env : CallEnv) (nm : Nomm) (cape : Cape) (fuel : Nat) (h : ScRet env nm cape fuel) :
    ScAt env nm (fun nex => scOrd fuel nex cape) cape := by
  intro nex g1 hr
  have hs := h nex g1 hr
  cases e : shapeCol fuel nex.laz cape with
  | none => rw [e] at hs; cases hs
  | some r =>
    have hg := sc_gate nex.laz cape fuel r e
    simp only [scOrd, e, Option.getD_some]
    exact hg

/-! ## The pieces without `FinSure` -/

theorem lazy_toNoun_eta (l : Lazy CSet) :
    l.toNoun = C (C l.sure.ned.toNoun (HoonSet.toNoun l.sure.lok)) (C (Lazy.forksNoun l.fork) (Lazy.bondsNoun l.bond)) := by
  cases l; rfl

/-- `+sure-of` of the sure part of the final pass succeeds and is `sccSur`. -/
theorem scc_sur_six_L (env : CallEnv) {nm : Nomm} (hn : SixOk nm = true) (ha : Bake.NoAx0 nm)
    {nex : NextL CSet} {g1 : Gen (TreapMap mugF)}
    (hrun : runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1))
    (cape : Cape) :
    sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some (sccSur nex cape) := by
  have hr : CrLok nex.laz.sure := lall_root (entry_lok env hn ha hrun)
  obtain ⟨r, hr'⟩ := sureOf_some cape nex.laz.sure.lok hr (needToOrd nex.laz.sure.ned)
  simp only [sccSur, hr']
  rfl

theorem mem_gate_none_six_L (cape : Cape) (DATA FOL : Noun) (keep : Bool)
    (ML TOP CACHE DN KIDS ML0 CB SCC CODE LSR JH CACHE0 : Noun) (nm : Nomm) (CA : Noun)
    (hinl : nock (C inlBody (C (C (C (C cape.toNoun DATA) FOL) (C (C CODE LSR) (C JH CACHE))) compK)) inlBody
      = some (C nm.toNoun CA))
    (env : CallEnv) (hn : SixOk nm = true) (ha : Bake.NoAx0 nm)
    (ordOf : NextL CSet → NeedOrd) (hsc : ScAt env nm ordOf cape)
    (hcrash : runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = none ∨
      ∃ nex g1, runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1) ∧
        (nex.th.args ≠ [] ∨ needOrdAllocRegs (ordOf nex) g1 = none)) :
    nock (C memBody (C (memSam (C (C cape.toNoun DATA) FOL) (A 0x656e6f64) (loob keep) ML TOP CACHE)
        (memCtx DN KIDS ML0 CB SCC (C CODE LSR) JH CACHE0))) memBody = none := by
  have h7 : slot? 7 (memDCtx SCC (C CODE LSR) JH ML TOP (C (C cape.toNoun DATA) FOL)) = some compK := rfl
  have hcode : slot? 52 (memDCtx SCC (C CODE LSR) JH ML TOP (C (C cape.toNoun DATA) FOL)) = some CODE := by
    simp [memDCtx, nock_exec]
  rw [mem_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, rfl⟩ hinl, mem_r3, mem_res]
  have hrunN := comp_run_entry_six h7 hcode env nm hn ha Option.none (cuRest CA) (A 1) (A 0) (cu_entry_nosoft _)
  rcases hcrash with hr | ⟨nex, g1, hr, hc⟩
  · have hr' : runLC env Option.none nm (CGoal.toL (CGoal.done : CGoal CSet)) [] (gen0 : Gen (TreapMap mugF)) = none := hr
    rw [← gen0_eq, hr', cu_done_noun] at hrunN
    simp only [listNoun, Option.map_none, compCore] at hrunN
    rw [mem_final_run_none (hmode := mem_mode_noop _ _) (hrun := hrunN)]
    rfl
  · have hr' : runLC env Option.none nm (CGoal.toL (CGoal.done : CGoal CSet)) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1) := hr
    rw [← gen0_eq, hr', cu_done_noun] at hrunN
    simp only [listNoun, Option.map_some, compCore] at hrunN
    have hcsN := cs_gate _ h7 (cuRest CA) g1 nex cape.toNoun (ordOf nex) (hsc nex g1 hr)
    have hnone : (if nex.th.args ≠ [] then Option.none else
        (needOrdAllocRegs (ordOf nex) g1).map fun p =>
          C (C p.1.toNoun (C nex.laz.toNoun (A nex.th.there))) (genNoun p.2 (cuRest CA))) = Option.none := by
      rcases hc with ha | hn
      · simp [ha]
      · simp [hn]
    rw [hnone] at hcsN
    simp only [compCore] at hcsN
    rw [mem_final_cs_none (hmode := mem_mode_noop _ _) (hrun := hrunN) (hcs := hcsN)]
    rfl

/-! ## The top -/

/-! ## The bare `%6` as the SCC's nomm -/

/-- `[6 [0 2] [0 3] [1 0]]`: the final pass leaves a fork in `laz`, so
`FinSure` is false of it and `sccSur` is not the Hoon's `ord`. -/
def sixBare : Nomm := Nomm.n6 (Nomm.n0 2) (Nomm.n0 3) (Nomm.n1 (A 0))

/- The model's final pass of `sixBare` (over `LS`, `FM`, in the
environment of the dumps), then `shapeCol` of its `laz` under cape `|`:
`[[%this ~] %this ~]`, the product of the Hoon's `+shape-collapse`
(`sc_a01` of `Ska/ShapeColCheck.lean`, dumped from the real compiler). -/
#guard ((runLC (S := LS) (Map := FM) envR Option.none sixBare (CGoalL.done : CGoalL LS) [] gen0).map fun p =>
    shapeCol 64 p.1.laz Cape.no) = some (some (NeedOrd.pair NeedOrd.this NeedOrd.this))

/- The old `ord`, `+sure-of` of the sure part, is `[[%this ~] %none ~]`
there: what goes into `sure.cache`, not the `ord`. -/
#guard ((runLC (S := LS) (Map := FM) envR Option.none sixBare (CGoalL.done : CGoalL LS) [] gen0).map fun p =>
    sureOfS (needToOrd p.1.laz.sure.ned) p.1.laz.sure.lok Cape.no) = some (some (NeedOrd.pair NeedOrd.this NeedOrd.none))

/- The model's fixed point takes three rounds there, so the fuel `3`
suffices. -/
#guard ((runLC (S := LS) (Map := FM) envR Option.none sixBare (CGoalL.done : CGoalL LS) [] gen0).map fun p =>
    (shapeCol 3 p.1.laz Cape.no, shapeCol 2 p.1.laz Cape.no)) =
  some (some (NeedOrd.pair NeedOrd.this NeedOrd.this), Option.none)

end Compiler
end Formalization
