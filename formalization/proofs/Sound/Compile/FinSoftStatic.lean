import proofs.Sound.Run.RunS1Static
import proofs.Sound.Compile.FinEnvFields
import proofs.Sound.Compile.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Total.SoftPre` is a theorem

`Total.SoftPre` (`proofs/Total/SoftFold.lean`) is the one premise behind `FinishOpt` (`Total.finishOpt_of_softPre`).
Its conclusion follows from `S1All` of the state behind `+run` (`S1All.walk`, `proofs/Sound/Compile/FinSoftPre.lean`),
and `S1All` is a theorem under the statics by the closure of the walk at THE EMPTY CODE TABLE (the theorem
`s1All_static`, `proofs/Sound/Run/RunS1Static.lean`) with (SOUND) of the flags of the real table at the empty one
(`Drv.sndOf_sound_empty`, `proofs/Sound/Compile/FinEnvFields.lean`).

What is here:

* `s1All_env` (THEOREM): `S1All` from `EnvStat env (sndOf code)`, `Called env nm` and normal socks at the bells of
  the calls and `%mean`s of the nomm.  No premise names a run of the code or the code table but through the flags
  `sndOf code`.
* `SoftPre'`: the text of `Total.SoftPre`, written out.  Its first two premises are `EnvStat env (sndOf code)` (the five
  fields of `EnvOK` that do not name the table: `sof`, `nolax`, `sofThis`, `surNoLax`, `bell`) and
  `∀ b ∈ Total.callB nm, Drv.sockNorm b.less = true` ((CAPE-NORM) at the callees of the nomm).
* `softPre'` (THEOREM): `SoftPre'`; `softPre` (THEOREM): `Total.SoftPre`.

Neither of the first two premises follows from the others (`SofOK`, `Hinted`, `Called`,
`Axis10`, the run, `PreOptN`): `SofOK` is the converse direction of `EnvStat.sof`, and nothing there speaks of
`nolax`, `sofThis`, `surNoLax`, `bell` or of the capes of the socks.  Of the others the proof uses
`Called` only.

The theorems mention neither a library nor a scry gate (`S1All` and the walk behind it are facts of the shape of
the code): the closure is taken at the row library and the gate `A 0` inside the proof of `s1All_env`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **`S1All` under the statics of the environment**: the thirteen facts of the state behind `+run`, from the
static half of `EnvOK` at the flags of the real table, (CALLED), and normal socks at the callees. -/
theorem s1All_env {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    S1All env.mine env.need s1 nex := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  exact s1All_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst
    (Drv.sndOf_sound_empty (gul := A 0) code)
    (Cls.of_side (gul := A 0) nm
      (Drv.clsSide_of_called (fun a n h => ⟨n, h⟩) (fun _ => rfl) hst.bell nm hcal hnorm)) hrun

/-- **The text of `Total.SoftPre`**; its first two premises are the static half of `EnvOK` at the flags of the real
table, and normal socks at the bells of the calls and `%mean`s of the nomm.  A THEOREM (`softPre'`). -/
def SoftPre' : Prop :=
  ∀ {hel fre : Cape} (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
    EnvStat env (Comp.sndOf code) → (∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) →
    Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
    runModel false env (Comp.sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    Total.PreOptN nex s1 →
    collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    ∃ P, PreR env.mine env.need s3 P ∧ TriesAll s3 ∧
      ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there)

/-- **`SoftPre'` is a theorem.** -/
theorem softPre' : SoftPre' := by
  intro hel fre env code nm nex s1 cape nedF g2 s3 hst hnorm _ _ hcal _ hrun _ hcol hco
  exact ((s1All_env hst hnorm hcal hrun).walk hcol hco).2.1

/-- **(REQ-SHAPE) at the state behind `+coerce-lazy`**, under the statics of `Total.SoftPre`: every recorded
request of every open call of `s3` is of the shape `ReqSh` (so its prefix is not 0: the fact `pre` of `RetPre`). -/
theorem reqSh_s3 {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ReqShAll s3 :=
  ((s1All_env hst hnorm hcal hrun).walk hcol hco).2.2.1

/-- **The first conjunct of (REQ-NODES) at the state behind `+coerce-lazy`**, under the statics of
`Total.SoftPre`: the nodes of the recorded requests of every open call of `s3` are pairwise apart (so the parts
that their cuts hand on are at different axes: the fact `once` of `RetPre`, `once_of_nodes` of
`proofs/Sound/Compile/FinRetPre.lean`).  The second conjunct, (LAB-REQ), does NOT hold at `s3`: the walk keeps the soft
labels and records at their nodes. -/
theorem reqNodes_s3 {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ∀ o e, HoonMap.get s3.soft o = some e → e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1 :=
  ((s1All_env hst hnorm hcal hrun).walk hcol hco).2.2.2

/-- **The fact `norm` of `RetPre` at the state behind `+coerce-lazy`**, under the statics of `Total.SoftPre`: the need
of every recorded request of every open call of `s3` is normal.  A THEOREM with no hypothesis beside the statics:
(REQ-NORM) of the requests that `+run` recorded and (ENT-NORM) of the lazy entries at soft labels are `run_reqNorm`
and `run_entNorm` (the fields `rnorm`, `enorm` of `S1All`), and the pass inside `+coerce-lazy` is `S1All.walkNorm`. -/
theorem reqNorm_s3 {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ∀ o e, HoonMap.get s3.soft o = some e → ∀ q ∈ e.req, NormT q.2.1 :=
  (s1All_env hst hnorm hcal hrun).walkNorm hco

/-- **`Total.SoftPre` is a theorem** (its text is that of `SoftPre'`, word for word). -/
theorem softPre : Total.SoftPre := softPre'

end Formalization.SkaModel.RunSpec
