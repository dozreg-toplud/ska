import lemmas.RunS.RunS1Static
import lemmas.Fin.FinEnvC
import lemmas.Fin.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Total.SoftPre` under the statics (route J2, the assembly)

Track FIN, run eighteen, 2026-12-23.  `Total.SoftPre` (`lemmas/Total/SoftFold.lean`) is the one premise behind
`FinishOpt` (`Total.finishOpt_of_softPre`).  Its conclusion follows from `S1All` of the state behind `+run`
(`S1All.walk`, `lemmas/Fin/FinSoftPre.lean`), and `S1All` is a theorem under the statics by the closure of the
walk at THE EMPTY CODE TABLE (track RN1, `s1All_static`, `lemmas/RunS/RunS1Static.lean`) with (SOUND) of the
flags of the real table at the empty one (`Drv.sndOf_sound_empty`, `lemmas/Fin/FinEnvC.lean`).

What is here:

* `s1All_env` (THEOREM): `S1All` from `EnvStat env (sndOf code)`, `Called env nm` and normal socks at the bells of
  the calls and `%mean`s of the nomm.  No premise names a run of the code or the code table but through the flags
  `sndOf code`.
* `SoftPre'` : `Total.SoftPre` with TWO static premises more, in front: `EnvStat env (sndOf code)` (the five
  fields of `EnvOK` that do not name the table: `sof`, `nolax`, `sofThis`, `surNoLax`, `bell`) and
  `∀ b ∈ Total.callB nm, Drv.sockNorm b.less = true` ((CAPE-NORM) at the callees of the nomm).
* `softPre'` (THEOREM): `SoftPre'`.
* `softPre_of_stat` (THEOREM): `Total.SoftPre` itself from the two premises at every environment, code table and
  nomm that have the statics of `SoftPre`.
* `Drv.envStat_envOf` (THEOREM): `EnvStat` of the driver's environment `Drv.envOf T scc ml top c` at the flags
  `sndOf T.code`, from the two decidable facts of the driver's state that `Drv.envOK_envOf` takes (every need of
  `needOf` has no `%lax` and its bell no `%void` sock; every `sure` of a bell with a need has no `%lax`).

Neither of the two premises follows from the statics that `Total.SoftPre` has today (`SofOK`, `Hinted`, `Called`,
`Axis10`, the run, `PreOptN`): `SofOK` is the converse direction of `EnvStat.sof`, and nothing there speaks of
`nolax`, `sofThis`, `surNoLax`, `bell` or of the capes of the socks.  Of `SoftPre`'s own statics the proof uses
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

/-- **`S1All` under the statics of the environment**: the eleven facts of the state behind `+run`, from the
static half of `EnvOK` at the flags of the real table, (CALLED), and normal socks at the callees. -/
theorem s1All_env {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    S1All env.need s1 nex := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  exact s1All_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst
    (Drv.sndOf_sound_empty (gul := A 0) code)
    (Cls.of_side (gul := A 0) nm
      (Drv.clsSide_of_called (fun a n h => ⟨n, h⟩) (fun _ => rfl) hst.bell nm hcal hnorm) none) hrun

/-- **`Total.SoftPre` with two static premises more**: the static half of `EnvOK` at the flags of the real table,
and normal socks at the bells of the calls and `%mean`s of the nomm.  A THEOREM (`softPre'`). -/
def SoftPre' : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
    EnvStat env (Comp.sndOf code) → (∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) →
    Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
    runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    Total.PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    ∃ P, PreR env.need s3 P ∧ TriesAll s3 ∧
      ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there)

/-- **`SoftPre'` is a theorem.** -/
theorem softPre' : SoftPre' := by
  intro env code nm nex s1 cape nedF g2 s3 hst hnorm _ _ hcal _ hrun _ hcol hco
  exact ((s1All_env hst hnorm hcal hrun).walk hcol hco).2.1

/-- **(REQ-SHAPE) at the state behind `+coerce-lazy`**, under the statics of `Total.SoftPre`: every recorded
request of every open call of `s3` is of the shape `ReqSh` (so its prefix is not 0: the fact `pre` of `RetPre`). -/
theorem reqSh_s3 {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ReqShAll s3 :=
  ((s1All_env hst hnorm hcal hrun).walk hcol hco).2.2.1

/-- **The first conjunct of (REQ-NODES) at the state behind `+coerce-lazy`**, under the statics of
`Total.SoftPre`: the nodes of the recorded requests of every open call of `s3` are pairwise apart (so the parts
that their cuts hand on are at different axes: the fact `once` of `RetPre`, `once_of_nodes` of
`lemmas/Fin/FinRetPre.lean`).  The second conjunct, (LAB-REQ), does NOT hold at `s3`: the walk keeps the soft
labels and records at their nodes. -/
theorem reqNodes_s3 {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ∀ o e, HoonMap.get s3.soft o = some e → e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1 :=
  ((s1All_env hst hnorm hcal hrun).walk hcol hco).2.2.2

/-- **The fact `norm` of `RetPre` at the state behind `+coerce-lazy`, FROM THE TWO FACTS AT `s1`**, under the
statics of `Total.SoftPre`: (REQ-NORM) of the requests that `+run` recorded (`hRN`) and (ENT-NORM) of the lazy
entries at soft labels (`hEN`).  Both are the walk track's to prove at `s1` (NOT proved; texts in the report of
the track, run twenty-two); with them the field `norm` of `RetGap` is this theorem. -/
theorem reqNorm_s3 {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (Comp.sndOf code))
    (hnorm : ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true)
    (hcal : Total.Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3))
    (hRN : ∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req, NormT q.2.1)
    (hEN : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → NormT e.sure.ned) :
    ∀ o e, HoonMap.get s3.soft o = some e → ∀ q ∈ e.req, NormT q.2.1 :=
  (s1All_env hst hnorm hcal hrun).walkNorm hco hRN hEN

/-- **`Total.SoftPre` is a theorem** (since the totality track's restatement of 2026-12-23 its text is that of
`SoftPre'`, word for word). -/
theorem softPre : Total.SoftPre := softPre'

/-- **(S1-STATIC) from the two premises**, at every compile that has the statics of `SoftPre`. -/
theorem s1Static_of_stat
    (hE : ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm),
      Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
      EnvStat env (Comp.sndOf code) ∧ ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) :
    S1Static := by
  intro env code nm nex s1 hsof hh hcal ha hrun _
  obtain ⟨hst, hnorm⟩ := hE env code nm hsof hh hcal ha
  exact s1All_env hst hnorm hcal hrun

/-- **`Total.SoftPre` from the two premises.** -/
theorem softPre_of_stat
    (hE : ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm),
      Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
      EnvStat env (Comp.sndOf code) ∧ ∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) :
    Total.SoftPre :=
  softPre_of_static (s1Static_of_stat hE)

/-- **`EnvStat` of the driver's environment**, from the two decidable facts of the driver's state (the static
half of `Drv.envOK_envOf`, `lemmas/Fin/FinEnvSure.lean`: no (PURE), no (SURE-READ)). -/
theorem Drv.envStat_envOf (T : Drv.Tab) (scc : List Bell) (ml top : Drv.Tbl NeedOrd) (c : Drv.Cache)
    (hnd : ∀ b ned, Drv.needOf T scc ml top c b = some ned → ordNoLax ned = true ∧ b.less ≠ Sock.void)
    (hsl : ∀ b ned, Drv.needOf T scc ml top c b = some ned → sureNoLax (Drv.sureOf T c b) = true) :
    EnvStat (Drv.envOf T scc ml top c) (Comp.sndOf T.code) where
  sof := Drv.sofTestS_sof _ _ _
  nolax := fun b ned h => (hnd b ned h).1
  sofThis := fun nom p q b => Drv.sofTestS_this _ _ _ nom p q b
  surNoLax := hsl
  bell := fun b ned h => (hnd b ned h).2

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.envStat_envOf
#print axioms Formalization.SkaModel.RunSpec.s1All_env
#print axioms Formalization.SkaModel.RunSpec.softPre'
#print axioms Formalization.SkaModel.RunSpec.reqSh_s3
#print axioms Formalization.SkaModel.RunSpec.reqNodes_s3
#print axioms Formalization.SkaModel.RunSpec.reqNorm_s3
#print axioms Formalization.SkaModel.RunSpec.softPre_of_stat
