import lemmas.Fin.FinDetMinkPoke
import lemmas.Fin.FinOracleM
import lemmas.Fin.FinOracleMOK
import lemmas.Bwd.BwdToneCode

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET-M) at the states of the pokes, in the form the code premises take (track FIN, run twenty-one)

`NeedDetMJ pk` (`lemmas/Bwd/BwdToneCode.lean`) is the one named input of the backward halves of (NARY-CODE) and
(MONO-CODE), and of the fall branch of the forward half by arguments (`contractFwd_of_fall`): `NeedDetM` at every
bell, at the needs of a joint ghost table of a state with the joint invariant.

* **`minkOOK_J`**: (ORACLE-M), `MinkOOK (realOf st.long.code) env` at every environment with the needs of the
  ghost table, with NO premise (`minkOOK_of_bellM`, `FinOracleMOK.lean`, at `bellMJ`).
* **`needDetMJ`**: `NeedDetMJ pk` at every `pk`, with NO premise: `needDetM_real` at the clause `ent` of the
  ghost table ((PURE-UM) is a theorem since the conjunct of `PureBellN`, `pureUM_pureS`).
* `bellMJ`: the two-subject form at the same states (what the state-free oracle of `+mink` takes,
  `FinOracleM.lean`).
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **(NEED-DET-M) at the states of the pokes**: on a subject that fits a bell and the subject `+soft-cons`
rebuilds of it for the need of the bell in a joint ghost table, `+mink` of the bell's formula ends at the same
fuel with tones that are `ToneSame`.  No premise. -/
theorem needDetMJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : NeedDetMJ pk :=
  fun st Q hI hQ b => needDetM_real (hI.invK libS) (hQ.tab libS (A 0)).ent b

/-- The two-subject form: on two subjects that fit a bell and agree at its need in a joint ghost table, at the
same fuel and every gate, `+mink` gives outcomes that are `ToneSame`. -/
theorem bellMJ {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st) (hQ : GhostJ pk st Q) :
    BellMAll (realOf st.long.code) (gneed Q) :=
  fun gul n => bellM_real (hI.invK libS) (hQ.tab libS (A 0)).ent n

/-- **(ORACLE-M) at the states of the pokes**: the state-free oracle of `+mink` with a cap has the five facts
`OracleMink`, at the code table of a state with the joint invariant and every environment whose needs are the
needs of a joint ghost table.  No premise. -/
theorem minkOOK_J {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st) (hQ : GhostJ pk st Q) {env : CallEnv}
    (he : env.need = gneed Q) : MinkOOK (realOf st.long.code) env :=
  minkOOK_of_bellM (he ▸ bellMJ hI hQ)

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.needDetMJ
#print axioms Formalization.SkaModel.QRet.bellMJ
#print axioms Formalization.SkaModel.QRet.minkOOK_J
