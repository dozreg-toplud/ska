import lemmas.Fin.FinDetMinkPoke
import lemmas.Fin.FinOracleM
import lemmas.Bwd.BwdToneCode

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET-M) at the states of the pokes, in the form the code premises take (track FIN, run twenty-one)

`NeedDetMJ pk` (`lemmas/Bwd/BwdToneCode.lean`) is the one named input of the backward halves of (NARY-CODE) and
(MONO-CODE), and of the fall branch of the forward half by arguments (`contractFwd_of_fall`): `NeedDetM` at every
bell, at the needs of a joint ghost table of a state with the joint invariant.

* `PureUMJ`: NAMED PREMISE (owner: track FIN): (PURE-UM) of the flags of every state with the joint invariant.
* **`needDetMJ`**: `NeedDetMJ pk` from it: `needDetM_real` at the clause `ent` of the ghost table.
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

/-- **(PURE-UM) at the states of the pokes**, NAMED (owner FIN): `+mink` on the formula of a bell that has code
and runs statically in the code table of a state with the joint invariant returns a product, at the same fuels on
every subject that fits the bell. -/
def PureUMJ (M : Type → Type → Type) [Treap M] (H : Type) : Prop :=
  ∀ st : StX M H, InvJ st → PureUM (PureS (realOf st.long.code))

/-- **(NEED-DET-M) at the states of the pokes**, from (PURE-UM) there. -/
theorem needDetMJ (hpm : PureUMJ M H) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : NeedDetMJ pk :=
  fun st Q hI hQ b => needDetM_real (hI.invK libS) (hpm st hI) (hQ.tab libS (A 0)).ent b

/-- The two-subject form: on two subjects that fit a bell and agree at its need in a joint ghost table, at the
same fuel and every gate, `+mink` gives outcomes that are `ToneSame`. -/
theorem bellMJ (hpm : PureUMJ M H) {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st) (hQ : GhostJ pk st Q) :
    BellMAll (realOf st.long.code) (gneed Q) :=
  fun gul n => bellM_real (hI.invK libS) (hpm st hI) (hQ.tab libS (A 0)).ent n

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.needDetMJ
#print axioms Formalization.SkaModel.QRet.bellMJ
