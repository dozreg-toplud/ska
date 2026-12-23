import lemmas.Fin.FinDetMink
import lemmas.Fin.FinDetPoke
import lemmas.Fin.FinFallRead

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET-M) at the states of the pokes (track FIN, run twenty-one)

`FinDetMink.lean` proves the law of `+mink` on the formula of a bell, at the same fuel on two subjects that agree
at the need of the bell (`bellM_all`), under a table of trees and the named premise (PURE-UM).  Here it is read at
the tables the pokes carry:

* `bellM_of_ent`: the two-subject form at a table of straights whose every entry is an entry of the table of
  trees (`TreeEnt`), at every gate and fuel.
* **`needDetM_of_ent`**: `NeedDetM libT (gneed G) b` (`FinFallRead.lean`) at every bell: a bell with a need in the
  table has code (`TreeEnt`), the rebuilt subject fits and agrees at the need (`Reb.fits`, `Reb.sameOn`), and the
  bound `j ≤ n` is met with `j = n`.
* **`pureUM_pureS`**: (PURE-UM) at the semantic reading of the flag, a THEOREM: `PureBellN` carries the fuel
  half since the conjunct of run twenty-one (`evalFin_static`, `Bake.annot_pure_fuel`), and the product half is
  `retG_of_static`.
* **`needDetM_real`**: the same of the code table of a state of the pokes (`InvK`), with NO premise: `CodeOK`,
  (FOL) at every gate, (PURE-U) and (PURE-UM) are theorems there.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The law of `+mink` at a table of straights whose every entry is an entry of the table of trees**: on two
subjects that fit a bell and agree at its need, in two traces alike, at the same fuel, the outcomes are
`ToneSame`.  Under (PURE-UM). -/
theorem bellM_of_ent {code : Bell → Option Nomm} (hc : CodeOK libT code) (hfol : ∀ gul, FolOK (gul := gul) code)
    {PureB : Bell → Prop} (hpu : PureU (gul := A 0) code PureB) (hpm : PureUM PureB)
    {G : Bell → Option (Straight TM)} (hG : ∀ b s, G b = some s → TreeEnt code (gneed G) PureB b s.need)
    (n : Nat) : BellM (gul := gul) code (gneed G) n :=
  bellM_all (gul := gul) hc (hfol gul) hpm (bellAt_all hc (hfol (A 0)) hpu (treeTab_of_ent hG)) (treeTab_of_ent hG) n

/-- **(NEED-DET-M) at such a table**, at every bell.  Under (PURE-UM). -/
theorem needDetM_of_ent {code : Bell → Option Nomm} (hc : CodeOK libT code) (hfol : ∀ gul, FolOK (gul := gul) code)
    {PureB : Bell → Prop} (hpu : PureU (gul := A 0) code PureB) (hpm : PureUM PureB)
    {G : Bell → Option (Straight TM)} (hG : ∀ b s, G b = some s → TreeEnt code (gneed G) PureB b s.need)
    (b : Bell) : NeedDetM libT (gneed G) b := by
  intro nd gul n tm x y r hnd hx hreb hr
  obtain ⟨nb, hnb⟩ : ∃ nb, code b = some nb := by
    have hnd' := hnd
    unfold gneed at hnd'
    obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 hnd'
    obtain ⟨nb, -, hnb, -⟩ := hG b s hs
    exact ⟨nb, hnb⟩
  obtain ⟨r', e, hs⟩ := bellM_of_ent (gul := gul) hc hfol hpu hpm hG n b nb nd hnb hnd x y tm tm r hx
    (Reb.fits hx hreb) (agO_of_sameOn nd x y (Reb.sameOn hreb)) (Forall2.refl' (fun f => FrameSame.refl f) tm) hr
  exact ⟨n, r', Nat.le_refl n, e, hs.symm⟩

/-- **(PURE-UM) at the semantic reading of the flag**: `+mink` on the formula of a bell that has code and runs
statically returns a product on every subject that fits it, at the same fuels on every such subject. -/
theorem pureUM_pureS {code : Bell → Option Nomm} (hc : CodeOK libT code) : PureUM (PureS code) := by
  intro b hb
  obtain ⟨⟨nb, hnb⟩, hN⟩ := hb
  obtain ⟨⟨N, hst⟩, hfs⟩ := hN nb hnb
  exact ⟨(retG_of_static hc hnb hst).rets, hfs⟩

/-- **(NEED-DET-M) of the code table of a state of the pokes**, at a table of straights whose every entry is an
entry of the table of trees: no premise of the pure bells, of `CodeOK` or of (FOL). -/
theorem needDetM_real {L : LongB M} (hK : InvK libT L)
    {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt (realOf L.code) (gneed G) (PureS (realOf L.code)) b s.need) (b : Bell) :
    NeedDetM libT (gneed G) b :=
  needDetM_of_ent hK.codeOKS.toCodeOK (fun _ => hK.codeOKS.folOK) (pureU_pureS _)
    (pureUM_pureS hK.codeOKS.toCodeOK) hG b

/-- The two-subject form at the same table. -/
theorem bellM_real {L : LongB M} (hK : InvK libT L)
    {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt (realOf L.code) (gneed G) (PureS (realOf L.code)) b s.need) (n : Nat) :
    BellM (gul := gul) (realOf L.code) (gneed G) n :=
  bellM_of_ent hK.codeOKS.toCodeOK (fun _ => hK.codeOKS.folOK) (pureU_pureS _)
    (pureUM_pureS hK.codeOKS.toCodeOK) hG n

end QRet
end SkaModel
end Formalization

section Axioms
open Formalization.SkaModel.QRet
#print axioms bellM_of_ent
#print axioms needDetM_of_ent
#print axioms pureUM_pureS
#print axioms needDetM_real
#print axioms bellM_real
end Axioms
