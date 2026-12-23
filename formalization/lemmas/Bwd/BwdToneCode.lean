import lemmas.Bwd.BwdToneNary
import lemmas.Total.SccArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The backward half of (NARY-CODE) and (MONO-CODE) (track BWD, run seven)

`NaryCodeL` / `MonoCodeL` (`BwdGhostJ.lean`; binders of the top `QRetO.gapOpt`) ask `BellContractAt` of an entry
born at a state of the pokes: on every subject that fits the bell, the forward half at the slack of the entry AND
the backward half `ContractBwd`.  Here the two are split, and the backward halves are theorems:

* `NaryCodeFwdL`, `NaryCodeBwdL`, `MonoCodeFwdL`, `MonoCodeBwdL`: the halves; `naryCodeL_of_halves`,
  `monoCodeL_of_halves`: the two halves are the whole (by definition).
* `NeedDetSJ`, `HotJTJ`: THE TWO NAMED INPUTS at the states of the pokes: `NeedDetS` at every gate (owner FIN:
  `needDetS_of_needDetM` gives it from FIN's `NeedDetM`), and `HotJT` (the field `hot` of `MeanFrames` at
  `standT`; goes by `standT_hotE` once the field has the premise of a cell formula).
* **`naryCodeBwdL`, `monoCodeBwdL`**: the backward halves at the pokes of the instance, from the two.  The nomm of
  the code table that `naryBornL_contractBwdT` takes is there: a bell with a nomm of `+inlined` has code
  (`tabX_inl_code`).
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

/-! ## The halves -/

/-- **The forward half of (NARY-CODE)** (slack 1: the fall of code by arguments). -/
def NaryCodeFwdL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Q b = some s → (∀ gul, NaryBornL st Q b s gul) →
      ∀ x, SkaModel.Fits b.less x → ∀ args, split s.need x = some args →
        ContractFwdAt lib (SkaModel.needOf pk st) 1 x b.fol args s

/-- **The backward half of (NARY-CODE).** -/
def NaryCodeBwdL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Q b = some s → (∀ gul, NaryBornL st Q b s gul) →
      ∀ x, SkaModel.Fits b.less x → ∀ args, split s.need x = some args →
        ContractBwd lib (SkaModel.needOf pk st) x b.fol args s

/-- **The forward half of (MONO-CODE)** (slack 0). -/
def MonoCodeFwdL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Treap.get st.cache.mono b = some s → (∀ gul, MonoBornL st Q b s gul) →
      ∀ x, SkaModel.Fits b.less x → ContractFwdAt lib (SkaModel.needOf pk st) 0 x b.fol [x] s

/-- **The backward half of (MONO-CODE).** -/
def MonoCodeBwdL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Treap.get st.cache.mono b = some s → (∀ gul, MonoBornL st Q b s gul) →
      ∀ x, SkaModel.Fits b.less x → ContractBwd lib (SkaModel.needOf pk st) x b.fol [x] s

/-- **(NARY-CODE) is its two halves.** -/
theorem naryCodeL_of_halves {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)}
    (hF : NaryCodeFwdL lib pk) (hB : NaryCodeBwdL lib pk) : NaryCodeL lib pk := by
  intro st Q hI hQ b s hq hb x hx args ha
  have ha' : split s.need x = some args := ha
  exact ⟨hF st Q hI hQ b s hq hb x hx args ha', hB st Q hI hQ b s hq hb x hx args ha'⟩

/-- **(MONO-CODE) is its two halves.** -/
theorem monoCodeL_of_halves {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)}
    (hF : MonoCodeFwdL lib pk) (hB : MonoCodeBwdL lib pk) : MonoCodeL lib pk := by
  intro st Q hI hQ b s hq hb x hx args ha
  have ha' : some [x] = some args := ha
  cases ha'
  exact ⟨hF st Q hI hQ b s hq hb x hx, hB st Q hI hQ b s hq hb x hx⟩

/-! ## The two named inputs, at the states of the pokes -/

/-- **`NeedDetS` at the states of the pokes, every gate**, NAMED (owner FIN). -/
def NeedDetSJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ gul : Noun, NeedDetS (gul := gul) (realOf st.long.code) (gneed Q)

/-- **`HotJT` at the states of the pokes**, NAMED (track BWD; until the field `hot` of `MeanFrames` has the
premise of a cell formula). -/
def HotJTJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    RunSpec.HotJT (SkaModel.needOf pk st) (gneed Q) (realOf st.long.code)

/-! ## The backward halves -/

/-- **THE BACKWARD HALF OF (NARY-CODE) at the pokes of the instance**, from the two named inputs. -/
theorem naryCodeBwdL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt)
    (hS : NeedDetSJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hH : HotJTJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    NaryCodeBwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) := by
  intro st Q hI hQ b s _ hB x hx args ha
  obtain ⟨sccs, scc, hT, nm, hi, -⟩ := hB (A 0)
  have hinl : InlInv st.long st.jets st.cache.rest.inl := (hI libS (A 0)).n.inv.inv.inv.inl
  obtain ⟨e, he⟩ := tabX_inl_code hinl hT (k := b) (by rw [hi]; rfl)
  have hcb : realOf st.long.code b = some e.nomm := by
    show (Treap.get st.long.code b).map (·.nomm) = _
    rw [he]
    rfl
  exact naryBornL_contractBwdT A0 hsoft hW hWN hF hI hQ hcb hB (hS st Q hI hQ) (hH st Q hI hQ) hx ha

/-- **THE BACKWARD HALF OF (MONO-CODE) at the pokes of the instance**, from the two named inputs. -/
theorem monoCodeBwdL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt)
    (hS : NeedDetSJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hH : HotJTJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    MonoCodeBwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) := by
  intro st Q hI hQ b s _ hB x hx
  obtain ⟨nm, hcb, -⟩ := hB (A 0)
  exact monoBornL_contractBwdT A0 hsoft hW hWN hF hI hQ hcb hB (hS st Q hI hQ) (hH st Q hI hQ) hx

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.naryCodeL_of_halves
#print axioms Formalization.SkaModel.QRet.monoCodeL_of_halves
#print axioms Formalization.SkaModel.QRet.naryCodeBwdL
#print axioms Formalization.SkaModel.QRet.monoCodeBwdL
