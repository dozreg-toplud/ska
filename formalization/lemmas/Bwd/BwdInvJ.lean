import lemmas.Fin.FinInvC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The joint invariant of the top: `InvM` at every library and every scry gate (track BWD, run four)

The lift of route (B) (`BwdLift.lean` .. `BwdLiftContract.lean`) runs the forward law at the libraries
`totL k lib`, so the backward clause of the contract takes `CodeOK`, (FOL), `EnvOK`, `SureRead` at EVERY library
(plain `∀ lib'`), and its form at every scry gate takes them at every gate.  At the top these come from the
invariant of the assembly, so the invariant that the backward clause is proved at is the JOINT one (the ruling of
the coordinator, 2026-12-23):

* `InvJ st`: `InvM lib' st` at every library `lib'` (as the library of `InvM` AND as the section library that
  its part `InvPS` reads) and every scry gate.
* `InvJ.at`: it gives `InvM` at the section's library and gate.
* `invJ_emptyN`, `pokeKeepsJ`, `fastKeepsJ`: the three keeping facts, each from the one of `FinInvC.lean`
  (`invM_emptyN`, `pokeKeepsM`, `fastKeepsM`), which are stated at a free library and at the section gate.  The
  one named premise that mentions the library, `SoftRetX M Regs lib sccFuelX`, is taken at every library.
* `fullAnswersJ`: every `%full` poke returns from a state with `InvJ`.

Nothing here reads the scry call: the cost of the quantifier is the quantifier on `SoftRetX`.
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

/-- **The joint invariant of the top**: `InvM` at every library and every scry gate. -/
def InvJ (st : CSt M TM (JX M Total.Regs) H (CRX M)) : Prop :=
  ∀ (lib' : Lib) (gul : Noun), @InvM lib' ⟨⟩ M _ H lib' st gul

/-- The joint invariant gives `InvM` at the section's library and at every gate. -/
theorem InvJ.at {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st) (gul : Noun) :
    InvM (gul := gul) libT st := h libS gul

/-- **The empty state has the joint invariant.** -/
theorem invJ_emptyN (hot : H) : InvJ (M := M) (emptyN hot) :=
  fun lib' gul => @invM_emptyN lib' ⟨⟩ gul M _ H lib' hot

/-- **The two pokes that the interpreter issues keep the joint invariant** on the instance. -/
theorem pokeKeepsJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvJ (M := M) (H := H)) where
  dire := fun st b m p st' hI hp lib' gul =>
    (@pokeKeepsM lib' ⟨⟩ gul M _ H A0 lib' env fold frozen hrf (hsoft lib') hW hWN hF opt).dire st b m p st'
      (hI lib' gul) hp
  full := fun st s f p st' hI hp lib' gul =>
    (@pokeKeepsM lib' ⟨⟩ gul M _ H A0 lib' env fold frozen hrf (hsoft lib') hW hWN hF opt).full st s f p st'
      (hI lib' gul) hp

/-- **A `%fast` poke of the instance keeps the joint invariant.** -/
theorem fastKeepsJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool}
    {p : Noun} (hI : InvJ st) {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) : InvJ st' :=
  fun lib' gul => @fastKeepsM lib' ⟨⟩ gul M _ H A0 lib' env fold frozen opt st reset p (hI lib' gul) out st' hp

/-- **Every `%full` poke of the instance returns** from every state with the joint invariant. -/
theorem fullAnswersJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) :
    FullAnswers (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (InvJ (M := M) (H := H)) :=
  fun st s f₁ f₂ hI => fullAnswersM (gul := A 0) A0 hhe hrf hsoft hW st s f₁ f₂ (hI.at (A 0))

end QRet
end SkaModel
end Formalization

open Formalization.SkaModel.QRet in
#print axioms invJ_emptyN
open Formalization.SkaModel.QRet in
#print axioms pokeKeepsJ
open Formalization.SkaModel.QRet in
#print axioms fastKeepsJ
open Formalization.SkaModel.QRet in
#print axioms fullAnswersJ
