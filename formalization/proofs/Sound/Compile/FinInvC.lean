import proofs.Sound.Compile.FinPureStatic
import proofs.Total.StartWhole

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The one invariant of the compiler's core that the pokes keep, without the ghost table

`Assembly.Premises lib pk InvC` (`proofs/Top/Assembly.lean`) wants ONE invariant of the compiler's core with the fields
`halting`, `invStart`, `invKept` and `contract`.  The directory `proofs/Total` has the
frame: a bridge `B : StBridge St` reads the core as a state of the model, and the three fields are proved there for `Inv := InvXD lib RGN` alone.

Here the invariant on states is the conjunction of what holds over the pokes:

* `InvM.n : InvXN lib RGN st` (`proofs/Total/DireRet.lean`): the scan invariant, the statics of the code
  table and of the caches, every straight of the two caches has the input invariant of `+optimize`;
* `InvM.w : InvXW lib RGN st` (`proofs/Total/StartWhole.lean`): no `%lax` in `sure.cache`, and `nary.cache`
  holds whole classes of the code table;
* `InvM.ps : InvPS st.long st.jets` (`FinPureStatic.lean`): `InvK` (the memo, `CodeOKS` of the code
  table), the flags are sound and static.

`InvM` takes the library `lib` as a parameter: `InvXN` and `InvXW` hold at every library; `InvPS`
is at `libT`, the library of the file (the library is read by the laws only through the reference, `Mink lib` and
`nommF lib`, where a `%12` calls the scry gate).

`InvC lib B := InvOf B (InvM lib)`.  Theorems, at the instance `pokeSF (armsI A0 env fold frozen) opt`:

* `invM_emptyN`: the empty state has `InvM`;
* `pokeKeepsM`: `%dire` and `%full` keep `InvM`; `fastKeepsM`: `%fast` keeps it;
* `fullAnswersM`: every `%full` poke returns from a state with `InvM`.

The hypotheses are `hhe`, `hrf` (facts of the model's `env`), `SoftRetX`, `WalkPre`, `WalkPreN` and `FinishOpt`.
All of them are theorems that later files supply.  The part `InvPS` takes none.

The clause of the ghost table is not here: `FinGapC.lean` states it.
-/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The invariant of the assembly on states of the model, its proved parts.** -/
structure InvM (lib : Lib) (st : CSt M TM (JX M Total.Regs) H (CRX M)) (gul : Noun := A 0) : Prop where
  /-- from `proofs/Total`: the scan, the statics of the tables, (OPT-INV) of both caches -/
  n : InvXN lib RGN st
  /-- from `proofs/Total`: the sure needs are strictly normal, `nary.cache` holds whole classes -/
  w : InvXW lib RGN st
  /-- from `proofs/Sound/Compile`: `InvK`, and the flags are sound and static.  (LIB): at `libT` today (`InvP.invK :
  InvK libT ..`, `FlagSound` and `FlagStatic` over `nommF libT gul`) -/
  ps : InvPS (gul := gul) st.long st.jets

theorem InvM.invD {lib : Lib} {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvM (gul := gul) lib st) : InvXD lib RGN st :=
  h.n.inv

/-- **The empty state has `InvM`.** -/
theorem invM_emptyN (lib : Lib) (hot : H) : InvM (gul := gul) (M := M) lib (emptyN hot) :=
  ⟨invXN_emptyN lib hot, invXW_empty lib (rgN_empty (A 0)) hot, invPS_empty _ _⟩

/-- **The two pokes that the interpreter issues keep `InvM`** on the instance. -/
theorem pokeKeepsM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvM (gul := gul) (M := M) (H := H) lib) where
  dire := fun st b m p st' hI hp =>
    ⟨(pokeKeepsNI A0 hrf hsoft hW hWN hF opt).dire st b m p st' hI.n hp,
      (pokeKeepsWI A0 hrf hsoft hW opt).dire st b m p st' hI.w hp, invPS_dire opt hI.ps hp⟩
  full := fun st s f p st' hI hp =>
    ⟨(pokeKeepsNI A0 hrf hsoft hW hWN hF opt).full st s f p st' hI.n hp,
      (pokeKeepsWI A0 hrf hsoft hW opt).full st s f p st' hI.w hp,
      invPS_full (A := armsI A0 env fold frozen) (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
        (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) rfl opt hI.ps hp⟩

/-- **A `%fast` poke of the instance keeps `InvM`.** -/
theorem fastKeepsM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool}
    {p : Noun} (hI : InvM (gul := gul) lib st) {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) : InvM (gul := gul) lib st' :=
  ⟨fastKeepsN (armsI A0 env fold frozen) rfl opt hI.n hp, fastKeepsW (armsI A0 env fold frozen) rfl opt hI.w hp,
    invPS_fast (A := armsI A0 env fold frozen) rfl opt hI.ps hp⟩

/-- **Every `%full` poke of the instance returns** from every state with `InvM`. -/
theorem fullAnswersM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre) :
    FullAnswers (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (InvM (gul := gul) (M := M) (H := H) lib) :=
  fun st s f₁ f₂ hI => fullAnswersI A0 hhe hrf hsoft hW st s f₁ f₂ hI.invD

end QRet
end SkaModel
end Formalization
