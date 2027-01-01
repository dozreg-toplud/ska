import proofs.Sound.Compile.FinPureStatic
import proofs.Total.StartWhole
import proofs.Sound.Compile.FinRetsPoke
import proofs.Total.NaryRetsPoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The one invariant of the compiler's core that the pokes keep, without the ghost table

`Assembly.Premises lib pk rets tab InvC` (`proofs/Top/Assembly.lean`) wants ONE invariant of the compiler's core with the fields
`halting`, `invStart`, `invKept` and `contract`.  The directory `proofs/Total` has the
frame: a bridge `B : StBridge St` reads the core as a state of the model, and the three fields are proved there for `Inv := InvXD lib` alone.

Here the invariant on states is the conjunction of what holds over the pokes:

* `InvM.n : InvXN lib st` (`proofs/Total/DireRet.lean`): the scan invariant, the statics of the code
  table and of the caches, every straight of the two caches has the input invariant of `+optimize`;
* `InvM.w : InvXW lib st` (`proofs/Total/StartWhole.lean`): no `%lax` in `sure.cache`, and `nary.cache`
  holds whole classes of the code table;
* `InvM.ps : InvPS st.long` (`FinPureStatic.lean`): `InvK` (the memo, `CodeOKS` of the code
  table), the flags are sound and static.

`InvM` takes the library `lib` as a parameter: `InvXN` and `InvXW` hold at every library; `InvPS`
is at `libT`, the library of the file (the library is read by the laws only through the reference, `Mink lib` and
`nommF lib`, where a `%12` calls the scry gate).

`InvC lib B := InvOf B (InvM lib)`.  Theorems, at the instance `pokeSF (armsI A0 env fold frozen) opt`:

* `InvM.nr : Total.NaryRets st` (`proofs/Total/NaryRets.lean`): a bell with a straight in `nary.cache` has an entry
  in `rets.cache`; `InvM.direK` reads it at a `%dire` poke by arguments;
* `invM_emptyN`: the empty state has `InvM`;
* `pokeKeepsM`: `%dire` and `%full` keep `InvM`; `fastKeepsM`: `%fast` keeps it;
* `fullAnswersM`: every `%full` poke returns from a state with `InvM`.

The hypotheses are `hhe`, `hrf` (facts of the model's `env`, read by `fullAnswersM` only), `SoftRetX`, `WalkPre`,
`WalkPreN` and `FinishOpt`.
All of them are theorems that later files supply.  The part `InvPS` takes none.

The clause of the ghost table is not here: `FinGhostTab.lean` states it.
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
  n : InvXN lib st
  /-- from `proofs/Total`: the sure needs are strictly normal, `nary.cache` holds whole classes -/
  w : InvXW lib st
  /-- from `proofs/Sound/Compile`: `InvK`, and the flags are sound and static.  (LIB): at `libT` today (`InvP.invK :
  InvK libT ..`, `FlagSound` and `FlagStatic` over `nommF libT gul`) -/
  ps : InvPS (gul := gul) st.long
  /-- every entry of the state's `rets.cache` is true (P1): the function of its bell returns a product that splits
  by the shape, on every subject that fits the sock of the bell.  At `libT`, as `ps`: the compile that writes an
  entry reads the code table through `InvK libT` (`FinRetsPoke.lean`) -/
  r : RetsAllSound libT (Drv.get (cacheOf st.cache).rets)
  /-- every bell with a straight in `nary.cache` has an entry in `rets.cache`: the compile that writes the straights
  of a run into `nary.cache` writes the shapes of the same bells into `rets.cache` in the same step, and a `%fast`
  poke drops both tables or neither (`proofs/Total/NaryRets.lean`, `NaryRetsPoke.lean`) -/
  nr : Total.NaryRets st

/-- The clause `r` of `InvM` in the words of the reader of `rets.cache` (`Total.retsSt`). -/
theorem InvM.rSt {lib : Lib} {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvM (gul := gul) lib st) :
    RetsAllSound libT (fun b => Treap.get st.cache.rest.rets b) :=
  fun b v hv => h.r b v ((tap_get_eq st.cache.rest.rets b).trans hv)

theorem InvM.invD {lib : Lib} {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvM (gul := gul) lib st) : InvXD lib st :=
  h.n.inv

/-- **The empty state has `InvM`.** -/
theorem invM_emptyN (lib : Lib) (hot : H) : InvM (gul := gul) (M := M) lib (emptyN hot) :=
  ⟨invXN_emptyN lib hot, invXW_empty lib hot, invPS_empty, retsSound_empty libT (fun b => Treap.get_empty b),
    naryRets_emptyN hot⟩

/-- **The two pokes that the interpreter issues keep `InvM`** on the instance. -/
theorem pokeKeepsM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvM (gul := gul) (M := M) (H := H) lib) where
  dire := fun st b m p st' hI hp =>
    ⟨(pokeKeepsNI A0 hsoft hW hWN hF opt).dire st b m p st' hI.n hp,
      (pokeKeepsWI A0 hsoft hW opt).dire st b m p st' hI.w hp, invPS_dire opt hI.ps hp,
      direKeepsR (stepArms_I A0 env fold frozen) opt hI.invD hI.ps.invP.invK hI.r hp,
      direKeepsNR (stepArms_I A0 env fold frozen) opt hI.invD hI.nr hp⟩
  full := fun st s f p st' hI hp =>
    ⟨(pokeKeepsNI A0 hsoft hW hWN hF opt).full st s f p st' hI.n hp,
      (pokeKeepsWI A0 hsoft hW opt).full st s f p st' hI.w hp,
      invPS_full (A := armsI A0 env fold frozen) (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
        (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) rfl opt hI.ps hp,
      fullKeepsR _ (stepArms_I A0 env fold frozen) opt hI.invD hI.r hp
        (invPS_full (A := armsI A0 env fold frozen) (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
          (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) rfl opt hI.ps hp).invP.invK,
      fullKeepsNR _ (stepArms_I A0 env fold frozen) opt hI.invD hI.nr hp⟩

/-- **A `%fast` poke of the instance keeps `InvM`.** -/
theorem fastKeepsM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool}
    {p : Noun} (hI : InvM (gul := gul) lib st) {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) : InvM (gul := gul) lib st' :=
  ⟨fastKeepsN (armsI A0 env fold frozen) rfl opt hI.n hp, fastKeepsW (armsI A0 env fold frozen) rfl opt hI.w hp,
    invPS_fast (A := armsI A0 env fold frozen) rfl opt hI.ps hp,
    fastKeepsR (armsI A0 env fold frozen) rfl opt hI.r hp,
    fastKeepsNR (armsI A0 env fold frozen) rfl opt hI.nr hp⟩

/-- **A `%dire` poke by arguments that answers leaves an entry of `rets.cache` at its bell**, under `InvM`. -/
theorem InvM.direK (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs}
    {fold frozen : Bool} (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hI : InvM (gul := gul) lib st) {b : Bell} {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.dire b false) = some (out, st')) :
    ∃ x, Total.retsSt st' b = some x :=
  dire_retsSt (stepArms_I A0 env fold frozen) opt hI.invD hI.nr hp

/-- **Every `%full` poke of the instance returns** from every state with `InvM`. -/
theorem fullAnswersM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = Regs.registerFast)
    (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre) :
    FullAnswers (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (InvM (gul := gul) (M := M) (H := H) lib) :=
  fun st s f₁ f₂ hI => fullAnswersI A0 hhe hrf hsoft hW st s f₁ f₂ hI.invD

end QRet
end SkaModel
end Formalization
