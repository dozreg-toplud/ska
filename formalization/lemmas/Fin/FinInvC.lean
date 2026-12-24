import lemmas.Fin.FinPureStatic
import lemmas.Total.StartWhole

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The one invariant of the assembly, its proved parts (track FIN, run eighteen, task 6)

`Assembly.Gap lib pk InvC` (`lemmas/Assembly.lean`) wants ONE invariant of the compiler's core with the fields
`halting`, `invStart`, `invKept` and `contract`.  The totality track's `lemmas/Total/GapFields.lean` has the
frame: a bridge `B : StBridge St` reads the core as a state of the model, `pkOf B poke` is the poke on cores,
`InvOf B Inv` the invariant on cores, and the three fields are proved there for `Inv := InvXD lib RGN` alone.

Here the invariant on states is the conjunction of what the tracks carry over the pokes:

* `InvM.n : InvXN lib RGN st` (totality track, `DireRet.lean`): the scan invariant, the statics of the code
  table and of the caches, every straight of the two caches has the input invariant of `+optimize`;
* `InvM.w : InvXW lib RGN st` (totality track, `StartWhole.lean`): no `%lax` in `sure.cache`, and `nary.cache`
  holds whole classes of the code table;
* `InvM.ps : InvPS st.long st.jets` (this track, `FinPureStatic.lean`): `InvK` (the memo, `CodeOKS` of the code
  table), the flags are sound and static.

`InvM` takes the library `lib` as a parameter: the totality track's parts hold at every library; this track's
part is at `libT` today (the distance (LIB): `Gap` is to be had at the library of the pill, whose slam is Nock's;
the library is read by the laws only through the reference, `Mink lib` and `nommF lib`, where a `%12` slams the
gate).

`InvC lib B := InvOf B (InvM lib)`.  Theorems, at the instance `pokeSF (armsI A0 env fold frozen) opt`:

* `invM_emptyN`: the empty state has `InvM`;
* `pokeKeepsM`: `%dire` and `%full` keep `InvM`; `fastKeepsM`: `%fast` keeps it;
* `fullAnswersM`: every `%full` poke returns from a state with `InvM`;
* over a bridge: `haltingC` (`Gap.halting`), `invKeptC` (`Gap.invKept`), `invStartC` (`Gap.invStart`, from the
  ONE bridge fact that the pill's core reads as the empty state), `pokeKeepsC` (the invariant half of
  `Contract.toPokeSteps`), `reachC` (the invariant at every core of the model-level reach).

The named hypotheses are the totality track's, unchanged: `hhe`, `hrf` (facts of the instance's `env`),
`SoftRetX` and `WalkPre`, `WalkPreN` (the track of the walk), `FinishOpt` (the totality track).  This track's
part (`InvPS`) takes none.

NOT here: the clause of the ghost table (the totality track's; `FinGapC.lean` states it), and the rest of
`Contract`.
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
  /-- the totality track: the scan, the statics of the tables, (OPT-INV) of both caches -/
  n : InvXN lib RGN st
  /-- the totality track: the sure needs are strictly normal, `nary.cache` holds whole classes -/
  w : InvXW lib RGN st
  /-- this track: `InvK`, and the flags are sound and static.  (LIB): at `libT` today (`InvP.invK : InvK libT ..`,
  `FlagSound` and `FlagStatic` over `nommF libT gul`) -/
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

/-! ## Over a bridge: the fields of `Gap` -/

/-- **The invariant of the assembly on cores** (its proved parts): a core that reads as a state with `InvM`. -/
def InvCAt (gul : Noun) (lib : Lib) (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M))) : Noun → Prop := InvOf B (InvM (gul := gul) lib)

/-- **`InvC` is `InvCAt` at the scry gate `A 0`**: the form that the files read which name no gate.  (The gate
is not a default parameter here: the next argument is a noun.) -/
@[reducible] def InvC (lib : Lib) (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M))) : Noun → Prop := InvCAt (A 0) lib B

/-- **`Gap.halting`** at `InvC`. -/
theorem haltingC (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M)))
    (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre) :
    Assembly.Halting (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) (InvCAt gul lib B) :=
  halting_of B (fullAnswersM A0 hhe hrf hsoft hW)

/-- **`Gap.invKept`** at `InvC`. -/
theorem invKeptC (lib : Lib) (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M)))
    (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) :
    Assembly.InvKept (pkOf B (pokeSF (armsI A0 env fold frozen) opt)) (InvCAt gul lib B) :=
  invKept_of B (fun _ _ _ _ _ hI hp => fastKeepsM (gul := gul) (lib := lib) A0 opt hI hp)

/-- **`Gap.invStart`** at `InvC`, over a bridge under which the pill's core `cor` reads as the empty state. -/
theorem invStartC (lib : Lib) (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M))) {hot : H}
    (hd : B.dec cor = some (emptyN hot)) : Assembly.InvStart (InvCAt gul lib B) :=
  invStart_of B hd (invM_emptyN lib hot)

/-- **The invariant half of `Contract.toPokeSteps`** at `InvC`: `%dire` and `%full` keep it. -/
theorem pokeKeepsC (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M)))
    (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pkOf B (pokeSF (armsI A0 env fold frozen) opt)) (InvCAt gul lib B) :=
  pokeKeeps_of B (pokeKeepsM A0 hrf hsoft hW hWN hF opt)

/-- **`InvC` holds of every core that the pill's core becomes** in the model-level reach of the assembly. -/
theorem reachC (B : StBridge (CSt M TM (JX M Total.Regs) H (CRX M)))
    (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (lib0 : Lib) {hot : H} (hd : B.dec cor = some (emptyN hot)) {cr : Noun}
    (h : ReachI lib0 (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) cor cr) : InvCAt gul lib B cr :=
  reachI_keeps lib0 (pokeKeepsC B A0 hrf hsoft hW hWN hF _) (invKeptC lib B A0 env fold frozen _)
    (invStartC lib B hd) h

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.invM_emptyN
#print axioms Formalization.SkaModel.QRet.pokeKeepsM
#print axioms Formalization.SkaModel.QRet.fastKeepsM
#print axioms Formalization.SkaModel.QRet.fullAnswersM
#print axioms Formalization.SkaModel.QRet.haltingC
#print axioms Formalization.SkaModel.QRet.invKeptC
#print axioms Formalization.SkaModel.QRet.invStartC
#print axioms Formalization.SkaModel.QRet.pokeKeepsC
#print axioms Formalization.SkaModel.QRet.reachC
