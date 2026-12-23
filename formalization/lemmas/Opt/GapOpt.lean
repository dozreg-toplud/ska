import lemmas.Fin.FinGapTop
import lemmas.Opt.MonoQ
import lemmas.Opt.EntryStatic
import lemmas.Opt.PesFlatProof
import lemmas.Total.CoerceMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track OPT, run one: `Assembly.Gap` of the instance with the distance (OPT) opened into its named pieces

FIN's `gapGX` (`lemmas/Fin/FinGapTop.lean`) takes the distance (OPT) as ONE hypothesis `hO : OptStep ..` at the
invariant `fun st => InvG libT pk st ∧ X st`, for a state predicate `X` that the pokes keep.  Here `X` is

  `StaticX st := InvQM (fun _ => StaticAnn) StaticAnn libT RGN st`:

the totality track's `InvXN`, and the two static clauses (`StaticAnn`: a poison certificate and a cell annotation)
of every straight of `nary.cache` and of `mono.cache`.  With it `hO` is `optStepGX` (`OptStepInst.lean`) from
`CacheOpt` at the states with `InvG` and `StaticX`, and `CacheOpt` is `cacheOpt_of` (`EntryStatic.lean`):

* its field `entry` (`EntryOK` against every oracle) is a THEOREM from `StaticX` (`entryAll_of_ok`);
* its field `keeps` (what `+optimize` returns `Keeps` the entry) is the named premise `KeepsCache` (BR): it waits
  for the weak bracket of the trace hints (the plain one is false at the join of a deferred `%mean`).

`StaticX` is kept by the pokes (`pokeKeepsQMI`, `fastKeepsQM`, `invQM_emptyN`, `lemmas/Opt/MonoQ.lean`) from the
statement about ONE compile:

* the poison half of a compile by arguments: `memberQ_pois`, under TOT's three steps of the finish, which are
  theorems under `SoftPre` (`coerceMid_of_softPre`, `softMid_of_ned`, `pesMid`), the named fact `SoftRum` (TOT's
  fold of `+soft-done`), and `PesFlat`, a theorem (`pesFlat`, `lemmas/Opt/PesFlatProof.lean`);
* the poison half of a compile by subject: `unaryP_pois`, under `WalkPre` alone;
* the cell half of both: the named premise `CelPrem` (CEL), NOT proved.

**`gapOpt`** is `gapGX` at this `X`: its hypothesis list has no `hO`, no `FinishOpt` and no `GhostKeeps` (FIN's
`ghostKeepsG` gives it from hypotheses of the list), but the pieces under them: `SoftPre`, `SoftRum`, `CelPrem`,
`KeepsCache`.  `soundOpt` is the same instance of `soundGX`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace QRetO

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- "A cell annotation exists", of a straight: the second clause of `StaticAnn`. -/
def CelQ (s : Straight TM) : Prop := ∃ K, Glue.CelAnn s.blocks K

/-- **(CEL), NAMED, NOT PROVED**: the straight of one compile has a cell annotation (every `%hed` / `%tal` is
behind a `%cel` or a yes edge of a `%clq` of its register), by arguments and by subject, under the statics of the
compile.  Rows (EXECUTED, the 25 sets): 0 false at every entry of the two caches. -/
structure CelPrem : Prop where
  nary : MemberQ (fun _ => CelQ)
  mono : UnaryP CelQ

/-- The two static clauses of the straight of a compile by arguments. -/
theorem memberQ_static (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSR : SoftRum)
    (hPF : PesFlat) (hCel : CelPrem) : MemberQ (fun _ => StaticAnn) :=
  fun env code b nm keep was prev out h1 h2 h3 h4 h5 h6 =>
    ⟨memberQ_pois hWN hC hS hP hSR hPF env code b nm keep was prev out h1 h2 h3 h4 h5 h6,
      hCel.nary env code b nm keep was prev out h1 h2 h3 h4 h5 h6⟩

/-- The two static clauses of the straight of a compile by subject. -/
theorem unaryP_static (hW : WalkPre) (hCel : CelPrem) : UnaryP StaticAnn :=
  fun env snd nm str h1 h2 h3 h4 h5 =>
    ⟨unaryP_pois hW env snd nm str h1 h2 h3 h4 h5, hCel.mono env snd nm str h1 h2 h3 h4 h5⟩

/-- **The state predicate beside `InvG`**: `InvXN`, and `StaticAnn` of every straight of the two caches. -/
def StaticX (st : StX M H) : Prop := InvQM (M := M) (H := H) (fun _ => StaticAnn) StaticAnn libT RGN st

/-- **(BR), NAMED, NOT PROVED**: what `optArm passesH` returns on an entry of the two caches `Keeps` it, at the
states with `InvG` and `StaticX`.  (`optOK_keeps`, `OptInOK.lean`, gives it at an entry whose trace hints are
bracketed in the plain form, which is false at the join of a deferred `%mean`; the weak form is not proved.) -/
def KeepsCache (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ st, InvG (M := M) (H := H) libT pk st ∧ StaticX st → ∀ b c c',
    Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    optArm passesH c = some c' → Keeps c c'

/-- **`CacheOpt` at the states with `InvG` and `StaticX`**: `entry` is a theorem, `keeps` is (BR). -/
theorem cacheOpt_static {pk : StX M H → Ovum → Option (Prod TM × StX M H)} (hK : KeepsCache pk) :
    ∀ st, InvG (M := M) (H := H) libT pk st ∧ StaticX st → CacheOpt libT st :=
  fun st hI => cacheOpt_of hI.2.q.n (hK st hI) (fun b c hm => hm.elim (hI.2.m b c) (hI.2.q.q b c))

/-- **The pokes keep `StaticX`.** -/
theorem pokeKeepsStatic (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hSP : SoftPre) (hSR : SoftRum) (hCel : CelPrem)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (StaticX (M := M) (H := H)) :=
  pokeKeepsQMI (memberQ_static hWN (coerceMid_of_softPre hSP) (softMid_of_ned hSP) pesMid hSR pesFlat hCel)
    (unaryP_static hW hCel) A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP) opt

/-- **`Sound` of the instance at `InvG` and `StaticX`**, the distance (OPT) opened into its named pieces. -/
theorem soundOpt (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hSP : SoftPre) (hSR : SoftRum) (hCel : CelPrem)
    (hNC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMC : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hK : KeepsCache (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
        StaticX st) :=
  soundGX A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP) hNC hMC
    (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hSR hCel _)
    (optStepGX A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)
      (ghostKeepsG A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)) hNC hMC
      (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hSR hCel _) (cacheOpt_static hK))

/-- **`Assembly.Gap` of the instance at `InvG` and `StaticX`**: FIN's `gapGX` with the distance (OPT) opened into
its named pieces.  No `hO`, no `FinishOpt`. -/
theorem gapOpt (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN)
    (hSP : SoftPre) (hSR : SoftRum) (hCel : CelPrem)
    (hNC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMC : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hK : KeepsCache (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT
        (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ StaticX st)) :=
  gapGX B A0 hd0 hpm hls hlf hmf hhe hrf hsoft hW hWN (finishOpt_of_softPre hSP) hNC hMC
    (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hSR hCel _)
    (fun st r q p st' hx hp => fastKeepsQM (armsI A0 env fold frozen) rfl _ hx hp)
    (invQM_emptyN _ _ libT hot)
    (optStepGX A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)
      (ghostKeepsG A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)) hNC hMC
      (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hSR hCel _) (cacheOpt_static hK))

end QRetO

#check @QRetO.cacheOpt_static
#check @QRetO.pokeKeepsStatic
#check @QRetO.soundOpt
#check @QRetO.gapOpt
#print axioms QRetO.cacheOpt_static
#print axioms QRetO.pokeKeepsStatic
#print axioms QRetO.soundOpt
#print axioms QRetO.gapOpt

end Opt
end SkaModel
end Formalization
