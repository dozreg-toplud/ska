import proofs.Link.State.DireClosed
import proofs.Link.State.RetsReader

/-!
# The invariant of the final theorem on cores

* **`CoreInvariant`**: the core reads as a state with `InvP` and `CacheBells`.  It is `Top.KP` (`DireClosed.lean`)
  under the name that `proofs/Top/Full.lean` uses.  No clause speaks of `call.cole` or of the registrations: that
  `call.cole` holds rings and that the keys of `core.jets` are paths is said by the types of the model's state.
* `coreInvariant_start`: the pill's `cor` has it.
* `retsIn_core`: at a core with it, `rets.cache` is what a reader of the state's `rets.cache` gives (`RetsIn`, the
  last part of `Assembly.PokeModel`).
* **`direLaws_PR`**: `DireLaws (pkFr bridge pillPoke) CoreInvariant HasCode`, the laws that `Assembly.PokeModel` asks of an invariant
  of cores, from `kp_poke`, `kp_fast`, `dire_answered`, `good_of_poke`, `hasCode_kept` (`DireClosed.lean`).

The proof of the final theorem carries an invariant `K` of cores along `Reach` (`full_of_pokeLink`,
`proofs/Top/Full.lean`), from `K cor` by the laws `DireLaws`; with `K := CoreInvariant` the link of `+poke` is asked at
cores with `CoreInvariant` only (`PokeModelAt`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `DireClosed.lean`). -/
local instance libAtR : LibAt libP := ⟨⟩

/-! ## The invariant on cores -/

/-- **The invariant of the top on cores**: the core reads as a state with the invariant of the top and
`CacheBells`. -/
def CoreInvariant : Noun → Prop := KP

/-- **The pill's `cor` has `CoreInvariant`**: it reads as the empty state. -/
theorem coreInvariant_start : CoreInvariant cor :=
  ⟨emptyN (), bridge_hd0,
    ⟨invGL_emptyN pillArms libP (modelEnv pillSoftSpot) pillFold pillFrozen _ (), invQM_emptyN _ _ libP ()⟩,
    cacheBells_empty ()⟩

/-- **`RetsIn` at every core with `CoreInvariant`**, for a reader of the state that gives the entries of
`rets.cache`: the core is the noun of the state that it reads as. -/
theorem retsIn_core {rd : SX → RetsOf} (hrd : ∀ st b, rd st b = Treap.get st.cache.rest.rets b) :
    ∀ cr, CorIn cr → CoreInvariant cr → RetsIn (retsFr bridge rd) cr := by
  intro cr hc hI
  obtain ⟨st, hd, -⟩ := hI
  obtain ⟨-, b2, b6, lib, pend, -, e⟩ := shape_of_decX hd
  exact retsIn_coreNoun hc e fun b => by rw [retsFr_eq bridge rd hd, hrd]

/-- **THE LAWS OF THE ONE-WAY `%dire` AT THE PILL**, for the invariant `CoreInvariant`. -/
theorem direLaws_PR (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) (hSC : ReturnedCallsReached) :
    DireLaws (pkFr bridge pillPoke) CoreInvariant HasCode where
  keep :=
    { dire := fun cr b m p cr' hI hp => kp_poke hW hWN hSC hI (Or.inl ⟨b, m, rfl⟩) hp
      full := fun cr s f p cr' hI hp => kp_poke hW hWN hSC hI (Or.inr ⟨s, f, rfl⟩) hp }
  fast := fun cr r q p cr' hI hp => kp_fast hW hWN hSC hI hp
  answered := fun cr a m hI h => dire_answered hW hWN (KP.inv hI) h m
  good := fun cr ov b c new cr' hI hov hp => straightDire_of_bells (good_of_poke hW hWN hSC hI hov hp).1
  kept := fun cr ov p cr' a hI hov hp h => hasCode_kept hW hWN (KP.inv hI) hov hp h

end Top
end SkaModel
end Formalization
