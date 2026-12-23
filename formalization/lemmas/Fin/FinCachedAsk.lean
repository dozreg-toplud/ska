import lemmas.Fin.FinGapC
import lemmas.Opt.OptArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CACHED-ASK): a `%dire` by arguments at a cached bell answers with the need of the cache entry (track FIN, run eighteen)

`GhostAt.ask` (`FinGapC.lean`) asks, of every entry of the ghost table, that its need be the need a `%dire` by
arguments answers with.  `GhostKeeps` (the totality track's) owes, of a new entry of the table behind a poke, that
second disjunct: `needOf pk st' a false = some nd`.  The new entries are entries of `nary.cache` of the state
behind the poke, and for those it is the theorem of this file:

* `cached_ask`: from `InvXN`, at a bell with a straight `s` in `nary.cache`, the poke with `optArm passesH` answers
  a `%dire` by arguments, and with the need `s.need`.  (`+scc-of` returns: `sccFuelX_ok`.  `+compiled-nary` finds the
  entry and does not compile.  `+optimize` returns on it: the clause `nary` of `InvXN` with `optArmH_ret`.  It keeps
  the need: track OPT's `optArm_need`.)
* `cached_askM`: the same at the instance, from `InvM`.

No premise beside the invariant: the bell need not be known to have code, nothing is asked of the walk.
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

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **(CACHED-ASK)**: a `%dire` by arguments at a bell with a straight in `nary.cache` answers with the need of that
straight. -/
theorem cached_ask {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {a : Bell} {s : Straight TM}
    (hc : Treap.get st.cache.nary a = some s) :
    needOf (pokeSF A (optArm passesH)) st a false = some s.need := by
  obtain ⟨q, hq⟩ := sccFuelX_ok a st.long st.cache.sccs
  have hqA : A.sccOf a st.long st.cache.sccs = some q := by
    rw [hA.sccOf]
    exact hq
  obtain ⟨s', hs'⟩ := optArmH_ret (hI.nary a s hc)
  have hn := (Opt.optArm_need hs').1
  have hp : pokeSF A (optArm passesH) st (Ovum.dire a false) =
      some (Prod.ir a s' (Noun.atom 0),
        ({ st with cache := { st.cache with sccs := q.2 } } : CSt M TM (JX M R) H (CRX M))) := by
    simp [pokeSF, compileStepF, hqA, compiledNary, hc, hs']
  rw [needOf_of_poke hp, hn]

/-- **(CACHED-ASK) at the instance**, from `InvM`. -/
theorem cached_askM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} (env : Env Total.Regs)
    (fold frozen : Bool) {st : StX M H} (hI : InvM (gul := gul) lib st) {a : Bell} {s : Straight TM}
    (hc : Treap.get st.cache.nary a = some s) :
    needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st a false = some s.need :=
  cached_ask (stepArms_I A0 env fold frozen) hI.n hc

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.cached_ask
#print axioms Formalization.SkaModel.QRet.cached_askM
