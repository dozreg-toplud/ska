import lemmas.Link.State.ColeRing
import lemmas.Link.Drv.MemRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The ring of a soft call (track DRV, run eight, 2026-12-24)

`+soft-emit` (Hoon 5437) copies the ring `u.rin.s` of a soft call into `%jsf` / `%caf` / `%csf`; the model writes
`ringOfNoun` of it (`jumpOpR`, `callOpR`).  `SoftCall.rin : Option Noun` is a raw noun, so the two agree only
where the noun is the noun of a ring (helper k32's reading: the committed premise `h_se` of `+soft-done` is false
at a soft call whose `rin` is not one).

* **`SoftRing g`**: every soft call of `soft.gen` of kind `%call` or `%tail` has a `rin` that is the noun of a
  ring.  At kind 2 (the deferred `%mean`) nothing is asked: `+soft-emit` does not read `rin` there (the model's
  `softEmitMean` takes none; Hoon: the `%mean` branch ends before "the call of the subject version").  `sofp.gen`
  holds soft PARTS (`[o node pre]`) and `sofs.gen` a set of ids: neither holds a ring.
* `softRing_fresh` (the fresh gen has no soft call), `SoftRing.congr`, `softRing_of_rin` (`SoftRing` from "every
  entry is of kind 2 or has the ring of its bell in `rg`", where the rings of `rg` are nouns of rings: `ColeRing`
  of `lemmas/Link/State/ColeRing.lean` at `rg := Treap.get cole`, `softRing_of_cole`).

Where a `rin` comes from, BY READING the model (`lemmas/Run/Model/Ska/`), no theorem: `soft` is written by
`softNew` (`CollapseSpecSoft.lean` 75; called with `env.ring b` at `SccLoopSoft.lean` 123, 168, 175 and with
`none` at `SccLoopSoft2.lean` 249, the deferred `%mean`), by `softAsk` (a copy with a longer `req`) and by
`softBond` (a copy at another key).

NOT here (OPEN, the heir's): the walk "`runLCS2 env ..` from a gen where every entry is of kind 2 or has
`rin = env.ring b` returns such a gen", then the same through `memberRes` and `coerceLazyLS` of `finishS` to the
gen that `+soft-done` gets, and the narrowing of `HT4P` to a gen with `SoftRing`.  Track R2's simulation
(`lemmas/Ska/CompRingSoft.lean`: `GenSfRel.rin`, `runLCS2_ssim`) states exactly that invariant, but that file is
of the OLD tree and does not build at this head (`lemmas/Ska/CompModel.lean` fails).  The live template for a
walk over `runLCS2` is helper k24's `lemmas/Run/DropWalk.lean` with `DropDefs`, `DropPrim` (the class `Ok`, the
tactic `dk_run`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- **Every soft call of the gen that `+soft-emit` reads the ring of has the noun of a ring.** -/
def SoftRing (g : GenSf TM) : Prop :=
  ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ ∀ u, c.rin = some u → (ringOfNoun u).toNoun = u

/-- The fresh gen has no soft call. -/
theorem softRing_fresh (g : Gen TM) : SoftRing (GenSf.ofGen g) := fun k c h => by
  have h' : HoonMap.get (HoonMap.empty : TM SoftCall) k = some c := h
  rw [HoonMap.get_empty] at h'
  cases h'

/-- `SoftRing` reads `soft.gen` only. -/
theorem SoftRing.congr {g g' : GenSf TM} (h : SoftRing g) (e : g'.soft = g.soft) : SoftRing g' := fun k c hc =>
  h k c (e ▸ hc)

/-- **`SoftRing` from the rings of the bells**: every entry is of kind 2 or holds the ring of its bell in `rg`,
and the rings of `rg` are nouns of rings. -/
theorem softRing_of_rin {rg : Bell → Option Noun} (hrg : ∀ b u, rg b = some u → (ringOfNoun u).toNoun = u)
    {g : GenSf TM} (h : ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ c.rin = rg c.b) : SoftRing g :=
  fun k c hc => by
    rcases h k c hc with h2 | e
    · exact Or.inl h2
    · refine Or.inr fun u hu => hrg c.b u ?_
      rw [← e]
      exact hu

/-- The same at `call.cole.jets` with `ColeRing`. -/
theorem softRing_of_cole {cole : FinMap Bell Noun} (hc : ColeRing cole) {g : GenSf TM}
    (h : ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ c.rin = Treap.get cole c.b) : SoftRing g :=
  softRing_of_rin (rg := fun b => Treap.get cole b) hc h

end Formalization.Link

#print axioms Formalization.Link.softRing_fresh
#print axioms Formalization.Link.softRing_of_rin
#print axioms Formalization.Link.softRing_of_cole
