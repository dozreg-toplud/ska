import lemmas.Fin.FinShapeSim
import lemmas.Total.DrvStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SHAPE-SIM) at the final compiles of the driver (track FIN, run thirteen)

`simAt` (`FinShapeSim.lean`) takes (S-STATIC) of the nomm in the environment of the compile.  The totality track
gives it for the compiles of a member of an SCC that the driver makes (`Total.sweepStatics`: (S-CALLED) and
(SOUND-COD) from `TabOK T`, `Members T order`, `OrderOK T scc order nary`, a `map-local` of strictly normal
shapes and a cache with the `nary.cache` of the start).  With `top` empty that is the state of the final compile:

* `simAt_member`: at such a state, where the final compile of a member returns, the `%must` sweep compile returns
  and its `laze` has the way-sum of the lazy need of the final compile.

Nothing of `lemmas/Total` is edited; `DrvStatic.lean` and `ShapeRun.lean` are read.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)

/-- **(SHAPE-SIM) at the final compile of a member of an SCC**, from the totality track's statics of the table
and of the order of the SCCs. -/
theorem simAt_member {T : Tab} (hT : HotOK T) (ht : Total.TabOK T) {scc order : List Bell}
    (hm : Total.Members T order) {c0 : Cache} (ho : Total.OrderOK T scc order c0.nary) {b : Bell}
    (hb : b ∈ order) {ml : Tbl NeedOrd} {c : Cache} (hml : ∀ k n, get ml k = some n → SNormO n)
    (hc : c.nary = c0.nary) (hst : StOK scc ml [] c) {nm : Nomm} {r : MemRes LS} {st : GenSf TM}
    (hinl : T.inl b = some nm)
    (hrun : memberRes (envOf T scc ml [] c) (sndOf T.code) nm b.less = some (r, st)) :
    ∃ rs, sweepRes (senvOf T scc ml [] c) true nm b.less = some rs ∧ WaySum rs.l r.laz := by
  obtain ⟨nm', hinl', -, hcal, hsd⟩ :=
    Total.sweepStatics ht hm ho hb [] ml c (fun k n h => by cases h) hml hc
  rw [hinl] at hinl'
  cases hinl'
  exact simAt hT hst (Total.shOK_of nm hcal hsd) hrun

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms simAt_member
