import proofs.Link.Mono.Cut
import proofs.Link.Run.RunGateT2U

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `RunLinkInCompileUnary` from the gate of `+run` at `mono` `&`

**`runLinkInCompileUnary_of_gate : RunGateStmtM D runFol Gen.CalleeNeed.formula1 → (the `fits` of the gate's context at the door) →
RunLinkInCompileUnary`**: the top's hypothesis `RunLinkInCompileUnary` (`proofs/Link/Mono/Cut.lean`) is `ht2u_of_gate`
(`proofs/Link/Run/RunGateT2U.lean`) at the state of the call.  Every antecedent of `ht2u_of_gate` is proved from the
antecedents of `RunLinkInCompileUnary`: `InvB` and "a bell with code has flags" from `InvXN`, "a bell with flags has code" and
"every value of `call.cole` is a ring" are `RunLinkInCompileUnary`'s own antecedents, `TabOK` of the table by `tabOK_tabX`.

What stays open after this file, and nothing else, for `RunLinkInCompileUnary` to be a theorem:
* `H`: the gate of `+run` at `mono` `&` as a generated theorem (entry `'s6/comp/$/run/$@mono'`), at `D := fits st CTX`
  of its table;
* `hD`: that `fits` at the door `memDoorK ..` of the trap of `+compile-unary` (a fact of the generated context,
  like `kerf_fits` of `Cut.lean`).
Neither is a hypothesis of the top: both are to be theorems of the file that rests on the generated table
(`proofs/Link/Mono/`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Pill
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- **`RunLinkInCompileUnary` from the gate of `+run` at `mono` `&`** and the `fits` of the gate's context at the door of the
trap of `+compile-unary` (any state, class, pending noun, map noun, bell noun and cache). -/
theorem runLinkInCompileUnary_of_gate {D : Noun → Prop} (H : RunGateStmtM D runFol Gen.CalleeNeed.formula1)
    (hD : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN)) :
    RunLinkInCompileUnary := by
  intro s hW hN hR hF b q hq pend w hw mN ml V hB hLe
  have hJ := hN.inv.inv.inv
  exact ht2u_of_gate H hJ.scan.invB hJ.flags hF hR
    (QRet.tabOK_tabX hJ.scan.invB hJ.flags sccFuelX q.2 q.1 s.cache.rest.inl)
    (OX s q) b (FinMap.setNoun q.1) pend (callsNoun s.long) (mapN mN) b.toNoun
    (fun c => hD s (FinMap.setNoun q.1) pend (mapN mN) b.toNoun c) ml V

end Formalization.Link
