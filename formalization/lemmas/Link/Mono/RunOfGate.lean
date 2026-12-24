import lemmas.Link.Mono.Cut
import lemmas.Link.RunGateT2U

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `MonoRunL` from the kit's gate of `+run` at `mono` `&` (track RUM, run two, 2026-12-24)

**`monoRunL_of_gate : RunGateStmtM D runFol Gen.Cnd.fol1 → (the `den` of the gate's context at the door) →
MonoRunL`**: the top's hypothesis `MonoRunL` (`lemmas/Link/Mono/Cut.lean`) is `ht2u_of_gate`
(`lemmas/Link/RunGateT2U.lean`) at the state of the call.  Every antecedent of `ht2u_of_gate` is paid from the
antecedents of `MonoRunL`: `InvB` and "a bell with code has flags" from `InvXN`, "a bell with flags has code" and
"every value of `call.cole` is a ring" are `MonoRunL`'s own antecedents, `TabOK` of the table by `tabOK_tabX`.

What stays open after this file, and nothing else, for `MonoRunL` to be a theorem:
* `H`: the gate of `+run` at `mono` `&` as a generated theorem (entry `'s6/comp/$/run/$@M'`), at `D := den st CTX`
  of its table;
* `hD`: that `den` at the door `memDoorK ..` of the trap of `+compile-unary` (a fact of the generated context,
  like `kerf_den` of `Cut.lean`).
Neither is a hypothesis of the top: both are to be theorems of the file that rests on the generated table
(`lemmas/Link/Heavy/`). -/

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

/-- **`MonoRunL` from the gate of `+run` at `mono` `&`** and the `den` of the gate's context at the door of the
trap of `+compile-unary` (any state, class, pending noun, map noun, bell noun and cache). -/
theorem monoRunL_of_gate {D : Noun → Prop} (H : RunGateStmtM D runFol Gen.Cnd.fol1)
    (hD : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN)) :
    MonoRunL := by
  intro s hW hN hR hF b q hq pend w hw mN ml V hB hLe
  have hJ := hN.inv.inv.inv
  exact ht2u_of_gate H hJ.scan.invB hJ.flags hF hR
    (QRet.tabOK_tabX hJ.scan.invB hJ.flags sccFuelX q.2 q.1 s.cache.rest.inl)
    (OX s q) b (FinMap.setNoun q.1) pend (callsNoun s.long) (mapN mN) b.toNoun
    (fun c => hD s (FinMap.setNoun q.1) pend (mapN mN) b.toNoun c) ml V

end Formalization.Link

#print axioms Formalization.Link.monoRunL_of_gate
