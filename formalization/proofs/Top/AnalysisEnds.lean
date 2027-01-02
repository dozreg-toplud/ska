import proofs.Top.FromPokeModel
import proofs.Sound.Analysis.FolHalts
import proofs.Sound.Analysis.KruskalBT
import proofs.Total.EvFas

/-!
# The analysis ends

`analysisEnds`: `+ska-callgraph` returns on the root of every poke (`CgHalts`), for the model of the pill.

* `cgHalts_of`: for every environment with the test `+he-sock`, from `FastOK` and `EvRet`.  The guard of the stack is
  `stackGuard` (`proofs/Sound/Analysis/PassStack.lean`): with `+he-stack` functions of a formula in progress, a function
  of that formula that `+recursive-call` calls new embeds the subject of none of them.
* `evRet_model`, `fastOK_model`: the model of the pill has the two premises.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Ana Formalization.SkaModel.Total Formalization.SkaModel.PokeM
open Formalization.SkaModel.Glue (libP)

/-- **`+ska-callgraph` returns on the root of every poke** from a state with `InvB`, where
`+register-fast` returns on loosely tidy socks and `+ev` returns. -/
theorem cgHalts_of {M : Type → Type → Type} [Treap M] {J R : Type} {lib : Lib} (env : Env R)
    (hhe : env.he = Compiler.heSock) (hfast : FastOK env) (hev : EvRet env) (regOf : J → R) :
    CgHalts (M := M) lib env regOf := by
  intro s f L j hI _
  obtain ⟨code, hpi, -⟩ := hI.ghost
  obtain ⟨n, ⟨g, reg'⟩, h⟩ := skaCallgraph_returns kruskalBT env (stackGuard env) hpi.wf hI.tp hpi.memoNorm hI.ni hhe hfast hev
    (Sock.mk Cape.yes s, f) (regOf j) Sock.noConfusion (wf_root s) (normSock_yes s) (tidy_root s)
  exact ⟨n, g, reg', h⟩

/-- `+eval:ev` returns at the calls of the analysis, with loosely tidy registrations. -/
theorem evRet_model (softSpot : Noun → Option Noun) : EvRet (modelEnv softSpot) := by
  intro c hs hf _ hk
  obtain ⟨e, he⟩ := evalM_returns hs hf hk
  exact ⟨e, he, fun _ _ hr => evalM_fas hk he hr⟩

theorem fastOK_model (softSpot : Noun → Option Noun) : FastOK (modelEnv softSpot) := fastOK_N rfl

/-- **`+ska-callgraph` returns** at some fuel on the root of every poke, for the model of the pill. -/
theorem analysisEnds (regOf : JX Compiler.FinMap Total.Regs → Total.Regs) :
    CgHalts (M := Compiler.FinMap) libP (modelEnv pillSoftSpot) regOf :=
  cgHalts_of _ rfl (fastOK_model _) (evRet_model _) regOf

end Top
end SkaModel
end Formalization
