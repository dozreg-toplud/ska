import proofs.Sound.Compile.FinQRetInv
import proofs.Sound.Compile.FinInline
import proofs.Total.CodeClosed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (Q-RET) at the tables of the pokes: `CodeOKS` and `InlAnnot` are theorems

`proofs/Total` is imported READ ONLY: the poke model walked here is `proofs/Total`'s own (`pokeSF A opt` on `CSt M TM
(JX M R) H (CRX M)`, `proofs/Total/PokeFuel.lean`), whose scan arm `scanArmX` IS `skaPokeB` on `LongB M`
(`proofs/Total/ScanLoop.lean`), the model the port of (Q-RET) walks (`FinQRetInv.lean`).  So there is ONE poke model
and nothing to tie.

EVERYTHING HERE NEEDS THAT `+safe-fol-fol` REFUSES AXIS 0 (`[%0 @] !=(0 p.nomm)`).  Without that test `CodeOKS` is
false at a reached state (witness in the header of `FinQRetInv.lean`: `fol = [2 [[1 1] [0 3]] [1 g]]`, `g = [2 [0 1] 6
[0 2] [1 0 3] 0 0]`).

* `invK_scanArmX`: the scan arm of `%full` keeps `InvK` (its root `[&+s f]` is well formed, normal, tidy and not
  `%void`).
* At the tables of the driver (`tabX`, `tabX0`, whose `code` is `realOf L.code`), with `lib := libT`:
  **`codeOKS_tabX`**, **`inlAnnot_tabX0`**, **`inlAnnot_tabX`** (the last under `InlInv` and `SccT`,
  the two hypotheses of `tabX_eq`: `InlInv` is the clause `inl` of `InvX`, `SccT` is `sccX_sccT`).
-/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Total
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The pokes keep `InvK` -/

/-- **The scan arm of `%full` keeps `InvK`**, at any fuels. -/
theorem invK_scanArmX {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hK : InvK lib L) (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) : InvK lib r.2.1 := by
  obtain ⟨L', reg', sccs, hk, hw, -, -⟩ := scanX_flags (scanArmX_some h)
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hB, hpk, hS⟩ := invK_skaPokeB env hK (wf_root s) (normSock_yes s) hroot (tidy_root s) hk
  exact ⟨flagsWritten_invB hw hB, by rw [hw.1]; exact hpk, by rw [flagsWritten_realOf hw]; exact hS⟩

/-! ## At the tables of the driver -/

/-- `CodeOKS` of the table of the driver read off the state. -/
theorem codeOKS_tabX {lib : Lib} {L : LongB M} (hK : InvK lib L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    Drv.CodeOKS lib (tabX fS L j sccs scc inl).code := hK.codeOKS

/-- (INLINE) of the table whose `inl` is the model of `+inlined` computed at every bell. -/
theorem inlAnnot_tabX0 {L : LongB M} (hK : InvK libT L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) : Drv.InlAnnot (tabX0 fS L j sccs scc) :=
  Drv.inlAnnot_withInl (T := tab0X L j) _ _ hK.codeOKS

/-- **(INLINE) of the table of the driver read off the state** (`inl.cache` first), under the invariant of `inl.cache`
(`InlInv`: the clause `inl` of `InvX`) and `SccT` (its `sccX_sccT`). -/
theorem inlAnnot_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : Drv.InlAnnot (tabX fS L j sccs scc inl) := by
  rw [tabX_eq hi hT]; exact inlAnnot_tabX0 hK fS j sccs scc

end QRet
end SkaModel
end Formalization
