import proofs.Link.Analysis.EvalFin
import proofs.Total.KonstRet
import proofs.Total.Scc
import proofs.Total.ScanArmRet

/-! # `+mean-konst` returns on the bells that a code nomm names

Two facts for the premise `hmk` of the trap of `+run` ("`+mean-konst` returns on the bell of every `%mean` of the
nomm"), stated without the table:

* **`meanKonstC_ret`**: the restated function of `+mean-konst` on the code table returns at a bell whose sock is
  well formed, whose nomm has no `%10` at axis 0 and whose direct callees all have flags (the proof is
  `Total.efGo_retI` at the table's flags);

Not here: the tie of the kit's code table `cod` to the state (`CodeTab.nomm cod`, `cod.flags` against
the nomms and the flags of the entries of `long.code`), and the list `meanB` of the kit (`meanB nm ⊆ callB nm`). -/

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Total Formalization.SkaModel.PokeM
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeF
open Formalization.SkaModel.RunSpec Formalization.Compiler Formalization.Hoon

/-- **`+mean-konst` on the code table returns at a bell with a sound nomm.** -/
theorem meanKonstC_ret (c : CodeTab) (b : Bell) {m : Nomm} (hm : CodeTab.nomm c b = some m)
    (hw : WellFormed b.less) (ha : Axis10 m)
    (hf : ∀ k ∈ infoB m, ∃ p, c.flags k = some p) : ∃ v, meanKonstC c b = some v := by
  obtain ⟨r, hr⟩ := efGo_retI c.flags m b.less hw ha hf
  exact ⟨if r.2.1 then known r.1 else Option.none, by simp [meanKonstC, efFin, hm, hr]⟩

end Formalization.Link
