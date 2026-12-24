import lemmas.Link.Mold.EvalFin
import lemmas.Total.KonstRet
import lemmas.Total.Scc
import lemmas.Total.ScanArmRet

/-! # `+mean-konst` returns on the bells that a code nomm names (track MONO, run one, 2026-12-24)

Two facts for the premise `hmk` of the trap of `+run` ("`+mean-konst` returns on the bell of every `%mean` of the
nomm", `S/pil/TRAP-CASES.md` section 7), stated without the kit:

* **`meanKonstC_ret`**: the twin of `+mean-konst` on the code table returns at a bell whose nomm has no `%10` at
  axis 0 and whose direct callees all have flags (the proof is `Total.efGo_retI` at the table's flags);
* **`callB_code`**: every bell that a code nomm names (`callB`: the direct callees AND the bells of its `%mean`s)
  has code, where the calls of the table cover the nomms (`CallsCover`) and stay inside the table (`CallsIn`).

Not here: the tie of the kit's code table `cod` to the state (`CodeTab.nomm cod`, `cod.flags` against
`long.code`, `jets.flags`), and the list `meanB` of the kit (`meanB nm ⊆ callB nm`). -/

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Total Formalization.SkaModel.PokeM
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeF
open Formalization.SkaModel.RunSpec Formalization.Compiler Formalization.Hoon

/-- **`+mean-konst` on the code table returns at a bell with a sound nomm.** -/
theorem meanKonstC_ret (c : CodeTab) (b : Bell) {m : Nomm} (hm : CodeTab.nomm c b = some m) (ha : Axis10 m)
    (hf : ∀ k ∈ infoB m, ∃ p, c.flags k = some p) : ∃ v, meanKonstC c b = some v := by
  obtain ⟨r, hr⟩ := efGo_retI c.flags m b.less ha hf
  exact ⟨if r.2.1 then known r.1 else Option.none, by simp [meanKonstC, efFin, hm, hr]⟩

/-- **Every bell that a code nomm names has code.** -/
theorem callB_code {M : Type → Type → Type} [Treap M] {code : M Bell (VarEntry M)} (hcov : CallsCover code)
    (hin : CallsIn code) {b : Bell} {nm : Nomm} (h : realOf code b = some nm) :
    ∀ k ∈ callB nm, ∃ e, Treap.get code k = some e := fun k hk => by
  obtain ⟨e, he, hc⟩ := calls_of_callB hcov h hk
  exact hin b e k he hc

end Formalization.Link

#print axioms Formalization.Link.meanKonstC_ret
#print axioms Formalization.Link.callB_code
