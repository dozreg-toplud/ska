import lemmas.Ska.RawInvGenP
import lemmas.Ska.RawInvKern
import lemmas.Ska.RawInvCut

/-!
# Raw `+comp` output: `+coerce-lazy` from a state with `SIP`

README Gaps 14, track D, the class `FragX`.  Generated from `raw_coerce` of
`RawInvCut.lean` by text substitution: `SI g` becomes `SIP X ρ lo g`,
`si_addOps` and `si_reg` their `SIP` forms (`sip_addOps`, `sip_reg`), and the
names get a `P` (**`raw_coerceP`**).  The state after a `%6` under `%next`
has blocks that hop up and a join with several parameters, so `SI` is false
there, while the proofs use only the fields that `SIP` keeps.  The
`+sure-loop` it calls (`sureLoopG`, `SureLoopOK`, `SureRP`, `raw_sureLoopP`)
lives in `RawInvKern.lean` since track O49e, where `raw_sureLoop` (at `SI`)
is its instance at `Xstd`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]
variable {X : Map Blob → Prop} [XOK X] {ρ : Nat → Nat} {lo : Nat}

/-- **`+coerce-lazy` on a fork-free need at block `o`**: ops in front of `o`
that read first only input registers and define every register of the
need, each once, and fresh ones. -/
theorem raw_coerceP {S : Type} [HoonSet S] {ned : Need} {o : Nat} {laz : Sure S} {less : Cape}
    {g g' : Comp.Gen Map} {b : Blob} {u : Unit} (h : SIP X ρ lo g) (hb : HoonMap.get g.blocks o = some b)
    (nn : NB g.re ned) (dl : Distinct laz.ned) (nl : NB g.re laz.ned)
    (ap : ∀ y, NMem ned y → ¬ NMem laz.ned y) (hf : ∀ y, NMem laz.ned y → ¬ Defd g.blocks y)
    (hc : coerceLazy ned o laz less g = some (u, g')) :
    SIP X ρ lo g' ∧ g'.bo = g.bo ∧ g.re ≤ g'.re ∧ ∃ A,
      (∀ k, HoonMap.get g'.blocks k = if k = o then some (pre A b) else HoonMap.get g.blocks k) ∧
      (∀ y, OpsRF A y → NMem ned y) ∧ (∀ y, NMem laz.ned y → y ∈ defsOf A) ∧
      (∀ y ∈ defsOf A, NMem laz.ned y ∨ (g.re ≤ y ∧ y < g'.re)) := by
  simp only [coerceLazy] at hc
  obtain ⟨lok, g1, hl, hc⟩ := bind_some hc
  obtain ⟨lk, -, el⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at el
  obtain ⟨rfl, rfl⟩ := el
  obtain ⟨tgt, g2, ht, hc⟩ := bind_some hc
  have L := sureRequireLook_spec ht
  obtain ⟨k2, e2⟩ := L.gen
  have l2 := L.le
  have S2 : SIP X ρ lo g2 := by rw [e2]; exact sip_reg h (by rw [e2] at l2; exact l2)
  have b2 : g2.blocks = g.blocks := by rw [e2]
  have keepT : ∀ y, NMem laz.ned y → NMem tgt y := fun y hy => sureRequireLook_keeps ht hy
  have mT : ∀ y, NMem tgt y → NMem laz.ned y ∨ (g.re ≤ y ∧ y < g2.re) := L.mem
  obtain ⟨S3, bo3, l3, A, get3, rf3, cv3, df3⟩ := raw_sureLoopP ned Option.none ned tgt g2 g' b u S2 (by rw [b2]; exact hb)
    (L.dist dl nl)
    (fun y hy => by rcases mT y hy with e | e
                    · have := nl y e; omega
                    · exact e.2)
    (fun y hy => by have := nn y hy; omega)
    (fun y hy ht' => by
      rcases mT y ht' with e | e
      · exact ap y hy e
      · have := nn y hy; omega)
    (fun y hy d => by
      rw [b2] at d
      rcases mT y hy with e | e
      · exact hf y e d
      · have := h.defd_lt d; omega) (fun _ h => h) nofun hc
  refine ⟨S3, by rw [bo3, e2], by omega, A, fun k => by rw [get3, b2], rf3, fun y hy => cv3 y (keepT y hy),
    fun y hy => ?_⟩
  rcases df3 y hy with e | e
  · rcases mT y e with e' | e'
    · exact Or.inl e'
    · exact Or.inr ⟨e'.1, by omega⟩
  · exact Or.inr ⟨by omega, e.2⟩


end Raw
end SkaModel
end Formalization
