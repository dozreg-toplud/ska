import proofs.Sound.Compile.FinShapeStart
import proofs.Total.DireRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cache at the start of a poke: `CacheOK`

The run of the driver (`proofs/Sound/Compile/FinShapeStart.lean`) has premises on the cache `c0` that a run of
the driver starts from.  At the instance of the pokes `c0` is `cacheOf st.cache`, the two tables of the
state as association lists.  This file discharges the first, `hc0 : CacheOK c0`, at every state of the full
model-level reach.

* **`InvXS`**: `InvXD`, and no entry of `sure.cache` holds a `%lax`;
* **`cacheOK_of`**: under it `Drv.CacheOK (cacheOf st.cache)`: no need of `nary.cache` holds a `%lax` (a strictly
  normal need holds none), a bell of `nary.cache` has a sock (it has code), and the clause on `sure.cache`;
* **`stepKeepsS`**, **`fastKeepsS`**: the compile step and the `%fast` poke keep
  `InvXS`: the run of the driver by `compileAll_ok`, `compileUnary_ok`, the cut `pruneC` and the write-back
  by their definitions;

Premises of the instance theorems: `env.registerFast = registerFastN`, (SOFT-RET), `WalkPre`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The invariant -/

/-- **The invariant with `CacheOK` of the cache of the driver**: `InvXD`, and no entry of `sure.cache` holds a
`%lax`. -/
structure InvXS (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvXD lib RG st
  sure : ∀ b nd, Treap.get st.cache.rest.sure b = some nd → ordNoLax nd = true

/-- **`InvXS` holds of the empty state**, with registrations in `RG`. -/
theorem invXS_empty (lib : Lib) {RG : R → Prop} {reg : R} (hR : RG reg) (hot : H) :
    InvXS lib RG (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty⟩⟩⟩ : CSt M TM (JX M R) H (CRX M)) where
  inv := invXD_empty lib hR hot
  sure := fun b s h => by simp [Treap.get_empty] at h

/-- **`CacheOK` of the cache of the driver at a state with `InvXS`**: the premise `hc0` of the run of the driver. -/
theorem cacheOK_of {lib : Lib} {RG : R → Prop} {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXS (M := M) (H := H) lib RG st) : Drv.CacheOK (cacheOf st.cache) where
  nary := fun k s hk => by
    have hg : Treap.get st.cache.nary k = some s := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    refine ⟨ordNoLax_of_snorm _ (hI.inv.inv.inv.nary k s hk), ?_⟩
    obtain ⟨e, he⟩ := hI.inv.naryK k s hg
    have hnb : realOf st.long.code k = some e.nomm := by
      unfold realOf
      rw [he]
      rfl
    exact hI.inv.inv.inv.scan.invB.bellNV k e.nomm hnb
  sure := fun k nd hk => hI.sure k nd ((Treap.mem_tap _ k nd).mp (tbl_get_mem _ k nd hk))

/-! ## The compile step and the pokes -/

/-- **The compile step of a poke keeps `InvXS` when it returns.** -/
theorem stepKeepsS {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXS (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    InvXS lib RG p.2 := by
  refine ⟨stepKeepsD hA hsoft ho opt hI.inv h, ?_⟩
  have hc0 := cacheOK_of hI
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show ∀ b' nd, Treap.get p0.2.rest.sure b' = some nd → ordNoLax nd = true
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hI.sure
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      exact unaryArmX_sure (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hc0 hI.sure hu
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hI.sure
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      exact sccArmX_sure (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hc0 hI.sure hu

/-- **A `%fast` poke keeps `InvXS lib RGN` when it returns**: the cache is kept or dropped. -/
theorem fastKeepsS (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXS (M := M) (H := H) lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXS lib RGN st' := by
  have h0 := fastKeepsD Ar hA opt hI.inv hp
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  refine ⟨h0, fun b s hb => ?_⟩
  have hb' : Treap.get q.2.rest.sure b = some s := hb
  rcases hc with e | e
  · rw [e] at hb'
    exact hI.sure b s hb'
  · rw [e] at hb'
    simp [dropCache, Treap.get_empty] at hb'

end Formalization.SkaModel.Total
