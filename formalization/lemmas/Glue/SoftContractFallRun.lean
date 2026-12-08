import lemmas.Glue.SoftContractFall
import lemmas.Ska.CoerceSoft
import lemmas.Ska.CompDirectMCalK

/-! # F1 of the raw leaf of `softPess`: the run of the `+coerce-soft` entry at a fall (track S8)

`Glue/SoftContractFall.lean` (S7) states F1 `FallRun`: at a subject the plain need does not split, the
run of the straight `+coerce-soft` ends in is the oracle's answer to the bell by subject on `rebuild`.
Here its parts, in the order of the run (README Gaps 38):

* **`softConsM_run`**: the poles of `+soft-cons` (`softConsM [] nd axe k`), run on registers that hold
  `x` as `nd` asks, put `rebuild (needToOrd nd) k x` in the register they return, and keep every
  register below the state they start from.
* **`failBlock_run`**: the fail block of `+coerce-soft`, `⟨[], kon, jumpOpR b rin (some rub) []⟩`
  (a `%jsp` / `%jsf`), is the oracle's call of `b` by subject on the rebuilt subject.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp

section
variable {Map : Type → Type} [HoonMap Map] {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map}
  {gul : Noun} {st : σ} {t : Trace}

/-- **The poles of `+soft-cons` rebuild the subject**: run on registers that hold `x` as `nd` asks,
they put `rebuild (needToOrd nd) k x` in the register they return, and keep the registers below the
state they start from (they write only registers they allocate). -/
theorem softConsM_run : ∀ (nd : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen Map) (kon : List Pole) (rub : Nat),
    softConsM [] nd axe k g = some ((kon, rub), g') → (∀ y, NMem nd y → y < g.re) →
    g.re ≤ g'.re ∧ rub < g'.re ∧ ∀ (R : Map (Option Noun)) (x : Noun), HoldsN nd R x →
      ∃ R', Runs lib O c gul st t kon R R' ∧ SkaModel.read rub R' = some (rebuild (needToOrd nd) k x) ∧
        ∀ y, y < g.re → SkaModel.read y R' = SkaModel.read y R
  | Need.none, axe, k, g, g', kon, rub, h, _ => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨r, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    cases k with
    | void => simp [crashM] at h
    | mk cp d =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨by simp, by simp, fun R x _ => ⟨_, runs_imm d g.re R, read_store_eq _ _ _, fun y hy => ?_⟩⟩
      exact read_store_ne (by omega) _ _
  | Need.this r, axe, k, g, g', kon, rub, h, hlt => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, hlt r rfl, fun R x hx => ⟨R, Runs.nil R, hx, fun _ _ => rfl⟩⟩
  | Need.both r p q, axe, k, g, g', kon, rub, h, hlt => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨Nat.le_refl _, hlt r (Or.inl rfl), fun R x hx => ⟨R, Runs.nil R, ?_, fun _ _ => rfl⟩⟩
    cases x with
    | atom _ => exact hx.elim
    | cell _ _ => exact hx.1
  | Need.pair p q, axe, k, g, g', kon, rub, h, hlt => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨⟨oh, rh⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨ot, rt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨r, g3, h3, h⟩ := bind_some h
    rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨l1, b1, H1⟩ := softConsM_run p _ _ g g1 oh rh h1 (fun y hy => hlt y (Or.inl hy))
    obtain ⟨l2, b2, H2⟩ := softConsM_run q _ _ g1 g2 ot rt h2 (fun y hy => by have := hlt y (Or.inr hy); omega)
    refine ⟨by simp only; omega, by simp only; omega, fun R x hx => ?_⟩
    cases x with
    | atom _ => exact hx.elim
    | cell xh xt =>
      obtain ⟨R1, r1, v1, k1⟩ := H1 R xh hx.1
      obtain ⟨R2, r2, v2, k2⟩ := H2 R1 xt (holdsN_frame q hx.2 fun y hy => k1 y (hlt y (Or.inr hy)))
      refine ⟨_, (r1.append r2).append (runs_con (by rw [k2 rh b1]; exact v1) v2), read_store_eq _ _ _,
        fun y hy => ?_⟩
      rw [read_store_ne (by omega), k2 y (by omega), k1 y hy]

/-- A `jump-op` with a register (`%jsp`, or `%jsf` with a ring): the oracle's call by subject on what
the register holds. -/
theorem execBlob_jumpOpR_some (b : Bell) (rin : Option Noun) {r : Nat} {R : Map (Option Noun)} {v : Noun}
    (hv : SkaModel.read r R = some v) :
    execBlob lib O c gul st R t ⟨[], [], jumpOpR b rin (some r) []⟩ [] = O.call st b true [v] t gul := by
  cases rin <;> (rw [execBlob]; simp [jumpOpR, hv])

/-- **The fail block of `+coerce-soft`** (`⟨[], kon, jumpOpR b rin (some rub) []⟩`, `kon` / `rub` from
`softConsM [] nd 1 k`): on registers that hold `x` as `nd` asks, the oracle's call of `b` by subject on
`rebuild (needToOrd nd) k x`. -/
theorem failBlock_run {nd : Need} {k : Sock} {g g' : Comp.Gen Map} {kon : List Pole} {rub : Nat}
    (h : softConsM [] nd 1 k g = some ((kon, rub), g')) (hlt : ∀ y, NMem nd y → y < g.re)
    (b : Bell) (rin : Option Noun) {R : Map (Option Noun)} {x : Noun} (hx : HoldsN nd R x) :
    execBlob lib O c gul st R t ⟨[], kon, jumpOpR b rin (some rub) []⟩ [] =
      O.call st b true [rebuild (needToOrd nd) k x] t gul := by
  obtain ⟨_, _, H⟩ := softConsM_run (lib := lib) (O := O) (c := c) (gul := gul) (st := st) (t := t)
    nd 1 k g g' kon rub h hlt
  obtain ⟨R', hr, hv, _⟩ := H R x hx
  have e := hr [] (jumpOpR b rin (some rub) [])
  rw [List.append_nil] at e
  rw [e, execBlob_jumpOpR_some b rin hv]

end

#check @softConsM_run
#check @execBlob_jumpOpR_some
#check @failBlock_run

end Glue
end SkaModel
end Formalization
