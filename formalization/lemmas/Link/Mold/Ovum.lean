import lemmas.Compiler.OvumMoldFast
import lemmas.Link.Mold.LookSet

/-!
# The mold `ovum` and `+validate-ovum` (helper k22, 2026-12-24)

`+validate-ovum` (Hoon 9878) on ANY context that has the arms it calls (`OvumCtx`: the bell of the arm knows them),
from the runs that track CC made by hand at the pill's own core (`lemmas/Compiler/OvumMoldFast.lean`, stated there at
`vcore`).

* **`validOvum?`**: the noun as an ovum where the Hoon accepts it, on the three kinds that are issued.  `%full`: the
  formula is a cell (at an atom formula the Nock crashes and this is `none`).  `%dire`: `+validate-bell`
  (`Bell.ofNoun?`) and a flag.  `%fast`: a flag and a list of the shape `(list [pax=(lest knot) =sock])`
  (`Compiler.FastM.fastShape`).  `%jets` is `none` here and may return in the Nock (the link is one-way; no `%jets`
  is issued).
* It is NOT `Top.ovumOf?` (`lemmas/Link/State/PokeArm.lean`): that one accepts a `%fast` with an ill shaped list, on
  which the Nock crashes, and leaves the list to the model's `%fast` branch.  Where the whole poke of the model
  returns the two agree: `lemmas/Link/Mold/OvumPoke.lean`.
* **`validOvum_nock`**: the run.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link

open Nock SkaModel Compiler Compiler.FastM SkaModel.Total

theorem Ovum.toNoun_full (s f : Noun) : (Ovum.full s f).toNoun = C (A Tag.full) (C s f) := rfl
theorem Ovum.toNoun_dire (b : Bell) (m : Bool) :
    (Ovum.dire b m).toNoun = C (A Tag.dire) (C b.toNoun (flag m)) := rfl
theorem Ovum.toNoun_fast (r : Bool) (p : Noun) : (Ovum.fast r p).toNoun = C (A Tag.fast) (C (flag r) p) := rfl

/-- **`+validate-ovum`** on the three kinds that are issued. -/
def validOvum? : Noun → Option Ovum
  | Noun.cell (Noun.atom t) (Noun.cell x y) =>
    if t = Tag.full then
      match y with
      | Noun.cell a b => some (Ovum.full x (Noun.cell a b))
      | Noun.atom _ => none
    else if t = Tag.dire then
      (Bell.ofNoun? x).bind fun b =>
        match y with
        | Noun.atom 0 => some (Ovum.dire b true)
        | Noun.atom 1 => some (Ovum.dire b false)
        | _ => none
    else if t = Tag.fast then
      if fastShape y then
        match x with
        | Noun.atom 0 => some (Ovum.fast true y)
        | Noun.atom 1 => some (Ovum.fast false y)
        | _ => none
      else none
    else none
  | _ => none

/-- What is accepted is a noun of the ovum, of one of the three forms. -/
theorem validOvum_some {n : Noun} {ov : Ovum} (h : validOvum? n = some ov) :
    (∃ s a b, n = C (A Tag.full) (C s (C a b)) ∧ ov = Ovum.full s (C a b)) ∨
    (∃ x b m, n = C (A Tag.dire) (C x (flag m)) ∧ Bell.ofNoun? x = some b ∧ ov = Ovum.dire b m) ∨
    (∃ r p, n = C (A Tag.fast) (C (flag r) p) ∧ fastShape p = true ∧ ov = Ovum.fast r p) := by
  rcases n with a | ⟨t | ⟨t1, t2⟩, a | ⟨x, y⟩⟩
  · simp [validOvum?] at h
  · simp [validOvum?] at h
  · simp only [validOvum?] at h
    split at h
    · rename_i e
      subst e
      rcases y with a | ⟨a, b⟩
      · simp at h
      · simp only [Option.some.injEq] at h
        exact Or.inl ⟨x, a, b, rfl, h.symm⟩
    · split at h
      · rename_i e
        subst e
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨b, hb, h⟩ := h
        split at h
        · cases h; exact Or.inr (Or.inl ⟨x, b, true, rfl, hb, rfl⟩)
        · cases h; exact Or.inr (Or.inl ⟨x, b, false, rfl, hb, rfl⟩)
        · cases h
      · split at h
        · rename_i e
          subst e
          split at h
          · rename_i hs
            split at h
            · cases h; exact Or.inr (Or.inr ⟨true, y, rfl, hs, rfl⟩)
            · cases h; exact Or.inr (Or.inr ⟨false, y, rfl, hs, rfl⟩)
            · cases h
          · cases h
        · cases h
  · simp [validOvum?] at h
  · simp [validOvum?] at h

/-- **The arms that `+validate-ovum` and the mold `ovum` call**, at the axes that the Nock uses, in a context `c`. -/
structure OvumCtx (c : Noun) : Prop where
  cape : slot? 84 c = some (gateArm vcapeBat)
  bell : slot? 343 c = some (gateArm vbellBat)
  ovum : slot? 685 c = some ovumArm
  s16 : ∃ x, slot? 524287 c = some x ∧ slot? 1407 x = some listArm ∧ slot? 1406 x = some lestArm
  s15 : ∃ x, slot? 262143 c = some x ∧ slot? 48893 x = some (gateArmS (A 0) knotBat)
  s11 : ∃ x, slot? 511 c = some x ∧ slot? 11 x = some (gateArmS (C (A 1) (A 0)) sockBat) ∧
    slot? 10 x = some (gateArmS (A 1) capeBat)

theorem slamAt_mold_ctx {c : Noun} (h : OvumCtx c) (sam : Noun) :
    slamAt c 685 sam = nock (C ovumBat (C sam c)) ovumBat := by
  simp only [slamAt, h.ovum, Option.bind_some]
  unfold ovumArm
  simp [nock_exec]

/-- The element mold `[pax=(lest knot) =sock]` (`FastM.elemM_run`, on any context with the arms). -/
theorem elemM_run_ctx {c : Noun} (hc : OvumCtx c) :
    ∀ x : Noun, nock (C elemBat (C x c)) elemBat = elemF x := by
  obtain ⟨k16, h16, h16l, h16e⟩ := hc.s16
  obtain ⟨k15, h15, h15k⟩ := hc.s15
  obtain ⟨k11, h11, h11s, h11c⟩ := hc.s11
  intro x
  cases x with
  | atom a =>
    nock_open elemBat
    simp [nock_exec, h16, h16e, lestArm_run, h15, h15k, gateArmS_run, lsbBat_run h16l, elemF]
  | cell pax tem =>
    have h1 := lestM_run (isam := A 0) h16l (knotM_run k15) pax
    have h2 := sockM_run h11c tem
    nock_open elemBat
    simp only [nock_exec, h16, h16e, lestArm_run, h15, h15k, gateArmS_run, lsbBat_run h16l, h1, h11, h11s, h2]
    cases e1 : lestMap knotF pax <;> cases e2 : sockOfNoun? tem <;> simp [elemF, e1, e2, nock_exec]

/-- The mold `ovum` on `[%fast flag p]`. -/
theorem mold_fast_ctx {c : Noun} (hc : OvumCtx c) (r : Bool) {p : Noun} (hp : fastShape p = true) :
    slamAt c 685 (C (A Tag.fast) (C (flag r) p)) = some (C (A Tag.fast) (C (flag r) p)) := by
  obtain ⟨k16, h16, h16l, h16e⟩ := hc.s16
  have hl : ∀ isam, nock (C listBat (C p (C lbBat (C (C elemBat (C isam c)) k16)))) listBat = some p := fun isam => by
    rw [listM_run h16l (elemM_run_ctx hc) p, listMap_elemF, hp]; rfl
  rw [slamAt_mold_ctx hc]
  conv => lhs; arg 2; rw [ovumBat_elem]
  cases r <;> simp [nock_exec, Tag.fast, flag, h16, h16l, listArm_run, lbBat_run, hl]

/-- The mold `ovum` on `[%full s a b]`. -/
theorem mold_full_ctx {c : Noun} (hc : OvumCtx c) (s a b : Noun) :
    slamAt c 685 (C (A Tag.full) (C s (C a b))) = some (C (A Tag.full) (C s (C a b))) := by
  rw [slamAt_mold_ctx hc]
  conv => lhs; arg 2; unfold ovumBat
  simp [nock_exec, Tag.full]

theorem vovum_full (c tl : Noun) :
    nock (C vovumBat (C (C (A Tag.full) tl) c)) vovumBat = slamAt c 685 (C (A Tag.full) tl) := by
  nock_open vovumBat
  simp [nock_exec, Tag.full, slamAt]

/-- **`+validate-ovum`**, on every context with the arms it calls: where `validOvum?` is an ovum, the Nock returns
its noun. -/
theorem validOvum_nock {c : Noun} (hc : OvumCtx c) {n : Noun} {ov : Ovum} (h : validOvum? n = some ov) :
    nock (C vovumBat (C n c)) vovumBat = some ov.toNoun := by
  rcases validOvum_some h with ⟨s, a, b, rfl, rfl⟩ | ⟨x, b, m, rfl, hb, rfl⟩ | ⟨r, p, rfl, hp, rfl⟩
  · rw [vovum_full, mold_full_ctx hc]; rfl
  · rw [vovum_dire c hc.cape hc.bell, hb]; rfl
  · rw [vovum_fast, mold_fast_ctx hc r hp]; rfl

end Link
end Formalization

#print axioms Formalization.Link.validOvum_nock
