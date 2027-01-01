import proofs.Sound.Compile.FinGhostTab

/-!
# The frame bridge: the encoder of the compiler's inner core reads the ovum and the product

A bridge reads a core of the pill as a state of the model (`dec`) and puts a state of the model back into a core
(`enc`).  A first form of the bridge wrote the new core from the old core and the new state alone, and the link of
`+poke` through it was false: two slots of the pill's state are not in the model's state, on purpose (`pend.jets`
and `back.cole` of `long-ska`), and the pill's `+poke` writes `pend.jets` from the ovum (`%fast` with reset
empties it, without reset it does not) and, on
`%full`, from the registrations of the poke, which the Hoon hands to its caller in the product and does not store.

`FrBridge St ok`: the encoder reads the old core, THE OVUM, THE PRODUCT and the new state, so that the slots that
are no part of the model's state (the frame) are written by `enc` as the Hoon writes them.  `ok` is a predicate on
states (a parameter, so that "the pokes keep `ok`" is a theorem about the model and not a choice of the owner of
the bridge): `dec` returns states with `ok` only, and a state with `ok` put back is read back.

* `pkFr`, `retsFr`, `InvFr`: the poke, the readers of shapes and the invariant on cores;
* `OkKept`: the three issued pokes keep `ok` (asked from `ok` before the poke and the invariant after it);
* `sound_fr`, `halting_fr`, `invKept_fr`, `invStart_fr`: the four fields of `Assembly.Premises` that are stated on
  states cross the bridge.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Frame

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.Total
open Formalization.SkaModel.QRet Formalization.Hoon

/-- **A reading of the compiler's inner core as a state of a model, with a frame**: `dec` reads the state, which
has `ok`; `enc cr ov p st'` is the core that the poke of `cr` on the ovum `ov` leaves when the model returns the
product `p` and the state `st'`; a state with `ok` put back is read back. -/
structure FrBridge (St : Type) (ok : St → Prop) where
  dec : Noun → Option St
  enc : Noun → Ovum → Prod TM → St → Noun
  dec_ok : ∀ cr st, dec cr = some st → ok st
  dec_enc : ∀ cr ov p st st', dec cr = some st → ok st' → dec (enc cr ov p st') = some st'

variable {St : Type} {ok : St → Prop}

/-- The poke on states as a poke on cores. -/
def pkFr (B : FrBridge St ok) (poke : St → Ovum → Option (Prod TM × St)) :
    Noun → Ovum → Option (Prod TM × Noun) :=
  fun cr ov => (B.dec cr).bind fun st => (poke st ov).map fun r => (r.1, B.enc cr ov r.1 r.2)

/-- A reader of shapes on states as a reader on cores: `rets.cache` of the state that the core reads as, or the
table that code is compiled against. -/
def retsFr (B : FrBridge St ok) (rd : St → RetsOf) : Noun → RetsOf := fun cr b => (B.dec cr).bind fun st => rd st b

theorem retsFr_eq (B : FrBridge St ok) (rd : St → RetsOf) {cr : Noun} {st : St} (hd : B.dec cr = some st) :
    retsFr B rd cr = rd st := by
  funext b
  simp [retsFr, hd]

/-- The invariant on states as an invariant on cores. -/
def InvFr (B : FrBridge St ok) (Inv : St → Prop) : Noun → Prop := fun cr => ∃ st, B.dec cr = some st ∧ Inv st

/-- **The three issued pokes keep `ok`**: from a state with `ok`, to a state where the invariant holds. -/
structure OkKept (poke : St → Ovum → Option (Prod TM × St)) (Inv : St → Prop) (ok : St → Prop) : Prop where
  dire : ∀ st b m p st', ok st → Inv st' → poke st (Ovum.dire b m) = some (p, st') → ok st'
  full : ∀ st s f p st', ok st → Inv st' → poke st (Ovum.full s f) = some (p, st') → ok st'
  fast : ∀ st r q p st', ok st → Inv st' → poke st (Ovum.fast r q) = some (p, st') → ok st'

theorem pkFr_some {B : FrBridge St ok} {poke : St → Ovum → Option (Prod TM × St)} {cr : Noun} {ov : Ovum}
    {p : Prod TM} {cr' : Noun} (h : pkFr B poke cr ov = some (p, cr')) :
    ∃ st st', B.dec cr = some st ∧ poke st ov = some (p, st') ∧ cr' = B.enc cr ov p st' := by
  unfold pkFr at h
  obtain ⟨st, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨st, r.2, hd, hr, rfl⟩

/-- The needs of a poke on cores are the needs of the poke on states, at the state the core reads as. -/
theorem needOf_pkFr (B : FrBridge St ok) (pk : St → Ovum → Option (Prod TM × St)) {cr : Noun} {st : St}
    (hd : B.dec cr = some st) : needOf (pkFr B pk) cr = needOf pk st := by
  funext b m
  unfold needOf pkFr
  rw [hd]
  simp only [Option.bind_some]
  cases h : pk st (Ovum.dire b m) with
  | none => rfl
  | some r =>
    obtain ⟨p, st'⟩ := r
    cases p <;> rfl

/-- **`Sound` crosses a frame bridge**: the contract of the poke on states is the contract of the poke on cores,
where the pokes keep `ok`. -/
theorem sound_fr (B : FrBridge St ok) {lib : Lib} {pk : St → Ovum → Option (Prod TM × St)} {rets tab : St → RetsOf}
    {Inv : St → Prop} (hk : OkKept pk Inv ok) (h : Sound lib pk rets tab Inv) :
    Sound lib (pkFr B pk) (retsFr B rets) (retsFr B tab) (InvFr B Inv) where
  dire := fun cr b m p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.dire st b m p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.dire b m) p st st' hd (hk.dire st b m p st' (B.dec_ok cr st hd) h1.1 hp1)
    refine ⟨⟨st', hd', h1.1⟩, ?_⟩
    rw [needOf_pkFr B pk hd, needOf_pkFr B pk hd']
    exact h1.2
  full := fun cr s f p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.full st s f p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.full s f) p st st' hd (hk.full st s f p st' (B.dec_ok cr st hd) h1.1 hp1)
    refine ⟨⟨st', hd', h1.1⟩, ?_⟩
    rw [needOf_pkFr B pk hd, needOf_pkFr B pk hd']
    exact h1.2
  direR := fun cr b m p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.dire st b m p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.dire b m) p st st' hd (hk.dire st b m p st' (B.dec_ok cr st hd) h1.1 hp1)
    rw [retsFr_eq B _ hd, retsFr_eq B _ hd']
    exact h.direR st b m p st' hI hp1
  fullR := fun cr s f p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.full st s f p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.full s f) p st st' hd (hk.full st s f p st' (B.dec_ok cr st hd) h1.1 hp1)
    rw [retsFr_eq B _ hd, retsFr_eq B _ hd']
    exact h.fullR st s f p st' hI hp1
  direT := fun cr b m p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.dire st b m p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.dire b m) p st st' hd (hk.dire st b m p st' (B.dec_ok cr st hd) h1.1 hp1)
    rw [retsFr_eq B _ hd, retsFr_eq B _ hd']
    exact h.direT st b m p st' hI hp1
  fullT := fun cr s f p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.full st s f p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.full s f) p st st' hd (hk.full st s f p st' (B.dec_ok cr st hd) h1.1 hp1)
    rw [retsFr_eq B _ hd, retsFr_eq B _ hd']
    exact h.fullT st s f p st' hI hp1
  agr := fun cr hI => by
    obtain ⟨st, hd, hI⟩ := hI
    rw [retsFr_eq B _ hd, retsFr_eq B _ hd]
    exact h.agr st hI
  direK := fun cr b p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.dire st b false p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.dire b false) p st st' hd
      (hk.dire st b false p st' (B.dec_ok cr st hd) h1.1 hp1)
    rw [retsFr_eq B _ hd']
    exact h.direK st b p st' hI hp1
  dire_code := fun cr b m p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.dire st b m p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.dire b m) p st st' hd (hk.dire st b m p st' (B.dec_ok cr st hd) h1.1 hp1)
    obtain ⟨b', c, new, hpe, hc⟩ := h.dire_code st b m p st' hI hp1
    refine ⟨b', c, new, hpe, ?_⟩
    rw [needOf_pkFr B pk hd', retsFr_eq B tab hd']
    exact hc
  full_code := fun cr s f p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.full st s f p st' hI hp1
    have hd' := B.dec_enc cr (Ovum.full s f) p st st' hd (hk.full st s f p st' (B.dec_ok cr st hd) h1.1 hp1)
    obtain ⟨b, c, new, hpe, h2, h3, h4, h5⟩ := h.full_code st s f p st' hI hp1
    refine ⟨b, c, new, hpe, h2, h3, ?_⟩
    rw [needOf_pkFr B pk hd', retsFr_eq B tab hd']
    exact ⟨h4, h5⟩

/-- **The field `halting`** over a frame bridge. -/
theorem halting_fr (B : FrBridge St ok) {poke : St → Ovum → Option (Prod TM × St)} {Inv : St → Prop}
    (h : FullAnswers poke Inv) : Assembly.Halting (pkFr B poke) (InvFr B Inv) := by
  intro cr s f₁ f₂ hI
  obtain ⟨st, hd, hI⟩ := hI
  obtain ⟨r, hr⟩ := h st s f₁ f₂ hI
  exact ⟨(r.1, B.enc cr (Ovum.full s (C f₁ f₂)) r.1 r.2), by simp [pkFr, hd, hr]⟩

/-- **The field `invKept`** over a frame bridge. -/
theorem invKept_fr (B : FrBridge St ok) {poke : St → Ovum → Option (Prod TM × St)} {Inv : St → Prop}
    (hk : OkKept poke Inv ok)
    (h : ∀ st r q p st', Inv st → poke st (Ovum.fast r q) = some (p, st') → Inv st') :
    Assembly.InvKept (pkFr B poke) (InvFr B Inv) := by
  intro cr r q p cr' hI hp
  obtain ⟨st, hd, hI⟩ := hI
  obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkFr_some hp
  rw [hd] at hd1
  cases hd1
  have hI' := h st r q p st' hI hp1
  exact ⟨st', B.dec_enc cr (Ovum.fast r q) p st st' hd (hk.fast st r q p st' (B.dec_ok cr st hd) hI' hp1), hI'⟩

/-- **The field `invStart`** over a frame bridge under which the pill's core reads as a state with the
invariant. -/
theorem invStart_fr (B : FrBridge St ok) {Inv : St → Prop} {st₀ : St} (hd : B.dec cor = some st₀) (h₀ : Inv st₀) :
    Assembly.InvStart (InvFr B Inv) := ⟨st₀, hd, h₀⟩

end Frame
end SkaModel
end Formalization
