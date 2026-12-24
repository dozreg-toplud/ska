import lemmas.Assembly
import lemmas.Total.DirePoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The fields `halting`, `invStart`, `invKept` of `Assembly.Gap`, as far as the types allow (track TOT, run twenty)

`Gap lib pk InvC` (`lemmas/Assembly.lean`, read only) asks its fields of a poke on NOUNS,
`pk : Noun → Ovum → Option (Prod (TreapMap mugF) × Noun)` (the noun is the compiler's inner core), and of an
invariant on nouns, `InvC : Noun → Prop`.  The instance of this track is a poke on a STATE,
`pokeSF (armsI ..) (optArm passesH) : CSt M TM (JX M Regs) H (CRX M) → Ovum → Option (Prod TM × CSt ..)`
(`TM` is `TreapMap mugF`: the products have the type `Gap` asks), with the invariant `InvXD lib RGN` on states.

The distance is one thing: A READING OF THE CORE AS A STATE.  `StBridge St` names it and nothing more: `dec` reads
the state out of a core, `enc` puts a state back into a core, and a state put back is read back (`dec_enc`).  Over
any bridge the poke on states is a poke on nouns (`pkOf`), the invariant on states an invariant on nouns (`InvOf`),
and the three fields follow from the theorems of `DirePoke.lean`:

* **`haltingI`**: `Assembly.Halting (pkOf B poke) (InvOf B (InvXD lib RGN))`;
* **`invKeptI`**: `Assembly.InvKept (pkOf B poke) (InvOf B (InvXD lib RGN))`;
* **`invStartI`**: `Assembly.InvStart (InvOf B (InvXD lib RGN))`, from the ONE bridge fact that the pill's core `cor`
  reads as the empty state;
* **`pokeKeepsGapI`**: the invariant half of `PokeSteps` (the part of the field `contract` that `Gap.reach` uses
  through `reach_inv`): `%dire` and `%full` keep `InvOf B (InvXD lib RGN)`;
* **`reachGapI`**: the invariant holds of every state of `ReachI lib (pkOf B poke) cor`, the reach that
  `reach_model` of the assembly lands in.

WHAT IS NOT HERE (the bridges, each a statement, listed in the report, section 23): a bridge `B` at a concrete `M`
and `H` with `B.dec cor = some (emptyN hot)`; `PokeModel (pkOf B poke)` (the pill's Nock is this poke); the other
half of `PokeSteps` (the needs grow) and the rest of `Contract` on the same `pk` and `InvC`. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.Pill Formalization.SkaModel Formalization.Hoon Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **A reading of the compiler's inner core as a state of a model**: `dec` reads the state, `enc cr st` is the
core `cr` with the state `st` put back, and a state put back is read back.

Superseded by `FrBridge` (2026-12-23): `hpm` was false at every `StBridge`, see track ST. -/
structure StBridge (St : Type) where
  dec : Noun → Option St
  enc : Noun → St → Noun
  dec_enc : ∀ cr st st', dec cr = some st → dec (enc cr st') = some st'

variable {St : Type}

/-- The poke on states as a poke on cores. -/
def pkOf (B : StBridge St) (poke : St → Ovum → Option (Prod TM × St)) : Noun → Ovum → Option (Prod TM × Noun) :=
  fun cr ov => (B.dec cr).bind fun st => (poke st ov).map fun r => (r.1, B.enc cr r.2)

/-- The invariant on states as an invariant on cores. -/
def InvOf (B : StBridge St) (Inv : St → Prop) : Noun → Prop := fun cr => ∃ st, B.dec cr = some st ∧ Inv st

theorem pkOf_some {B : StBridge St} {poke : St → Ovum → Option (Prod TM × St)} {cr : Noun} {ov : Ovum}
    {p : Prod TM} {cr' : Noun} (h : pkOf B poke cr ov = some (p, cr')) :
    ∃ st st', B.dec cr = some st ∧ poke st ov = some (p, st') ∧ cr' = B.enc cr st' := by
  unfold pkOf at h
  obtain ⟨st, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨st, r.2, hd, hr, rfl⟩

/-- A poke on cores keeps `InvOf` where the poke on states keeps the invariant. -/
theorem pkOf_keeps {B : StBridge St} {poke : St → Ovum → Option (Prod TM × St)} {Inv : St → Prop} {ov : Ovum}
    (h : ∀ st p st', Inv st → poke st ov = some (p, st') → Inv st') {cr : Noun} {p : Prod TM} {cr' : Noun}
    (hI : InvOf B Inv cr) (hp : pkOf B poke cr ov = some (p, cr')) : InvOf B Inv cr' := by
  obtain ⟨st, hd, hI⟩ := hI
  obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkOf_some hp
  rw [hd] at hd1
  cases hd1
  exact ⟨st', B.dec_enc cr st st' hd, h st p st' hI hp1⟩

/-- **The field `halting`** over a bridge. -/
theorem halting_of (B : StBridge St) {poke : St → Ovum → Option (Prod TM × St)} {Inv : St → Prop}
    (h : FullAnswers poke Inv) : Assembly.Halting (pkOf B poke) (InvOf B Inv) := by
  intro cr s f₁ f₂ hI
  obtain ⟨st, hd, hI⟩ := hI
  obtain ⟨r, hr⟩ := h st s f₁ f₂ hI
  exact ⟨(r.1, B.enc cr r.2), by simp [pkOf, hd, hr]⟩

/-- **The field `invKept`** over a bridge. -/
theorem invKept_of (B : StBridge St) {poke : St → Ovum → Option (Prod TM × St)} {Inv : St → Prop}
    (h : ∀ st r q p st', Inv st → poke st (Ovum.fast r q) = some (p, st') → Inv st') :
    Assembly.InvKept (pkOf B poke) (InvOf B Inv) :=
  fun _ r q _ _ hI hp => pkOf_keeps (fun st p st' => h st r q p st') hI hp

/-- **The field `invStart`** over a bridge under which the pill's core reads as a state with the invariant. -/
theorem invStart_of (B : StBridge St) {Inv : St → Prop} {st₀ : St} (hd : B.dec cor = some st₀) (h₀ : Inv st₀) :
    Assembly.InvStart (InvOf B Inv) := ⟨st₀, hd, h₀⟩

/-- The invariant half of `PokeSteps` over a bridge. -/
theorem pokeKeeps_of (B : StBridge St) {poke : St → Ovum → Option (Prod TM × St)} {Inv : St → Prop}
    (h : PokeKeeps poke Inv) : PokeKeeps (pkOf B poke) (InvOf B Inv) where
  dire := fun _ b m _ _ hI hp => pkOf_keeps (fun st p st' => h.dire st b m p st') hI hp
  full := fun _ s f _ _ hI hp => pkOf_keeps (fun st p st' => h.full st s f p st') hI hp

/-! ## The instance -/

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **`Halting` of the assembly for the instance**, over any bridge. -/
theorem haltingI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hhe : env.he = Compiler.heSock)
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) :
    Assembly.Halting (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) (InvOf B (InvXD lib RGN)) :=
  halting_of B (fullAnswersI A0 hhe hrf hsoft hW)

/-- **`InvKept` of the assembly for the instance**, over any bridge. -/
theorem invKeptI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    (lib : Lib) (env : Env Regs) (fold frozen : Bool) :
    Assembly.InvKept (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) (InvOf B (InvXD lib RGN)) :=
  invKept_of B (fun _ _ _ _ _ hI hp => fastKeepsI A0 _ hI hp)

/-- **`InvStart` of the assembly for the instance**, over a bridge under which the pill's core `cor` reads as the
empty state. -/
theorem invStartI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (lib : Lib) {hot : H}
    (hd : B.dec cor = some (emptyN hot)) : Assembly.InvStart (InvOf B (InvXD lib RGN)) :=
  invStart_of B hd (invXD_emptyN lib hot)

/-- **The invariant half of `PokeSteps` for the instance**, over any bridge: `%dire` and `%full` keep the
invariant. -/
theorem pokeKeepsGapI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) :
    PokeKeeps (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) (InvOf B (InvXD lib RGN)) :=
  pokeKeeps_of B (pokeKeepsI A0 hrf hsoft hW _)

/-- **The invariant holds of every core that the pill's core becomes** in the model-level reach of the assembly
(`ReachI lib pk cor`: where `reach_model` lands), with `pk` the instance over a bridge. -/
theorem reachGapI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) {hot : H}
    (hd : B.dec cor = some (emptyN hot)) {cr : Noun}
    (h : ReachI lib (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) cor cr) :
    InvOf B (InvXD lib RGN) cr :=
  reachI_keeps lib (pokeKeepsGapI B A0 hrf hsoft hW) (invKeptI B A0 lib env fold frozen) (invStartI B lib hd) h

/-- **From every core of that reach every `%full` poke of the model returns.** -/
theorem haltsGapI (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hhe : env.he = Compiler.heSock)
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    {hot : H} (hd : B.dec cor = some (emptyN hot)) {cr : Noun}
    (h : ReachI lib (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) cor cr) (s f₁ f₂ : Noun) :
    ∃ r, pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)) cr (Ovum.full s (C f₁ f₂)) = some r :=
  haltingI B A0 hhe hrf hsoft hW cr s f₁ f₂ (reachGapI B A0 hrf hsoft hW hd h)

end Formalization.SkaModel.Total
