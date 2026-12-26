import proofs.Total.Instance
import proofs.Total.OptN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The poke model in which `+optimize` has fuel

In `pokeS` (`proofs/Sound/Analysis/PokeModel.lean`) `+optimize` is a total function by its type (`Arms.optimize : Straight Map →
Straight Map`), so `FullAnswers (pokeS A)` ASSUMES that `+optimize` returns.  Here:

* `compileStepF`, `pokeSF A opt`: the same poke with `opt : Straight Map → Option (Straight Map)` in the place of
  `A.optimize`.
* `optArm Ps`: the fuelled driver `Opt.optimizeF` (`proofs/Sound/Optimizer/OptDriver.lean`) at the passes `Ps sfuel`, at a
  switch fuel and a fuel at which it returns when there are any (chosen classically: the Hoon has no fuel).
* `OptIn Ps s`: what the driver-level theorem `optimizeF_totalN` (`OptN.lean`) takes of a straight: an invariant
  `StInv ρ L`, `J`, `R` of its blocks, and `PassTotalN`, `FirstKeep` of the passes at them.  **`optArm_ret`**:
  `OptIn Ps s → ∃ s', optArm Ps s = some s'`.
* **`fullAnswers_fuel`**: `FullAnswers (pokeS A) InvC` and `OptAnswers` (`opt` returns at the straight
  `+compiled-mono` gives at the root) give `FullAnswers (pokeSF A opt) InvC`.

## What is a hypothesis here

`OptInAll` says that every straight `+compiled-mono` gives at the root of a `%full` poke has `OptIn`.  It is a
hypothesis here.  The theorem `optInAllX` (`proofs/Total/OptWire.lean`) proves it at the
Hoon's passes over the invariant `InvXO`.

What is proved in this file under it: the four structural passes return and the two loops of the driver end
(`structLoop_total`, `optimizeOnce_totalN`, `optLoop_totalN`, `optimizeF_totalN`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.TotOpt

section
variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR : Type}

/-- `+scc-of`, then `+compiled-mono` or `+compiled-nary`, then `+optimize` as a function that may not return. -/
def compileStepF (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map)) (st : CSt M Map J H CR)
    (b : Bell) (mono : Bool) : Option (Straight Map × CSt M Map J H CR) :=
  (A.sccOf b st.long st.cache.sccs).bind fun r =>
  let st1 : CSt M Map J H CR := { st with cache := { st.cache with sccs := r.2 } }
  ((if mono then compiledMono A st1 b r.1 else compiledNary A st1 b r.1)).bind fun p =>
    (opt p.1).map fun s => (s, { st1 with cache := p.2 })

/-- **`+poke` with a fuelled `+optimize`**: `pokeS` with `opt` in the place of `A.optimize`. -/
def pokeSF (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map)) (st : CSt M Map J H CR) :
    Ovum → Option (Prod Map × CSt M Map J H CR)
  | Ovum.full s f => (A.skaPoke s f st.long st.jets st.hot).bind fun r =>
      let st1 : CSt M Map J H CR := { st with long := r.2.1, jets := r.2.2.1 }
      match A.jetRoot r.2.2.1 st.hot r.1 with
      | some out => some (Prod.ir r.1 out r.2.2.2, st1)
      | none => (compileStepF A opt st1 r.1 true).map fun p => (Prod.ir r.1 p.1 r.2.2.2, p.2)
  | Ovum.dire b m => (compileStepF A opt st b m).map fun p => (Prod.ir b p.1 (Noun.atom 0), p.2)
  | Ovum.jets p => (A.jetsPoke st p).map fun r =>
      (Prod.drop r.1, { st with jets := r.2.1, hot := r.2.2.1, cache := r.2.2.2 })
  | Ovum.fast r p => (A.fastPoke st r p).map fun q => (Prod.nil, { st with jets := q.1, cache := q.2 })

omit [HoonMap Map] in
/-- The fuelled compile step returns where the total one does and `opt` returns at the straight the compile gives. -/
theorem compileStepF_some (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map))
    (st : CSt M Map J H CR) (b : Bell) (mono : Bool) {p : Straight Map × CSt M Map J H CR}
    (hp : compileStep A st b mono = some p)
    (ho : ∀ q p0, A.sccOf b st.long st.cache.sccs = some q →
      (if mono then compiledMono A { st with cache := { st.cache with sccs := q.2 } } b q.1
        else compiledNary A { st with cache := { st.cache with sccs := q.2 } } b q.1) = some p0 →
      ∃ s', opt p0.1 = some s') :
    ∃ p', compileStepF A opt st b mono = some p' := by
  unfold compileStep at hp
  unfold compileStepF
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨p0, hp0, -⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨s', hs'⟩ := ho q p0 hq hp0
  rw [hq]
  simp only [Option.bind_some]
  rw [hp0]
  simp only [Option.bind_some, hs', Option.map_some]
  exact ⟨_, rfl⟩

/-- **`+optimize` returns at the straight `+compiled-mono` gives at the root** of a `%full` poke whose root is not
a jetted arm with a hot driver. -/
def OptAnswers (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map))
    (InvC : CSt M Map J H CR → Prop) : Prop :=
  ∀ st s f r q p, InvC st → A.skaPoke s f st.long st.jets st.hot = some r → A.jetRoot r.2.2.1 st.hot r.1 = none →
    A.sccOf r.1 r.2.1 st.cache.sccs = some q →
    compiledMono A { long := r.2.1, jets := r.2.2.1, hot := st.hot, cache := { st.cache with sccs := q.2 } } r.1 q.1
      = some p →
    ∃ s', opt p.1 = some s'

omit [HoonMap Map] in
/-- **Every `%full` poke returns on the fuelled model**, where it returns on `pokeS A` and `opt` returns at the
root's straight. -/
theorem fullAnswers_fuel (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map))
    {InvC : CSt M Map J H CR → Prop} (h : FullAnswers (pokeS A) InvC) (ho : OptAnswers A opt InvC) :
    FullAnswers (pokeSF A opt) InvC := by
  intro st s f1 f2 hI
  obtain ⟨r0, h0⟩ := h st s f1 f2 hI
  simp only [pokeS] at h0
  obtain ⟨r, hk, h0⟩ := Option.bind_eq_some_iff.mp h0
  simp only [pokeSF, hk, Option.bind_some]
  cases hj : A.jetRoot r.2.2.1 st.hot r.1 with
  | some out => exact ⟨_, rfl⟩
  | none =>
    simp only [hj] at h0
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h0
    obtain ⟨p', hp'⟩ := compileStepF_some A opt _ r.1 true hp (fun q p0 hq hp0 =>
      ho st s (C f1 f2) r q p0 hI hk hj hq (by simpa using hp0))
    simp only [hp', Option.map_some]
    exact ⟨_, rfl⟩

/-! ## The fuelled driver as `opt` -/

variable [Opt.MapKeys Map]

open Classical in
/-- **`+optimize` as the fuelled driver**: `Opt.optimizeF` at the passes `Ps sfuel`, at a switch fuel `sfuel` and
a fuel at which it returns, when there are any. -/
noncomputable def optArm (Ps : Nat → Opt.Passes Map) (s : Straight Map) : Option (Straight Map) :=
  if h : ∃ k : Nat × Nat, (Opt.optimizeF k.2 (Ps k.1) s).isSome then Opt.optimizeF h.choose.2 (Ps h.choose.1) s
  else none

/-- **What the driver-level theorem takes of a straight** (OPT-IN): at some switch fuel, a rank `ρ`, a list `L` of
the labels, invariants `J`, `RI` and a first-round premise `R` with `PassTotalN`, `FirstKeep` of the passes, and
`StInv`, `J`, `R` of the blocks. -/
def OptIn (Ps : Nat → Opt.Passes Map) (s : Straight Map) : Prop :=
  ∃ (sfuel : Nat) (ρ : Nat → Nat) (L : List Nat) (J RI R : Map Blob → Prop)
    (R' : List Nat × Map (List Nat) × Map Blob → Prop),
    PassTotalN (Ps sfuel) ρ L s.nargs J RI ∧ FirstKeep (Ps sfuel) ρ L s.nargs J RI R R' ∧
      StInv ρ L s.blocks ∧ J s.blocks ∧ R s.blocks

/-- **The fuelled `+optimize` returns** on a straight with `OptIn` (`optimizeF_totalN`). -/
theorem optArm_ret {Ps : Nat → Opt.Passes Map} {s : Straight Map} (h : OptIn Ps s) : ∃ s', optArm Ps s = some s' := by
  obtain ⟨sfuel, ρ, L, J, RI, R, R', hP, hF, hI, hJ, hR⟩ := h
  obtain ⟨F, s', hF'⟩ := optimizeF_totalN hP hF s rfl hI hJ hR
  have hex : ∃ k : Nat × Nat, (Opt.optimizeF k.2 (Ps k.1) s).isSome := ⟨(sfuel, F), by simp [hF' F (Nat.le_refl _)]⟩
  unfold optArm
  rw [dite_eq_left hex]
  exact Option.isSome_iff_exists.mp hex.choose_spec

/-- **(OPT-IN) at the root of every `%full` poke**: the straight `+compiled-mono` gives has `OptIn`.  Proved at
the Hoon's passes by `optInAllX` (`proofs/Total/OptWire.lean`). -/
def OptInAll (A : Arms M Map J H CR) (Ps : Nat → Opt.Passes Map) (InvC : CSt M Map J H CR → Prop) : Prop :=
  ∀ st s f r q p, InvC st → A.skaPoke s f st.long st.jets st.hot = some r → A.jetRoot r.2.2.1 st.hot r.1 = none →
    A.sccOf r.1 r.2.1 st.cache.sccs = some q →
    compiledMono A { long := r.2.1, jets := r.2.2.1, hot := st.hot, cache := { st.cache with sccs := q.2 } } r.1 q.1
      = some p →
    OptIn Ps p.1

theorem optAnswers_of_in {A : Arms M Map J H CR} {Ps : Nat → Opt.Passes Map} {InvC : CSt M Map J H CR → Prop}
    (h : OptInAll A Ps InvC) : OptAnswers A (optArm Ps) InvC :=
  fun st s f r q p hI hk hj hq hp => optArm_ret (h st s f r q p hI hk hj hq hp)

end

/-! ## The instance -/

open Formalization.SkaModel.Comp Formalization.Compiler Formalization.SkaModel.Raw
open Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.RunSpec

variable {M : Type → Type → Type} [Treap M] {J H CR R : Type}

end Formalization.SkaModel.Total
