import lemmas.Ska.Statements

/-! # The interpreter's steps keep an invariant that its two pokes keep (track TOT, run twenty, task 1)

`interp_steps` and `reach_inv` (`lemmas/Ska/Steps.lean`, `lemmas/Ska/Statements.lean`) show that the interpreter
keeps the compiler's invariant from `PokeSteps`: every `%dire` and every `%full` poke keeps the invariant AND the
needs `needOf` only grow.  The second half is the contract's (what was compiled holds); it is not a fact of
termination.  Here the same with the first half alone:

* `PokeKeeps poke Inv`: a `%dire` and a `%full` poke that returns from a state with `Inv` leaves a state with `Inv`;
* **`interp_keeps`**: then every answer of the interpreter's oracle (`interp lib poke k`: a call, which pokes
  `%dire`, Hoon 10112 to 10287; `+eval-top`, which pokes `%full`, Hoon 10367) keeps `Inv`;
* `evalMookLoop_keeps`: `+eval-mook` keeps `Inv` (a `%meaf` frame calls its bell by arguments, Hoon 10358);
* **`reachI_keeps`**: `Inv` holds of every state of `ReachI lib poke st₀` (the model of `Reach` of
  `core/Statement.lean`: `%full`, `%fast`, `+eval-top`, `+eval-mook` on any tone), given `Inv st₀` and that
  `%fast` keeps it.

The interpreter changes the state only through its oracle (`execBlob_state`, `execEntry_state`), so no step of it
need return: the theorems say what a step leaves WHEN it returns. -/

namespace Formalization
namespace SkaModel

open Nock

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- **The two pokes that the interpreter issues keep `Inv`** when they return. -/
structure PokeKeeps (poke : σ → Ovum → Option (Prod Map × σ)) (Inv : σ → Prop) : Prop where
  dire : ∀ st b m p st', Inv st → poke st (Ovum.dire b m) = some (p, st') → Inv st'
  full : ∀ st s f p st', Inv st → poke st (Ovum.full s f) = some (p, st') → Inv st'

/-- The answers of `O` from states where `Inv` holds lead to states where it holds. -/
structure OracleKeeps (Inv : σ → Prop) (O : Oracle σ) : Prop where
  call : ∀ st b m vals t gul ton st', Inv st → O.call st b m vals t gul = some (ton, st') → Inv st'
  nok : ∀ st u f gul ton st', Inv st → O.nok st u f gul = some (ton, st') → Inv st'

/-- **The interpreter keeps an invariant that its two pokes keep**, whatever it runs: its state changes by pokes
only. -/
theorem interp_keeps (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {Inv : σ → Prop}
    (hP : PokeKeeps poke Inv) : ∀ k, OracleKeeps Inv (interp lib poke k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ h => by simp [interp] at h,
                   fun _ _ _ _ _ _ _ h => by simp [interp] at h⟩
  | succ k ih =>
    have hc : ∀ st a m vs t scry ton st', (interp lib poke k).call st a m vs t scry =
        some (ton, st') → Inv st → Inv st' :=
      fun _ _ _ _ _ _ _ _ h hI => ih.call _ _ _ _ _ _ _ _ hI h
    have hn : ∀ st u f scry ton st', (interp lib poke k).nok st u f scry = some (ton, st') →
        Inv st → Inv st' :=
      fun _ _ _ _ _ _ h hI => ih.nok _ _ _ _ _ _ hI h
    constructor
    · intro st b m vals t gul ton st' hI h
      simp only [interp, callBody, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, st1⟩, hp, h⟩ := h
      split at h
      · have h1 := hP.dire _ _ _ _ _ hI hp
        have h2 := execEntry_state (r := (ton, st')) (fun a b => Inv a → Inv b) (fun _ h => h)
          (fun _ _ _ h1 h2 h => h2 (h1 h)) (fun _ _ _ _ _ _ _ h => hc _ _ _ _ _ _ _ _ h)
          (fun _ _ _ _ _ h => hn _ _ _ _ _ _ h) h
        exact h2 h1
      · simp at h
    · intro st u f gul ton st' hI h
      simp only [interp, topBody] at h
      split at h
      · cases h; exact hI
      · split at h
        · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
          cases h; exact hI
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨p, st1⟩, hp, h⟩ := h
        have h1 := hP.full _ _ _ _ _ hI hp
        split at h
        · split at h
          · simp only [Option.bind_eq_some_iff] at h
            obtain ⟨b, _, h⟩ := h
            split at h
            · have h2 := execBlob_state (fun a b => Inv a → Inv b) (fun _ h => h)
                (fun _ _ _ h1 h2 h => h2 (h1 h))
                (fun _ _ _ _ _ _ _ h => hc _ _ _ _ _ _ _ _ h)
                (fun _ _ _ _ _ h => hn _ _ _ _ _ _ h) _ _ _ _ _ _ h
              exact h2 h1
            · simp at h
          · simp at h
        · simp at h

/-- The loop of `+eval-mook` keeps the invariant. -/
theorem evalMookLoop_keeps (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {Inv : σ → Prop}
    (hP : PokeKeeps poke Inv) (k : Nat) :
    ∀ (xs : List Frame) (out res : List Noun) (st st' : σ), Inv st →
      evalMookLoop lib (interp lib poke k) k st xs out = some (res, st') → Inv st'
  | [], out, res, st, st', hI, h => by
    simp only [evalMookLoop, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hI
  | x :: xs, out, res, st, st', hI, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨z, st₁⟩, hr, h⟩ := h
    refine evalMookLoop_keeps lib hP k xs _ res st₁ st' ?_ h
    unfold evalRend at hr
    split at hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr; rw [← hr.2]; exact hI
    · split at hr
      · split at hr
        · simp at hr
        · simp only [Option.bind_eq_some_iff] at hr
          obtain ⟨vs, -, a, -, ⟨ton, st₂⟩, hcall, hr⟩ := hr
          have := (interp_keeps lib hP k).call _ _ _ _ _ _ _ _ hI hcall
          cases ton <;> simp only [Option.some.injEq, Prod.mk.injEq] at hr <;> rw [← hr.2] <;>
            exact this
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hr
        obtain ⟨_, _, _, rfl⟩ := hr
        exact hI

/-- **`+eval-top` keeps the invariant** when it returns. -/
theorem evalTop_keeps (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {Inv : σ → Prop}
    (hP : PokeKeeps poke Inv) {st st' : σ} {s f gul : Noun} {ton : Tone} (hI : Inv st)
    (h : EvalTop lib poke st s f gul ton st') : Inv st' := by
  obtain ⟨k, hk⟩ := h
  exact (interp_keeps lib hP k).nok _ _ _ _ _ _ hI hk

/-- **`+eval-mook` keeps the invariant** when it returns, on any tone. -/
theorem evalMook_keeps (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {Inv : σ → Prop}
    (hP : PokeKeeps poke Inv) {k : Nat} {st st' : σ} {ton : Tone} {toon : Toon} (hI : Inv st)
    (hm : evalMook lib (interp lib poke k) k st ton = some (toon, st')) : Inv st' := by
  cases ton with
  | zero p => simp only [evalMook, Option.some.injEq, Prod.mk.injEq] at hm; rw [← hm.2]; exact hI
  | one p => simp only [evalMook, Option.some.injEq, Prod.mk.injEq] at hm; rw [← hm.2]; exact hI
  | two tr =>
    simp only [evalMook, Option.map_eq_some_iff] at hm
    obtain ⟨⟨out, st''⟩, hloop, hm⟩ := hm
    simp only [Prod.mk.injEq] at hm
    rw [← hm.2]
    exact evalMookLoop_keeps lib hP k _ _ _ _ _ hI hloop

/-- **The invariant holds of every state that a state where it holds can become** by `%full` and `%fast` pokes
and by runs of `+eval-top` and `+eval-mook`: the model of `Reach` of `core/Statement.lean`. -/
theorem reachI_keeps (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {Inv : σ → Prop}
    (hP : PokeKeeps poke Inv)
    (hfast : ∀ st r q p st', Inv st → poke st (Ovum.fast r q) = some (p, st') → Inv st')
    {st₀ st : σ} (h₀ : Inv st₀) (h : ReachI lib poke st₀ st) : Inv st := by
  induction h with
  | start => exact h₀
  | full _ hp ih => exact hP.full _ _ _ _ _ ih hp
  | fast _ hp ih => exact hfast _ _ _ _ _ ih hp
  | top _ htop ih => exact evalTop_keeps lib hP ih htop
  | mook _ hm ih => exact evalMook_keeps lib hP ih hm

end

end SkaModel
end Formalization
