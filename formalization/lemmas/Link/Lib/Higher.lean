import lemmas.Link.Lib.Lists
import lemmas.Hoon.LibSpin

/-!
# Library links: the list arms that take a gate that RETURNS A VALUE (track LIB)

`+turn`, `+murn`, `+spin` in the shape of `roll_l2` (`lemmas/Link/StdLib.lean`): the gate is `[bp bs bc]`, its
own link is the hypothesis `hf`, over `minkR` with the trace and the scry gate quantified, asked only at the
members of the list (and, for a partial gate, only where its model returns).  The call form: the list (and the
first state) are any nouns equal to encodings.

* `turnT_l2`: a total gate `F`, the result `L.map F`.  (`turn_l2` of `StdLib.lean` is the same with the gate's
  link over `nock` and the result's encoder composed with the gate.)
* `turnM_l2`: a partial gate `g : α → Option β`, where `L.mapM g` returns.
* `murn_l2`: a total gate that returns a unit, the result `L.filterMap g`.
* `spin_l2`: a partial gate with a state, `gf : α → σ → Option (β × σ)`, where the model `Hoon.spinT gf`
  returns; `spinT_mapM` reads `spinT` as `List.mapM` in `StateT σ Option`, the form the compiler model writes
  (`par.mapM rr` of `+rewrite-par`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+turn`** with a gate whose model is the total `F`: `List.map F`. -/
theorem turnT_l2 (lib : Lib) {α β : Type} (pn : α → Noun) (pb : β → Noun) (F : α → β) {L : List α}
    {xl bp bs bc : Noun} (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (pb (F x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C turn.battery (C (C xl (C bp (C bs bc))) layer2)) turn.battery
      = some (Tone.zero (listNoun pb (L.map F))) := by
  subst hl
  have h := turn_l2 lib pn (fun x => pb (F x)) L bp bs bc gul tr
    (fun x hx => nock_of_minkR (hf x hx (A 0) []))
  rw [h, listNoun_listN, listNoun_listN, List.map_map]
  rfl

/-- The `mapM` of the gate's Nock over the encodings, where the model's `mapM` returns. -/
theorem mapM_nock {α β : Type} (pn : α → Noun) (pb : β → Noun) (g : α → Option β) (G : Noun → Option Noun) :
    ∀ (L : List α) (R : List β), (∀ x ∈ L, ∀ y, g x = some y → G (pn x) = some (pb y)) →
      L.mapM g = some R → (L.map pn).mapM G = some (R.map pb)
  | [], R, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, R, hf, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    have ih := mapM_nock pn pb g G xs ys (fun z hz => hf z (by simp [hz])) hys
    simp [List.mapM_cons, hf x (by simp) y hy, ih]

/-- **`+turn`** with a gate whose model is the partial `g`, where `L.mapM g` returns. -/
theorem turnM_l2 (lib : Lib) {α β : Type} (pn : α → Noun) (pb : β → Noun) (g : α → Option β) {L : List α}
    {R : List β} {xl bp bs bc : Noun} (hr : L.mapM g = some R) (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ y, g x = some y → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (pb y)))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C turn.battery (C (C xl (C bp (C bs bc))) layer2)) turn.battery
      = some (Tone.zero (listNoun pb R)) := by
  subst hl
  have h := turn_gate_mapM layer2 homoIn_layer2 bp bs bc (fun y => nock (C bp (C y bc)) bp) (L.map pn)
    (fun _ _ => rfl)
  rw [mapM_nock pn pb g (fun y => nock (C bp (C y bc)) bp) L R (fun x hx y hy => nock_of_minkR (hf x hx y hy (A 0) [])) hr] at h
  rw [listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- A `filterMap` of the encodings by a function that is `g` on them is the encoding of the `filterMap` by `g`. -/
theorem filterMap_enc {α β : Type} (pn : α → Noun) (pb : β → Noun) (g : α → Option β) (t : Noun → Option Noun) :
    ∀ (L : List α), (∀ x ∈ L, t (pn x) = (g x).map pb) → (L.map pn).filterMap t = (L.filterMap g).map pb
  | [], _ => rfl
  | x :: xs, h => by
    have ih := filterMap_enc pn pb g t xs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.filterMap_cons, h x (by simp), ih]
    cases g x <;> simp

/-- **`+murn`** with a gate whose model `g` returns a unit: `List.filterMap g`. -/
theorem murn_l2 (lib : Lib) {α β : Type} (pn : α → Noun) (pb : β → Noun) (g : α → Option β) {L : List α}
    {xl bp bs bc : Noun} (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (unitNoun pb (g x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C xl (C bp (C bs bc))) layer2)) murn.battery
      = some (Tone.zero (listNoun pb (L.filterMap g))) := by
  subst hl
  have hn : ∀ x ∈ L, nock (C bp (C (pn x) bc)) bp = some (unitNoun pb (g x)) :=
    fun x hx => nock_of_minkR (hf x hx (A 0) [])
  have h := murn_gate layer2 homoIn_layer2 bp bs bc (fun y => (nock (C bp (C y bc)) bp).getD (A 0)) (L.map pn)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [hn x hx]
      refine ⟨rfl, ?_⟩
      cases g x with
      | none => exact Or.inl rfl
      | some v => exact Or.inr ⟨_, _, rfl⟩)
  have e := filterMap_enc pn pb g (fun x => unitVal ((nock (C bp (C x bc)) bp).getD (A 0))) L
    (fun x hx => by
      simp only [hn x hx, Option.getD_some]
      cases g x <;> rfl)
  rw [e] at h
  rw [listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- **`+spin`** with a gate whose model is the partial `gf` on an item and a state: where the model of the spin
returns the products `R` and the state `s'`, the cell of their encodings.  `I` is an invariant of the state
(for a gate of the door: the mode of `gen`). -/
theorem spin_l2 (lib : Lib) {α β σ : Type} (pn : α → Noun) (pb : β → Noun) (toN : σ → Noun)
    (gf : α → σ → Option (β × σ)) (I : σ → Prop) {L : List α} {s s' : σ} {R : List β}
    {xl x cp cs cc : Noun}
    (hr : spinT gf L s = some (R, s')) (hl : xl = listNoun pn L) (hx : x = toN s) (h0 : I s)
    (hI : ∀ p s r, I s → gf p s = some r → I r.2)
    (hf : ∀ p ∈ L, ∀ s r, I s → gf p s = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C cp (C (C (pn p) (toN s)) cc)) cp = some (Tone.zero (C (pb r.1) (toN r.2))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C spin.battery (C (C xl (C x (C cp (C cs cc)))) layer2)) spin.battery
      = some (Tone.zero (C (listNoun pb R) (toN s'))) := by
  subst hl hx
  have h := spin_gate_T layer2 ⟨flop.arm_at, homoIn_layer2⟩ cp cs cc pn pb toN gf I hI L
    (fun p hp s r hs h' => nock_of_minkR (hf p hp s r hs h' (A 0) [])) s s' R h0 hr
  rw [listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- `spinT` is `List.mapM` in the state monad of the compiler model. -/
theorem spinT_mapM {α β σ : Type} (f : α → StateT σ Option β) : ∀ (L : List α) (s : σ),
    spinT (fun x s => f x s) L s = (L.mapM f) s
  | [], s => by simp [spinT, pure, StateT.pure]
  | x :: xs, s => by
    rw [List.mapM_cons]
    simp only [spinT, bind, StateT.bind, pure, StateT.pure]
    cases f x s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      rw [spinT_mapM f xs r.2]
      cases (xs.mapM f) r.2 <;> rfl

#print axioms turnT_l2
#print axioms turnM_l2
#print axioms murn_l2
#print axioms spin_l2
#print axioms spinT_mapM

end Link
end Formalization
