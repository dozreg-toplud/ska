import proofs.Sound.Analysis.HeTurn
import proofs.Sound.Analysis.AnaInv

/-!
# A `%he` turn of the `resolve` loop makes the subject sock smaller

A `%he` turn of `resolve` (`Ana.resolveStep`) happens at an identity `i` that
is not in the graph, after a miss of `+git:mi` at the loop's `orig`, when
`+recursive-call` answers `%he` with `[(msg-sock i.1 b) i.2]` for the subject
sock `b` of a finder of `i`, or of a function in progress with the formula of `i`, with `(he-sock i.1 b)`.  The state
does not change across the turn.  That function is not `i` itself: the walk of the finders passes over `i`, and `i` is
not in progress, as it is not in the graph.  It has the formula of `i` (`KithF`: the finders are kept by formula, and
so are the functions in progress), so `b ≠ i.1`, and `msgSock_he_lt`
of `HeTurn.lean` gives a new subject sock of smaller `heMeasure` (cape size
plus leaves `&`).

This is `recursiveCall_he_lt`.  The
measure is a natural number, so turns `%he` in a row must end.  For example a call whose subject sock is `&+[5 6]`
(measure `2`) makes at most two turns `%he`.
-/

namespace Formalization
namespace SkaModel

open Nock Compiler

namespace Ana

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- The finders of `kith` have the formula of the function they are kept for. -/
def UpFol (kith : Ident → Option (Option Ident × Nat)) : Prop := ∀ u k v, kith u = some k → k.1 = some v → v.2 = u.2

/-- The finder that the walk answers with has the formula of the chain. -/
theorem heUp_fol {test : Sock → Sock → Bool} {kith : Ident → Option (Option Ident × Nat)} {kid : Ident}
    (hk : UpFol kith) : ∀ {left : Nat} {u : Option Ident} {j : Ident}, (∀ v, u = some v → v.2 = kid.2) →
    heUp test kith kid left u = some j → j.2 = kid.2
  | _, none, _, _, h => by simp [heUp] at h
  | 0, some _, _, _, h => by simp [heUp] at h
  | left + 1, some u, j, hu, h => by
    unfold heUp at h
    split at h
    · cases h; exact hu u rfl
    · split at h
      · cases h
      · rename_i k e
        exact heUp_fol hk (fun v hv => (hk u k v e hv).trans (hu u rfl)) h

/-- The function that a call is generalized with has its formula and is not the call, where the call is not in
progress. -/
theorem hePartner_fol {test : Sock → Sock → Bool} {th : Nat} {kid : Ident} {kin : List Ident} {top : Option Ident}
    {kith : Ident → Option (Option Ident × Nat)} {j : Ident} (h : hePartner test th kid kin top kith = some j)
    (hk : UpFol kith) (ht : ∀ v, top = some v → v.2 = kid.2) (hin : ∀ i ∈ kin, i ≠ kid ∧ i.2 = kid.2) :
    j ≠ kid ∧ j.2 = kid.2 := by
  unfold hePartner at h
  split at h
  · rename_i u hu
    cases h
    unfold walkKith at hu
    split at hu
    · cases hu
    · split at hu
      · exact ⟨(heUp_some hu).1, heUp_fol hk ht hu⟩
      · cases hu
  · split at h
    · exact hin j (List.mem_of_find?_eq_some h)
    · cases h

/-- **A `%he` answer of `+recursive-call` has a smaller subject sock**, by `heMeasure`, and the same formula. -/
theorem recursiveCall_he_lt {mug : Noun → Nat} {th : Nat} {kid : Ident} {kin : List Ident} {g : Ident → Option Datum}
    {cap : Cape} {top : Option Ident} {kith : Ident → Option (Option Ident × Nat)} {i : Ident}
    (h : recursiveCall mug heSock th kid kin g cap top kith = some (some (false, i)))
    (hk : UpFol kith) (ht : ∀ v, top = some v → v.2 = kid.2) (hin : ∀ i ∈ kin, i ≠ kid ∧ i.2 = kid.2) :
    heMeasure i.1 < heMeasure kid.1 ∧ i.2 = kid.2 := by
  unfold recursiveCall at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | some j => simp at h
  | none =>
    simp only at h
    split at h
    · simp at h
    · rename_i u hu
      simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, true_and] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨hne, hf⟩ := hePartner_fol hu hk ht hin
      have hhe := (hePartner_some hu).2
      unfold heTest at hhe
      simp only [Bool.and_eq_true] at hhe
      exact ⟨msgSock_he_lt hhe.2 (fun e => hne (Prod.ext e.symm hf)) hm, rfl⟩

/-! ## The finders of a state -/

/-- **The finders are kept by formula**: `up` of a function has its formula, and `near` has a function of the formula it
is asked for. -/
def KithF (st : SkaState M R) : Prop :=
  ∀ i k, Treap.get st.kith i = some k → (∀ v, k.up = some v → v.2 = i.2) ∧ ∀ f v, Treap.get k.near f = some v → v.2 = f

theorem KithF.upFol {st : SkaState M R} (h : KithF st) : UpFol (kCore st.kith) := by
  intro u k v hk hv
  simp only [kCore, Option.map_eq_some_iff] at hk
  obtain ⟨k', hk', rfl⟩ := hk
  exact (h u k' hk').1 v hv

/-- The nearest finder of a formula has that formula. -/
theorem KithF.near {st : SkaState M R} (h : KithF st) (i : Ident) {f : Noun} {v : Ident}
    (hv : Treap.get (Treap.gut st.kith i Kith.bunt).near f = some v) : v.2 = f := by
  unfold Treap.gut at hv
  cases e : Treap.get st.kith i with
  | none => rw [e] at hv; simp [Kith.bunt, Treap.get_empty] at hv
  | some k => rw [e] at hv; exact (h i k e).2 f v hv

theorem KithF.del {st st' : SkaState M R} (h : KithF st) {i : Ident} (e : st'.kith = Treap.del st.kith i) : KithF st' := by
  intro j k hk
  rw [e, Treap.get_del] at hk
  split at hk
  · cases hk
  · exact h j k hk

theorem KithF.find {st : SkaState M R} (h : KithF st) (id : Ident) {f : Noun} {idT : Ident} (hf : idT.2 = f) (kok : Cape) :
    KithF (findNew st id f idT kok) := by
  intro j k hk
  simp only [findNew, Treap.get_put] at hk
  split at hk
  · rename_i e
    cases hk; subst e
    refine ⟨fun v hv => (h.near id hv).trans hf.symm, fun f' v hv => ?_⟩
    simp only [Treap.get_put] at hv
    split at hv
    · rename_i e; cases hv; exact hf.trans e.symm
    · exact h.near id hv
  · exact h j k hk

end Ana

end SkaModel
end Formalization
