import proofs.Sound.Analysis.ProvFacts

/-!
# The strict reading under one subject: the sock operations of `+know`

`+know` evaluates a function's nomm as socks under ONE subject sock, the bake of its variant, and writes the
sock it has of a callee's subject into the info of each direct call.  `+comp` reads that sock strictly
(`FitsStrict`: a `[| |]` in it claims a cell), in the soft test of the call.  So the law of `+know` is stated in
the strict reading: on every subject that strictly fits the bake, each product sock strictly fits the product.

Unlike the scan (`fol-loop`), `+know` never uses a product sock again under another subject, so no provenance
is needed here: each operation keeps `FitsStrict` as it is.

* `fitsStrict_sockAt`, `pull_fitsStrict`: a part of a strict fit (`+pull:so`);
* `darn_fitsStrict`: Nock 10 (`+darn:so`);
* `joinKnit_fitsStrict`, `doubleInt_fitsStrict_left`, `doubleInt_fitsStrict_right`: the join of the two
  branches of a `%6` (`+double-int`).  Example: the join of `[[& &] 1 2]` and `[[& &] 3 4]` is `[[| |] 0 0]`
  when neither side has provenance, and the product of either branch is a cell.

The cons is `knit_fitsStrict` (`SockFacts.lean`) and the product of a direct call is `patchProd_fitsStrict`
(`ProvFacts.lean`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-- A part of a strict fit. -/
theorem fitsStrict_sockAt : ∀ (π : List Bool) {S : Sock} {n v : Noun}, FitsStrict S n →
    slotAtPath n π = some v → FitsStrict (sockAt S π) v
  | [], _, _, _, h, e => by simp only [slotAtPath, Option.some.injEq] at e; subst e; exact h
  | _ :: _, _, Noun.atom _, _, _, e => by simp [slotAtPath] at e
  | false :: π, _, Noun.cell a b, _, h, e => fitsStrict_sockAt π (fitsStrict_hed h) (by simpa [slotAtPath] using e)
  | true :: π, _, Noun.cell a b, _, h, e => fitsStrict_sockAt π (fitsStrict_tel h) (by simpa [slotAtPath] using e)

/-- **Nock 0 keeps the strict reading**: `+pull:so`. -/
theorem pull_fitsStrict {s s' : Sock} {axe : Nat} {n m : Noun} (hf : FitsStrict s n)
    (hs : slot? axe n = some m) (hp : So.pull s axe = some s') : FitsStrict s' m := by
  have hax : 1 ≤ axe := by
    rcases Nat.lt_or_ge axe 1 with h | h
    · have : axe = 0 := by omega
      subst this; simp [slot?, axisPath_zero] at hs
    · exact h
  obtain ⟨q, hq⟩ := axisPath_pos axe hax
  rw [pull_eq_sockAt hax hq] at hp
  cases hp
  exact fitsStrict_sockAt q hf (by simpa only [slot?, hq] using hs)

/-- **Nock 10 keeps the strict reading**: `+darn:so`. -/
theorem darn_fitsStrict {one two s : Sock} {axe : Nat} {n v n' : Noun} (h1 : FitsStrict one n)
    (h2 : FitsStrict two v) (he : edit? axe v n = some n') (hd : So.darn one axe two = some s) :
    FitsStrict s n' := by
  have h := provO_darn (y := A 0) (provO_zero_iff.mpr h1) (provO_zero_iff.mpr h2) he hd
  have e : Pi.edit (A 0) axe (A 0) = A 0 := by
    unfold Pi.edit; split
    · rfl
    · simp
  rw [e] at h
  exact provO_zero_iff.mp h

/-- The cons of a join keeps the strict reading, whichever cons it takes. -/
theorem joinKnit_fitsStrict {sure : Bool} {h t : Sock} {a b : Noun} (h1 : FitsStrict h a)
    (h2 : FitsStrict t b) : FitsStrict (joinKnit sure h t) (C a b) := by
  unfold joinKnit; split
  · exact knit_fitsStrict h1 h2
  · exact knitFold_fitsStrict h1 h2

theorem fitsStrict_darkCell (a b : Noun) : FitsStrict Sock.darkCell (C a b) :=
  ⟨fits_darkCell _, a, b, rfl, trivial, trivial⟩

theorem doubleInt_fitsStrict_left' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    ∀ n, FitsStrict a.sock n → FitsStrict (doubleInt a b).sock n := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk n hf
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact hf
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  cases sa with
  | void => exact absurd hf id
  | mk ca da =>
  cases sb with
  | void => rw [doubleInt_void_right rfl (by simp) hab]; exact hf
  | mk cb db =>
    apply doubleInt_cases_cell (fun r => FitsStrict r.sock n) hab (fitsStrict_dunno n)
    · intro hc _ _
      obtain ⟨u, w, rfl⟩ := fitsStrict_cell hc hf
      exact fitsStrict_darkCell u w
    · intro hno hc _
      simp only [not_or] at hno
      have h1 : Sock.msr (So.hed (Sock.mk ca da)) + Sock.msr (So.hed (Sock.mk cb db)) < k := by
        have := msr_hed_lt hno.1 da; have := msr_hed_lt hno.2 db; simp only at hk; omega
      have h2 : Sock.msr (So.tel (Sock.mk ca da)) + Sock.msr (So.tel (Sock.mk cb db)) < k := by
        have := msr_tel_lt hno.1 da; have := msr_tel_lt hno.2 db; simp only at hk; omega
      obtain ⟨u, w, rfl⟩ := fitsStrict_cell hc hf
      exact joinKnit_fitsStrict (ih _ _ h1 u (fitsStrict_hed hf)) (ih _ _ h2 w (fitsStrict_tel hf))

theorem doubleInt_fitsStrict_right' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    ∀ n, FitsStrict b.sock n → FitsStrict (doubleInt a b).sock n := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk n hf
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact hf
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  cases sb with
  | void => exact absurd hf id
  | mk cb db =>
  cases sa with
  | void => rw [doubleInt_void_left rfl hab]; exact hf
  | mk ca da =>
    apply doubleInt_cases_cell (fun r => FitsStrict r.sock n) hab (fitsStrict_dunno n)
    · intro _ hc _
      obtain ⟨u, w, rfl⟩ := fitsStrict_cell hc hf
      exact fitsStrict_darkCell u w
    · intro hno _ hc
      simp only [not_or] at hno
      have h1 : Sock.msr (So.hed (Sock.mk ca da)) + Sock.msr (So.hed (Sock.mk cb db)) < k := by
        have := msr_hed_lt hno.1 da; have := msr_hed_lt hno.2 db; simp only at hk; omega
      have h2 : Sock.msr (So.tel (Sock.mk ca da)) + Sock.msr (So.tel (Sock.mk cb db)) < k := by
        have := msr_tel_lt hno.1 da; have := msr_tel_lt hno.2 db; simp only at hk; omega
      obtain ⟨u, w, rfl⟩ := fitsStrict_cell hc hf
      exact joinKnit_fitsStrict (ih _ _ h1 u (fitsStrict_hed hf)) (ih _ _ h2 w (fitsStrict_tel hf))

/-- **`+double-int` keeps the strict reading of its first side.** -/
theorem doubleInt_fitsStrict_left (a b : Anno) {n : Noun} (h : FitsStrict a.sock n) :
    FitsStrict (doubleInt a b).sock n :=
  doubleInt_fitsStrict_left' _ a b (Nat.lt_succ_self _) n h

/-- **`+double-int` keeps the strict reading of its second side.** -/
theorem doubleInt_fitsStrict_right (a b : Anno) {n : Noun} (h : FitsStrict b.sock n) :
    FitsStrict (doubleInt a b).sock n :=
  doubleInt_fitsStrict_right' _ a b (Nat.lt_succ_self _) n h

/-- A sock that knows a part whole is the same in both readings. -/
theorem fitsStrict_yes {d n : Noun} (h : n = d) : FitsStrict (Sock.mk Cape.yes d) n := ⟨h, trivial⟩

end SkaModel
end Formalization
