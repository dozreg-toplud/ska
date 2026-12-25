import proofs.Model.Ska.Sock

/-!
# The strict reading of a sock: what the soft test of a direct call reads

`FitsStrict` (`proofs/Model/Ska/Sock.lean`) is `Fits` with every cell of the cape taken as a claim, also `[| |]`.
This file has what a reader of the sock `a` of a direct call needs, and no more, on `Model/Ska/Sock.lean` alone:

* `FitsStrict.fits`: the strict reading implies the weak one;
* `fitsStrict_iff_fits`: on a sock with no `[| |]` in its cape (`Cape.noDark`) the two agree;
* `fitsStrict_cell`: a sock that knows a cell (`+cell:so`) is strictly fitted by cells only;
* `fitsStrict_hed`, `fitsStrict_tel`: the head and the tail of a strict fit (`+hed:so`, `+tel:so`).

Example: the atom `7` fits `[[| |] 0 0]` (`Sock.darkCell`) under `Fits`; it does not under `FitsStrict`
(`not_fitsStrict_darkCell_atom`), and `+cell:so` of that sock is true.
-/

namespace Formalization
namespace SkaModel

open Nock

theorem FitsCape_isNo : ∀ {c : Cape}, c.isNo = true → ∀ d n, FitsCape c d n
  | Cape.yes, h, _, _ => by simp [Cape.isNo] at h
  | Cape.no, _, _, _ => trivial
  | Cape.cell _ _, h, _, _ => Or.inl h

theorem FitsStrict.fits {s : Sock} {n : Noun} (h : FitsStrict s n) : Fits s n := by
  cases s with
  | void => exact h
  | mk c d => exact h.1

theorem fitsStrict_dunno (n : Noun) : FitsStrict Sock.dunno n := ⟨trivial, trivial⟩

theorem not_fitsStrict_darkCell_atom (k : Nat) : ¬ FitsStrict Sock.darkCell (A k) := by
  rintro ⟨_, nh, nt, e, _⟩
  cases e

theorem fits_darkCell (n : Noun) : Fits Sock.darkCell n := Or.inl rfl

theorem noDark_cell' {h t : Cape} (hd : (Cape.cell h t).noDark = true) :
    ¬ (h = Cape.no ∧ t = Cape.no) ∧ h.noDark = true ∧ t.noDark = true := by
  cases h <;> cases t <;> simp_all [Cape.noDark]

/-- A cape with no `[| |]` that knows nothing is `|`. -/
theorem noDark_isNo : ∀ {c : Cape}, c.noDark = true → c.isNo = true → c = Cape.no
  | Cape.no, _, _ => rfl
  | Cape.yes, _, h => by simp [Cape.isNo] at h
  | Cape.cell h t, hd, hn => by
    simp only [Cape.isNo, Bool.and_eq_true] at hn
    obtain ⟨e, h1, h2⟩ := noDark_cell' hd
    exact absurd ⟨noDark_isNo h1 hn.1, noDark_isNo h2 hn.2⟩ e

theorem noDark_cell {h t : Cape} (hd : (Cape.cell h t).noDark = true) :
    h.noDark = true ∧ t.noDark = true ∧ ¬ (h.isNo = true ∧ t.isNo = true) := by
  obtain ⟨e, h1, h2⟩ := noDark_cell' hd
  exact ⟨h1, h2, fun e' => e ⟨noDark_isNo h1 e'.1, noDark_isNo h2 e'.2⟩⟩

/-- On a cape with no `[| |]`, what fits has the cells of the cape. -/
theorem capeCells_of_noDark : ∀ {c : Cape} {d n : Noun}, c.noDark = true → FitsCape c d n → CapeCells c n
  | Cape.no, _, _, _, _ => trivial
  | Cape.yes, _, _, _, _ => trivial
  | Cape.cell h t, d, n, hd, hf => by
    obtain ⟨h1, h2, h3⟩ := noDark_cell hd
    simp only [FitsCape] at hf
    rcases hf with hno | ⟨dh, dt, nh, nt, _, rfl, fh, ft⟩
    · simp only [Bool.and_eq_true] at hno; exact absurd hno h3
    · exact ⟨nh, nt, rfl, capeCells_of_noDark h1 fh, capeCells_of_noDark h2 ft⟩

/-- **On a sock with no `[| |]` the two readings agree.** -/
theorem fitsStrict_iff_fits {c : Cape} {d n : Noun} (hd : c.noDark = true) :
    FitsStrict (Sock.mk c d) n ↔ Fits (Sock.mk c d) n :=
  ⟨fun h => h.1, fun h => ⟨h, capeCells_of_noDark hd h⟩⟩

/-- On a sock with no `[| |]`, a fit is a strict fit. -/
theorem fitsStrict_of_noDark {S : Sock} {n : Noun} (hd : S.capeD.noDark = true) (h : Fits S n) :
    FitsStrict S n := by
  cases S with
  | void => exact h
  | mk c d => exact (fitsStrict_iff_fits hd).mpr h

/-- **A sock that knows a cell is strictly fitted by cells only.** -/
theorem fitsStrict_cell {k : Sock} {n : Noun} (hc : So.cell k = true) (h : FitsStrict k n) :
    ∃ a b, n = C a b := by
  cases k with
  | void => exact absurd h id
  | mk c d =>
    cases c with
    | no => simp [So.cell] at hc
    | yes =>
      cases d with
      | atom _ => simp [So.cell] at hc
      | cell dh dt => exact ⟨dh, dt, h.1⟩
    | cell ch ct =>
      obtain ⟨nh, nt, e, _⟩ := h.2
      exact ⟨nh, nt, e⟩

/-- **The head of a strict fit.** -/
theorem fitsStrict_hed {k : Sock} {a b : Noun} (h : FitsStrict k (C a b)) : FitsStrict (So.hed k) a := by
  cases k with
  | void => exact absurd h id
  | mk c d =>
    obtain ⟨hf, hc⟩ := h
    cases c with
    | no => exact fitsStrict_dunno a
    | yes =>
      cases d with
      | atom _ => exact fitsStrict_dunno a
      | cell dh dt =>
        have e : C a b = C dh dt := hf
        cases e
        exact ⟨rfl, trivial⟩
    | cell ch ct =>
      cases d with
      | atom _ => exact fitsStrict_dunno a
      | cell dh dt =>
        obtain ⟨nh, nt, e, c1, _⟩ := hc
        cases e
        refine ⟨?_, c1⟩
        simp only [FitsCape] at hf
        rcases hf with hno | ⟨dh', dt', nh', nt', e1, e2, fh, _⟩
        · simp only [Bool.and_eq_true] at hno; exact FitsCape_isNo hno.1 _ _
        · cases e1; cases e2; exact fh

/-- **The tail of a strict fit.** -/
theorem fitsStrict_tel {k : Sock} {a b : Noun} (h : FitsStrict k (C a b)) : FitsStrict (So.tel k) b := by
  cases k with
  | void => exact absurd h id
  | mk c d =>
    obtain ⟨hf, hc⟩ := h
    cases c with
    | no => exact fitsStrict_dunno b
    | yes =>
      cases d with
      | atom _ => exact fitsStrict_dunno b
      | cell dh dt =>
        have e : C a b = C dh dt := hf
        cases e
        exact ⟨rfl, trivial⟩
    | cell ch ct =>
      cases d with
      | atom _ => exact fitsStrict_dunno b
      | cell dh dt =>
        obtain ⟨nh, nt, e, _, c2⟩ := hc
        cases e
        refine ⟨?_, c2⟩
        simp only [FitsCape] at hf
        rcases hf with hno | ⟨dh', dt', nh', nt', e1, e2, _, ft⟩
        · simp only [Bool.and_eq_true] at hno; exact FitsCape_isNo hno.2 _ _
        · cases e1; cases e2; exact ft

/-! ## The strict reading along paths

A cape that knows nothing and is a cell has a `[| |]` somewhere (`isNo_dark`), so the strict reading is the weak
one and, at every path where the cape is `[| |]`, a cell (`fitsStrict_iff_paths`).  The invariant of the
analysis (`ProvR.dark`) is stated in this form. -/

/-- The cape `[| |]`: a cell of which nothing else is known. -/
abbrev Cape.dark : Cape := Cape.cell Cape.no Cape.no

/-- A part, maybe absent, is a cell. -/
def IsCellO : Option Noun → Prop
  | some (Noun.cell _ _) => True
  | _ => False

theorem isCellO_some {n : Noun} (h : IsCellO (some n)) : ∃ a b, n = C a b := by
  cases n with
  | atom _ => exact absurd h id
  | cell a b => exact ⟨a, b, rfl⟩

theorem capeAt_nil (c : Cape) : capeAt c [] = c := by cases c <;> rfl

theorem capeAt_no : ∀ π, capeAt Cape.no π = Cape.no
  | [] => rfl
  | _ :: _ => by simp [capeAt]

theorem capeAt_yes_ne_dark : ∀ π, capeAt Cape.yes π ≠ Cape.dark
  | [] => by simp [capeAt]
  | _ :: _ => by simp [capeAt]

theorem capeAt_no_ne_dark (π : List Bool) : capeAt Cape.no π ≠ Cape.dark := by
  rw [capeAt_no]; simp

theorem capeAt_app : ∀ (c : Cape) (π ρ : List Bool), capeAt c (π ++ ρ) = capeAt (capeAt c π) ρ
  | _, [], _ => by simp [capeAt]
  | Cape.cell h _, false :: π, ρ => capeAt_app h π ρ
  | Cape.cell _ t, true :: π, ρ => capeAt_app t π ρ
  | Cape.no, _ :: π, ρ => by simp [capeAt, capeAt_no]
  | Cape.yes, _ :: π, ρ => by simp [capeAt, capeAt_no]

/-- A `[| |]` in the head of a sock is one of the sock. -/
theorem dark_hed {S : Sock} {ρ : List Bool} (h : capeAt (So.hed S).capeD ρ = Cape.dark) :
    capeAt S.capeD (false :: ρ) = Cape.dark := by
  cases S with
  | void => exact absurd h (capeAt_no_ne_dark ρ)
  | mk c d =>
    cases c with
    | no => exact absurd h (capeAt_no_ne_dark ρ)
    | yes =>
      cases d with
      | atom _ => exact absurd h (capeAt_no_ne_dark ρ)
      | cell _ _ => exact absurd h (capeAt_yes_ne_dark ρ)
    | cell ch ct =>
      cases d with
      | atom _ => exact absurd h (capeAt_no_ne_dark ρ)
      | cell _ _ => exact h

/-- A `[| |]` in the tail of a sock is one of the sock. -/
theorem dark_tel {S : Sock} {ρ : List Bool} (h : capeAt (So.tel S).capeD ρ = Cape.dark) :
    capeAt S.capeD (true :: ρ) = Cape.dark := by
  cases S with
  | void => exact absurd h (capeAt_no_ne_dark ρ)
  | mk c d =>
    cases c with
    | no => exact absurd h (capeAt_no_ne_dark ρ)
    | yes =>
      cases d with
      | atom _ => exact absurd h (capeAt_no_ne_dark ρ)
      | cell _ _ => exact absurd h (capeAt_yes_ne_dark ρ)
    | cell ch ct =>
      cases d with
      | atom _ => exact absurd h (capeAt_no_ne_dark ρ)
      | cell _ _ => exact h

/-- A cape that knows nothing and is not `|` has a `[| |]` in it. -/
theorem isNo_dark' : ∀ (c : Cape), c.isNo = true → c ≠ Cape.no → ∃ π, capeAt c π = Cape.dark
  | Cape.no, _, hne => absurd rfl hne
  | Cape.yes, hn, _ => by simp [Cape.isNo] at hn
  | Cape.cell h t, hn, _ => by
    simp only [Cape.isNo, Bool.and_eq_true] at hn
    by_cases eh : h = Cape.no
    · by_cases et : t = Cape.no
      · subst eh; subst et; exact ⟨[], rfl⟩
      · obtain ⟨π, e⟩ := isNo_dark' t hn.2 et
        exact ⟨true :: π, e⟩
    · obtain ⟨π, e⟩ := isNo_dark' h hn.1 eh
      exact ⟨false :: π, e⟩

/-- A cell of capes that knows nothing has a `[| |]` in it. -/
theorem isNo_dark (h t : Cape) (hn : (Cape.cell h t).isNo = true) :
    ∃ π, capeAt (Cape.cell h t) π = Cape.dark := isNo_dark' _ hn (by simp)

/-- The cells of a cape hold of a noun: at every path where the cape is `[| |]` the noun has a cell. -/
theorem capeCells_paths : ∀ {c : Cape} {n : Noun}, CapeCells c n →
    ∀ π, capeAt c π = Cape.dark → IsCellO (slotAtPath n π) := by
  intro c n hc π
  induction π generalizing c n with
  | nil =>
    intro e
    simp only [capeAt] at e
    subst e
    obtain ⟨nh, nt, rfl, _⟩ := hc
    exact trivial
  | cons b ρ ih =>
    intro e
    cases c with
    | no => exact absurd e (capeAt_no_ne_dark _)
    | yes => exact absurd e (capeAt_yes_ne_dark _)
    | cell h t =>
      obtain ⟨nh, nt, rfl, c1, c2⟩ := hc
      cases b
      · exact ih c1 e
      · exact ih c2 e

/-- The converse, on a noun that fits: what the weak reading leaves open is exactly the `[| |]`. -/
theorem capeCells_of_paths : ∀ {c : Cape} {d n : Noun}, FitsCape c d n →
    (∀ π, capeAt c π = Cape.dark → IsCellO (slotAtPath n π)) → CapeCells c n
  | Cape.no, _, _, _, _ => trivial
  | Cape.yes, _, _, _, _ => trivial
  | Cape.cell h t, d, n, hf, hp => by
    simp only [FitsCape] at hf
    rcases hf with hno | ⟨dh, dt, nh, nt, _, rfl, fh, ft⟩
    · obtain ⟨π0, e0⟩ := isNo_dark h t hno
      have hc := hp π0 e0
      cases n with
      | atom k =>
        cases π0 with
        | nil => exact absurd hc id
        | cons _ _ => exact absurd hc id
      | cell nh nt =>
        simp only [Cape.isNo, Bool.and_eq_true] at hno
        exact ⟨nh, nt, rfl,
          capeCells_of_paths (FitsCape_isNo hno.1 (A 0) nh) (fun π e => hp (false :: π) e),
          capeCells_of_paths (FitsCape_isNo hno.2 (A 0) nt) (fun π e => hp (true :: π) e)⟩
    · exact ⟨nh, nt, rfl, capeCells_of_paths fh (fun π e => hp (false :: π) e),
        capeCells_of_paths ft (fun π e => hp (true :: π) e)⟩

/-- **The strict reading, along paths**: the noun fits, and where the cape is `[| |]` the noun has a cell. -/
theorem fitsStrict_iff_paths {S : Sock} {n : Noun} :
    FitsStrict S n ↔ Fits S n ∧ ∀ π, capeAt S.capeD π = Cape.dark → IsCellO (slotAtPath n π) := by
  cases S with
  | void => exact ⟨fun h => absurd h id, fun h => absurd h.1 id⟩
  | mk c d => exact ⟨fun h => ⟨h.1, capeCells_paths h.2⟩, fun h => ⟨h.1, capeCells_of_paths h.1 h.2⟩⟩

end SkaModel
end Formalization
