import lemmas.Ska.CompConsLC
import lemmas.Ska.CompSixLSDone

/-!
# `+mink` on a formula that runs as a cons, as an edit, as a `%6`

README Gaps 12.39, item 12 (s).  The closures of the class `Frag0` read the
formula of a nomm only through how `+mink` runs it: as its parts, with no
more fuel (`fwd`), and back (`bwd`).  `MinkC7` (`CompSevenG.lean`), `MinkC3`,
`MinkC4`, `MinkC5` say that for `%7`, `%3`, `%4`, `%5`; here the same for the
cons and the edit `%10` (`MinkCC` at the product `consK`, `editK a`: C15) and
for `%6` (`MinkC6`), with the formulas themselves as instances
(`minkCC_cons`, `minkCC_ten`, `minkC6_six`).  So a nomm annotated by another
formula that runs the same way (`[8 b c]` for a `%7` nomm, a `%6` with a
constant test for its branch, a dropped hint) is in the class with the same
proof.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The product of a cons. -/
def consK (x y : Noun) : Option Noun := some (C x y)

/-- The product of an edit, `[10 [a v] q]`: the first part is the edited
noun (`q`, which `+mink` runs first), the second the new part (`v`); none
when the edited noun has no axis `a`. -/
def editK (a : Nat) (x y : Noun) : Option Noun := edit? a y x

/-- **`+mink` on `f` is a binary product of `fh` and `ft`** (`K`: the pair,
`consK`, for a cons; the edit, `editK a`, for `[10 [a v] q]`, a crash when
it has no value): `fh` runs with no more fuel, then `ft`, and the product
is `K` of theirs (`fwd`); backward, runs of the parts give one of `f`
(`bwd`). -/
structure MinkCC (lib : Lib) (P : Noun → Prop) (K : Noun → Noun → Option Noun) (f fh ft : Noun) : Prop where
  fwd : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f = some r →
    ∃ n', n' ≤ n ∧ ∃ rh, minkF lib gul n' tm s fh = some rh ∧
      (((∀ q, rh ≠ Tone.zero q) ∧ r = rh) ∨ ∃ x, rh = Tone.zero x ∧ ∃ rt, minkF lib gul n' tm s ft = some rt ∧
        (((∀ q, rt ≠ Tone.zero q) ∧ r = rt) ∨ ∃ y, rt = Tone.zero y ∧ r = toneOf tm (K x y)))
  bwd : ∀ {s gul : Noun} {tm : Trace} {rh : Tone}, P s → Mink lib gul tm s fh rh →
    ((∀ q, rh ≠ Tone.zero q) → Mink lib gul tm s f rh) ∧
    ∀ x rt, rh = Tone.zero x → Mink lib gul tm s ft rt →
      ((∀ q, rt ≠ Tone.zero q) → Mink lib gul tm s f rt) ∧
      ∀ y r, rt = Tone.zero y → r = toneOf tm (K x y) → Mink lib gul tm s f r

/-- The cons `[fh ft]` itself, its head a cell (`minkF_consG`,
`mink_consG_bwd`). -/
theorem minkCC_cons (lib : Lib) (P : Noun → Prop) {fh : Noun} (hfh : ∃ a b, fh = C a b) (ft : Noun) :
    MinkCC lib P consK (C fh ft) fh ft where
  fwd := fun _ h =>
    let ⟨n', hn, H⟩ := minkF_consG hfh h
    ⟨n', Nat.le_of_lt hn, H⟩
  bwd := fun _ hh => mink_consG_bwd hfh hh

/-- **The edit `[10 [a fv] fq]` itself** (`a ≠ 0`): `+mink` runs the edited
noun `fq`, then the new part `fv`, and edits. -/
theorem minkCC_ten (lib : Lib) (P : Noun → Prop) {a : Nat} (ha : a ≠ 0) (fv fq : Noun) :
    MinkCC lib P (editK a) (n3 (A 10) (n2 (A a) fv) fq) fq fv where
  fwd := fun {s gul n tm r} _ h => by
    cases n with
    | zero => simp [minkF] at h
    | succ n' =>
      rw [minkF_succ_eq] at h
      simp only [minkStep, n3, n2, A, if_neg ha] at h
      refine ⟨n', Nat.le_succ _, ?_⟩
      cases eh : minkF lib gul n' tm s fq with
      | none => rw [eh] at h; simp [tbind] at h
      | some rh =>
        rw [eh] at h
        refine ⟨rh, rfl, ?_⟩
        cases rh with
        | one q => simp only [tbind, Option.some.injEq] at h; exact Or.inl ⟨(fun _ e => by cases e), h.symm⟩
        | two t' => simp only [tbind, Option.some.injEq] at h; exact Or.inl ⟨(fun _ e => by cases e), h.symm⟩
        | zero x =>
          refine Or.inr ⟨x, rfl, ?_⟩
          simp only [tbind_zero] at h
          cases et : minkF lib gul n' tm s fv with
          | none => rw [et] at h; simp [tbind] at h
          | some rt =>
            rw [et] at h
            refine ⟨rt, rfl, ?_⟩
            cases rt with
            | one q => simp only [tbind, Option.some.injEq] at h; exact Or.inl ⟨(fun _ e => by cases e), h.symm⟩
            | two t' => simp only [tbind, Option.some.injEq] at h; exact Or.inl ⟨(fun _ e => by cases e), h.symm⟩
            | zero y =>
              simp only [tbind_zero] at h
              refine Or.inr ⟨y, rfl, ?_⟩
              simp only [editK]
              cases he : edit? a y x with
              | none => rw [he] at h; simp only [Option.some.injEq] at h; exact h.symm
              | some z => rw [he] at h; simp only [Option.some.injEq] at h; exact h.symm
  bwd := fun {s gul tm rh} _ hh => by
    obtain ⟨m1, e1⟩ := hh
    refine ⟨fun hn => ⟨m1 + 1, ?_⟩, fun x rt ex ht => ?_⟩
    · rw [minkF_succ_eq]; simp only [minkStep, n3, n2, A, if_neg ha]; rw [e1]
      cases rh with
      | zero q => exact absurd rfl (hn q)
      | one _ => rfl
      | two _ => rfl
    · subst ex
      obtain ⟨m2, e2⟩ := ht
      have e1' := minkF_le lib gul (Nat.le_max_left m1 m2) tm s fq _ e1
      have e2' := minkF_le lib gul (Nat.le_max_right m1 m2) tm s fv _ e2
      refine ⟨fun hn => ⟨max m1 m2 + 1, ?_⟩, fun y r ey er => ⟨max m1 m2 + 1, ?_⟩⟩
      · rw [minkF_succ_eq]; simp only [minkStep, n3, n2, A, if_neg ha]; rw [e1', tbind_zero, e2']
        cases rt with
        | zero q => exact absurd rfl (hn q)
        | one _ => rfl
        | two _ => rfl
      · subst ey er
        rw [minkF_succ_eq]; simp only [minkStep, n3, n2, A, if_neg ha]; rw [e1', tbind_zero, e2', tbind_zero]
        simp only [editK]
        cases edit? a y x <;> rfl

theorem MinkCC.mono {lib : Lib} {P P' : Noun → Prop} {K : Noun → Noun → Option Noun} {f fh ft : Noun}
    (M : MinkCC lib P K f fh ft) (h : ∀ s, P' s → P s) : MinkCC lib P' K f fh ft :=
  ⟨fun hs hm => M.fwd (h _ hs) hm, fun hs hb => M.bwd (h _ hs) hb⟩

/-- **`+mink` on `f` is the `%6` of `fb`, `fc`, `fd`**: `fb` runs with no
more fuel, then the branch its product names (`fwd`); backward (`bwd`). -/
structure MinkC6 (lib : Lib) (P : Noun → Prop) (f fb fc fd : Noun) : Prop where
  fwd : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f = some r →
    ∃ n', n' ≤ n ∧ ∃ rb, minkF lib gul n' tm s fb = some rb ∧
      (((∀ q, rb ≠ Tone.zero q) ∧ r = rb) ∨
       (rb = Tone.zero (A 0) ∧ minkF lib gul n' tm s fc = some r) ∨
       (rb = Tone.zero (A 1) ∧ minkF lib gul n' tm s fd = some r) ∨
       (∃ p, rb = Tone.zero p ∧ p ≠ A 0 ∧ p ≠ A 1 ∧ r = Tone.two tm))
  bwd : ∀ {s gul : Noun} {tm : Trace} {rb : Tone}, P s → Mink lib gul tm s fb rb →
    ((∀ q, rb ≠ Tone.zero q) → Mink lib gul tm s f rb) ∧
    (∀ r, rb = Tone.zero (A 0) → Mink lib gul tm s fc r → Mink lib gul tm s f r) ∧
    (∀ r, rb = Tone.zero (A 1) → Mink lib gul tm s fd r → Mink lib gul tm s f r) ∧
    (∀ p, rb = Tone.zero p → p ≠ A 0 → p ≠ A 1 → Mink lib gul tm s f (Tone.two tm))

/-- `[6 b c d]` itself (`minkF_sixC`, `mink_sixC_bwd`). -/
theorem minkC6_six (lib : Lib) (P : Noun → Prop) (b c d : Noun) : MinkC6 lib P (n4 (A 6) b c d) b c d where
  fwd := fun _ h =>
    let ⟨n', hn, H⟩ := minkF_sixC h
    ⟨n', Nat.le_of_lt hn, H⟩
  bwd := fun _ hb => mink_sixC_bwd hb

theorem MinkC6.mono {lib : Lib} {P P' : Noun → Prop} {f fb fc fd : Noun} (M : MinkC6 lib P f fb fc fd)
    (h : ∀ s, P' s → P s) : MinkC6 lib P' f fb fc fd :=
  ⟨fun hs hm => M.fwd (h _ hs) hm, fun hs hb => M.bwd (h _ hs) hb⟩

end Comp
end SkaModel
end Formalization
