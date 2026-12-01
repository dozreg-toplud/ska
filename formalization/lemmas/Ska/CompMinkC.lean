import lemmas.Ska.CompConsLC
import lemmas.Ska.CompSixLSDone

/-!
# `+mink` on a formula that runs as a cons, as a `%6`

README Gaps 12.39, item 12 (s).  The closures of the class `Frag0` read the
formula of a nomm only through how `+mink` runs it: as its parts, with no
more fuel (`fwd`), and back (`bwd`).  `MinkC7` (`CompSevenG.lean`), `MinkC3`,
`MinkC4`, `MinkC5` say that for `%7`, `%3`, `%4`, `%5`; here the same for the
cons (`MinkCC`) and for `%6` (`MinkC6`), with the formulas themselves as
instances (`minkCC_cons`, `minkC6_six`).  So a nomm annotated by another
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

/-- **`+mink` on `f` is the cons of `fh` and `ft`**: `fh` runs with no more
fuel, then `ft`, and the product is the pair (`fwd`); backward, runs of the
parts give one of `f` (`bwd`). -/
structure MinkCC (lib : Lib) (P : Noun → Prop) (f fh ft : Noun) : Prop where
  fwd : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f = some r →
    ∃ n', n' ≤ n ∧ ∃ rh, minkF lib gul n' tm s fh = some rh ∧
      (((∀ q, rh ≠ Tone.zero q) ∧ r = rh) ∨ ∃ x, rh = Tone.zero x ∧ ∃ rt, minkF lib gul n' tm s ft = some rt ∧
        (((∀ q, rt ≠ Tone.zero q) ∧ r = rt) ∨ ∃ y, rt = Tone.zero y ∧ r = Tone.zero (C x y)))
  bwd : ∀ {s gul : Noun} {tm : Trace} {rh : Tone}, P s → Mink lib gul tm s fh rh →
    ((∀ q, rh ≠ Tone.zero q) → Mink lib gul tm s f rh) ∧
    ∀ x rt, rh = Tone.zero x → Mink lib gul tm s ft rt →
      ((∀ q, rt ≠ Tone.zero q) → Mink lib gul tm s f rt) ∧
      ∀ y r, rt = Tone.zero y → r = Tone.zero (C x y) → Mink lib gul tm s f r

/-- The cons `[fh ft]` itself, its head a cell (`minkF_consG`,
`mink_consG_bwd`). -/
theorem minkCC_cons (lib : Lib) (P : Noun → Prop) {fh : Noun} (hfh : ∃ a b, fh = C a b) (ft : Noun) :
    MinkCC lib P (C fh ft) fh ft where
  fwd := fun _ h =>
    let ⟨n', hn, H⟩ := minkF_consG hfh h
    ⟨n', Nat.le_of_lt hn, H⟩
  bwd := fun _ hh => mink_consG_bwd hfh hh

theorem MinkCC.mono {lib : Lib} {P P' : Noun → Prop} {f fh ft : Noun} (M : MinkCC lib P f fh ft)
    (h : ∀ s, P' s → P s) : MinkCC lib P' f fh ft :=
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
