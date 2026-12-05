import lemmas.Ska.SoftShape

/-! # What the scan can produce, and the soft shape (track K51)

`softForm true dn n` (`Ska/SoftShape.lean`) is the static shape of the soft class.  After track
K51 it has a line for every constructor of `Nomm`, and with `kp = true` it is `false` at exactly
three kinds of node (every other line asks its parts only, and the flag `dn` is read by `%6` alone,
under `dn || kp`):

1. `[%10 [0 v] q]`: a `%10` at axis `0`;
2. `[%2 p q [~ b ~ k]]` with a memo key where `p` is not `[%0 1]` or `q` is not `[%1 f]`;
3. `[%2 [%0 1] [%1 f] [~ b ~ k]]` where the key `k` is a CELL.

The first two are nodes the SCAN never makes (statements about `+fol-loop`, lines 2536 to 2720 of
`desk/lib/nock-compilation.hoon`, and `+inlined`, which copies a `%10` and keeps a keyed call as it
is; NOT proved here, they are facts about the pill's `+fol-loop`):

* `+fol-loop` at `[%10 [a v] q]` with `a = 0` returns `[%0 0]` (line 2671), and the type `nomm`
  says `p.p` is not `0` (line 655);
* a memo key is set at one place, line 2710: `fol-loop(fol [%2 [%0 1] 1 f.fol], memo-key ..)`, so
  the keyed call is `[%2 [%0 1] [%1 f] ..]`.

`ScanNomm n` states the two.  The third kind the compiler CAN make (a hand-written
`~>(%memo.[1 2] ..)`: track X11's inputs `f1`, `f2`, executed, the model agrees), so it is not in
`ScanNomm`; it is the predicate `AtomKeys`.

* **`softForm_of_scan`**: `ScanNomm n → AtomKeys n → softForm true dn n = true`, at either flag.

So the shape conjunct of the classes follows from `ScanNomm` wherever no memo key is a cell, and
the hypothesis `AtomKeys` goes when `softForm`'s first line takes a cell key (the dynamic class has
it, `Compiler.SoftCallOk` at any key; what the static side needs is K50's note 3.1). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- **What the scan (`+fol-loop`) and `+inlined` produce**, as far as the soft shape reads it: no
`%10` at axis `0`, and a call with a memo key is `[%2 [%0 1] [%1 f] ..]`. -/
def ScanNomm : Nomm → Prop
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q (some (_, some _)) => p = Nomm.n0 1 ∧ ∃ f, q = Nomm.n1 f
  | Nomm.n2 p q _ => ScanNomm p ∧ ScanNomm q
  | Nomm.n3 p => ScanNomm p
  | Nomm.n4 p => ScanNomm p
  | Nomm.n5 p q => ScanNomm p ∧ ScanNomm q
  | Nomm.n6 p q r => ScanNomm p ∧ ScanNomm q ∧ ScanNomm r
  | Nomm.n7 p q => ScanNomm p ∧ ScanNomm q
  | Nomm.cons p q => ScanNomm p ∧ ScanNomm q
  | Nomm.n10 a v q => a ≠ 0 ∧ ScanNomm v ∧ ScanNomm q
  | Nomm.n11s _ q _ => ScanNomm q
  | Nomm.n11d _ h q _ => ScanNomm h ∧ ScanNomm q
  | Nomm.n12 p q => ScanNomm p ∧ ScanNomm q
  | Nomm.mean p _ q _ _ => ScanNomm p ∧ ScanNomm q

/-- No memo key of the nomm is a cell (`~+` gives the atom `0`; a cell key is a hand-written
`~>(%memo.[..] ..)`). -/
def AtomKeys : Nomm → Prop
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => (∀ b c d, info ≠ some (b, some (Noun.cell c d))) ∧ AtomKeys p ∧ AtomKeys q
  | Nomm.n3 p => AtomKeys p
  | Nomm.n4 p => AtomKeys p
  | Nomm.n5 p q => AtomKeys p ∧ AtomKeys q
  | Nomm.n6 p q r => AtomKeys p ∧ AtomKeys q ∧ AtomKeys r
  | Nomm.n7 p q => AtomKeys p ∧ AtomKeys q
  | Nomm.cons p q => AtomKeys p ∧ AtomKeys q
  | Nomm.n10 _ v q => AtomKeys v ∧ AtomKeys q
  | Nomm.n11s _ q _ => AtomKeys q
  | Nomm.n11d _ h q _ => AtomKeys h ∧ AtomKeys q
  | Nomm.n12 p q => AtomKeys p ∧ AtomKeys q
  | Nomm.mean p _ q _ _ => AtomKeys p ∧ AtomKeys q

/-- **A nomm the scan can produce, with no cell memo key, is of the soft shape with kept hints**,
at either flag (track K51). -/
theorem softForm_of_scan : ∀ (n : Nomm) (dn : Bool), ScanNomm n → AtomKeys n → softForm true dn n = true
  | Nomm.n0 _, _, _, _ => rfl
  | Nomm.n1 _, _, _, _ => rfl
  | Nomm.n2 p q Option.none, dn, hs, hk => by
    simp only [ScanNomm] at hs
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1 hk.2.1, softForm_of_scan q false hs.2 hk.2.2⟩
  | Nomm.n2 p q (some (b, Option.none)), dn, hs, hk => by
    simp only [ScanNomm] at hs
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1 hk.2.1, softForm_of_scan q false hs.2 hk.2.2⟩
  | Nomm.n2 p q (some (b, some (Noun.atom k))), dn, hs, hk => by
    simp only [ScanNomm] at hs
    obtain ⟨rfl, f, rfl⟩ := hs
    simp only [softForm]
  | Nomm.n2 p q (some (b, some (Noun.cell c d))), dn, hs, hk => absurd rfl (hk.1 b c d)
  | Nomm.n3 p, dn, hs, hk => by
    simp only [softForm]
    exact softForm_of_scan p false hs hk
  | Nomm.n4 p, dn, hs, hk => by
    simp only [softForm]
    exact softForm_of_scan p false hs hk
  | Nomm.n5 p q, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1 hk.1, softForm_of_scan q false hs.2 hk.2⟩
  | Nomm.n6 p q r, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true, Bool.or_true, true_and]
    exact ⟨⟨softForm_of_scan p dn hs.1 hk.1, softForm_of_scan q dn hs.2.1 hk.2.1⟩,
      softForm_of_scan r dn hs.2.2 hk.2.2⟩
  | Nomm.n7 p q, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan q dn hs.2 hk.2, softForm_of_scan p false hs.1 hk.1⟩
  | Nomm.cons p q, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1 hk.1, softForm_of_scan q false hs.2 hk.2⟩
  | Nomm.n10 a v q, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨hs.1, softForm_of_scan v false hs.2.1 hk.1⟩, softForm_of_scan q false hs.2.2 hk.2⟩
  | Nomm.n11s tag q _, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and, Bool.not_eq_true']
    cases ht : hintStatic tag with
    | false => exact Or.inl ⟨rfl, softForm_of_scan q dn hs hk⟩
    | true => exact Or.inr ⟨rfl, softForm_of_scan q false hs hk⟩
  | Nomm.n11d tag h q _, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and, Bool.not_eq_true']
    cases ht : hintDynamic tag with
    | false => exact Or.inl ⟨⟨rfl, Or.inr (softForm_of_scan h false hs.1 hk.1)⟩, softForm_of_scan q dn hs.2 hk.2⟩
    | true => exact Or.inr ⟨⟨rfl, softForm_of_scan q false hs.2 hk.2⟩, softForm_of_scan h false hs.1 hk.1⟩
  | Nomm.n12 p q, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1 hk.1, softForm_of_scan q false hs.2 hk.2⟩
  | Nomm.mean p _ q _ _, dn, hs, hk => by
    simp only [softForm, Bool.and_eq_true, Bool.true_and]
    exact ⟨softForm_of_scan p false hs.1 hk.1, softForm_of_scan q false hs.2 hk.2⟩

end Comp
end SkaModel
end Formalization

#check @Formalization.SkaModel.Comp.ScanNomm
#check @Formalization.SkaModel.Comp.AtomKeys
#check @Formalization.SkaModel.Comp.softForm_of_scan
#print axioms Formalization.SkaModel.Comp.softForm_of_scan
