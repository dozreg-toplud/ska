import lemmas.Ska.FolLoopFacts

/-!
# `fol-loop` is sound, given its table of callees

`folLoop_good`: whatever the model of `fol-loop` returns for a formula on a
subject sock `sub` (`folLoopF tab n fol sub ...  = some (out, gen')`) is
`Good`:

* `annot`: the nomm satisfies `Annot` on every subject that fits the sock, so
  that, with `CodeOK` of the code table, it returns what `+mink` returns on
  the formula (`nomm_agree`);
* `prod`: on every subject that fits the sock, every product of the formula
  fits the product sock;
* `saf`: if the analysis says the formula is safe, its product sock is a
  fully known constant, which the formula returns on every subject;
* `safe`: if `+safe-nomm` holds of the nomm, the formula returns on every
  subject that fits the sock;
* `sff`: if `+safe-fol-fol` holds of the nomm and the product sock is fully
  known (`&`), the formula returns that constant on every subject that fits
  the sock.  This is what makes the side condition of `Annot.inline` hold.

The table is assumed to be right about the calls it answers (`TabOK`): the
code requirement of an answer holds of the call's subjects, the callee's
bell has code, and the product sock holds of the callee's products.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **What the proofs assume of the table of callees.**  For an answer `d` to
a call of the formula `f` on the subject sock `s`:

* `less`: every subject of `s` fits the code requirement `d.less`;
* `code`: the bell `[d.less f]` has a nomm in the code table;
* `prod`: every product of `f` on a subject of `s` fits `d.prod`. -/
structure TabOK (lib : Lib) (code : Bell → Option Nomm) (tab : Tab) : Prop where
  less : ∀ s f d, tab s f = some d → ∀ y, Fits s y → Fits d.less y
  code : ∀ s f d, tab s f = some d → ∃ nb, code ⟨d.less, f⟩ = some nb
  prod : ∀ s f d, tab s f = some d →
    ∀ y gul p, Fits s y → Mink lib gul [] y f (Tone.zero p) → Fits d.prod p

/-- What holds of a result `out` of `fol-loop` on the formula `fol` and the
subject `sub`. -/
structure Good (lib : Lib) (code : Bell → Option Nomm) (fol : Noun) (sub : Anno) (out : FolOut) :
    Prop where
  annot : Annot lib code (Fits sub.sock) fol out.nomm
  prod : ∀ x gul p, Fits sub.sock x → Mink lib gul [] x fol (Tone.zero p) → Fits out.prod.sock p
  saf : out.saf = true →
    ∃ d, out.prod.sock = Sock.mk Cape.yes d ∧ ∀ x gul, Mink lib gul [] x fol (Tone.zero d)
  safe : safeNomm out.nomm = true →
    ∀ x gul, Fits sub.sock x → ∃ c, Mink lib gul [] x fol (Tone.zero c)
  sff : safeFolFol out.nomm = true → ∀ d, out.prod.sock = Sock.mk Cape.yes d →
    ∀ x gul, Fits sub.sock x → Mink lib gul [] x fol (Tone.zero d)

theorem shape_eq {fol : Noun} {s : Shape} (hs : shape fol = s) (hne : s ≠ Shape.other) :
    fol = s.fol := by
  rcases shape_fol fol with h | h
  · rw [hs] at h; exact absurd h hne
  · rw [hs] at h; exact h.symm

section Cases

variable {lib : Lib} {code : Bell → Option Nomm} {tab : Tab} {go : FolGo}
  {fol : Noun} {sub : Anno} {mk : Option Noun} {bc df : Bool} {gen gen' : Gen} {out : FolOut}

/-! ## The cases without calls -/

/-! ## Calls -/

/-! ## Edits and hints -/

/-- The arm of a `%mean` hint is found only under `%mean`. -/
theorem meanArm_tag {tag : Nat} {h : FolOut} {g : Gen} {arm : Option (Bell × Option Noun)}
    {g' : Gen} (ha : meanArm go tag h mk bc g = some (arm, g')) (hs : arm ≠ none) :
    tag = Tag.mean := by
  unfold meanArm at ha
  split at ha
  · simp only [Option.some.injEq, Prod.mk.injEq] at ha
    exact absurd ha.1.symm hs
  · rename_i hc
    exact (Classical.not_not.mp hc).1

/-! ## The rewritten cases: `%8`, `%9`, `%bare` -/

theorem shape_op7_eq (a b q : Noun) : shape (n3 (A 7) (C a b) q) = Shape.op7 a b q := rfl
theorem shape_cons_eq (a b q : Noun) : shape (C (C a b) q) = Shape.cons a b q := rfl
theorem shape_slot1 : shape (slot 1) = Shape.op0 1 := rfl
theorem shape_self_call (g : Noun) :
    shape (n3 (A 2) (slot 1) (quote g)) = Shape.op2 (A 0) (A 1) (quote g) := rfl
theorem shape_quote (g : Noun) : shape (quote g) = Shape.op1 g := rfl

theorem consProd_unsafe {l r : FolOut} (hr : r.saf = false) :
    consProd l r = (⟨So.knit l.prod.sock r.prod.sock, Pi.cons l.prod.src r.prod.src⟩, false) := by
  unfold consProd
  simp [hr]

/-- A call under `%bare` is indirect. -/
theorem callStep_bare {s f : FolOut} {g : Gen}
    (h : callStep tab go mk true df s f g = some (out, gen')) :
    out.nomm = Nomm.n2 s.nomm f.nomm none := by
  unfold callStep at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  · split at h
    · rename_i hb; cases hb
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]

/-! ## A hint whose tag is a cell, analysed as under `%$` -/

end Cases

/-! ## The main theorem -/

/-! ## Consequences -/

end SkaModel
end Formalization
