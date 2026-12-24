import lemmas.Link.L2Base
import lemmas.Link.Mold.OptPut
import lemmas.Total.OptSwitchT

/-!
# The molds of `+switch-chains`: `test`, `plain`, `case` (track L2M, run seven)

The three `=*` molds of the arm (Hoon 9584, 9645, 9688) are tuples of atoms; the driver's model has them as the
structures `STest`, `SPlain`, `SCase` (`lemmas/Total/OptSwitchT.lean`).  The encoders are written BY THE
PROJECTIONS: opened at a variable they give the tuple of the fields with no `match`, so the generated scripts may
name the definitions in `simp` (the rule "never the definition" of the kit is for encoders written by a `match`).
The mold entries are in `tools/linkgen/molds-l2m.txt` under the names `sw-test`, `sw-plain`, `sw-case` (the
Hoon's own names `test`, `plain`, `case` are faces of the arm only).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler
open SkaModel.TotOpt.Opt (STest SPlain SCase)

/-- `test`: `[s=@uvre c=@ hit=@uwoo miss=@uwoo y=@uwoo d=@uvre r=@uvre]`. -/
def swTestN (t : STest) : Noun :=
  C (A t.s) (C (A t.c) (C (A t.hit) (C (A t.miss) (C (A t.y) (C (A t.d) (A t.r))))))

/-- `plain`: `[d=@uvre c=@ hit=@uwoo miss=@uwoo r=@uvre]`. -/
def swPlainN (t : SPlain) : Noun := C (A t.d) (C (A t.c) (C (A t.hit) (C (A t.miss) (A t.r))))

/-- `case`: `[c=@ hit=@uwoo r=@uvre]`. -/
def swCaseN (t : SCase) : Noun := C (A t.c) (C (A t.hit) (A t.r))

theorem swTestN_mk (s c hit miss y d r : Nat) :
    swTestN ⟨s, c, hit, miss, y, d, r⟩ = C (A s) (C (A c) (C (A hit) (C (A miss) (C (A y) (C (A d) (A r)))))) := rfl

theorem swPlainN_mk (d c hit miss r : Nat) :
    swPlainN ⟨d, c, hit, miss, r⟩ = C (A d) (C (A c) (C (A hit) (C (A miss) (A r)))) := rfl

theorem swCaseN_mk (c hit r : Nat) : swCaseN ⟨c, hit, r⟩ = C (A c) (C (A hit) (A r)) := rfl

theorem swTestN_inj {a b : STest} (h : swTestN a = swTestN b) : a = b := by
  cases a; cases b; simp only [swTestN, C, A, Noun.cell.injEq, Noun.atom.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; subst h1 h2 h3 h4 h5 h6 h7; rfl

theorem swPlainN_inj {a b : SPlain} (h : swPlainN a = swPlainN b) : a = b := by
  cases a; cases b; simp only [swPlainN, C, A, Noun.cell.injEq, Noun.atom.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; subst h1 h2 h3 h4 h5; rfl

theorem swCaseN_inj {a b : SCase} (h : swCaseN a = swCaseN b) : a = b := by
  cases a; cases b; simp only [swCaseN, C, A, Noun.cell.injEq, Noun.atom.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl

/-! ## A list kept FOLDED in the run

The derived mold of a list names `listNoun` in `simp`, which opens every encoded list of the goal; then the links of
`+lent`, `+scag`, `+slag` (stated on `listNoun f l`) find no list.  The molds `sw-cases` and `sw-ids` of
`tools/linkgen/molds-l2m.txt` name the lemmas below instead: a list is opened only UNDER a read (`slot?`, `wut`), and
a list of a written length (`[]`, `[x]`) where the Nock builds or compares one. -/

theorem listNounF_slot {α : Type} (f : α → Noun) (x : α) (l : List α) (n : Nat) (h : 1 < n) :
    slot? n (listNoun f (x :: l)) = slot? n (C (f x) (listNoun f l)) := rfl

theorem listNounF_wut_cons {α : Type} (f : α → Noun) (x : α) (l : List α) : wut (listNoun f (x :: l)) = A 0 := rfl

theorem listNounF_wut_nil {α : Type} (f : α → Noun) : wut (listNoun f ([] : List α)) = A 1 := rfl

theorem listNounF_nil {α : Type} (f : α → Noun) : listNoun f ([] : List α) = A 0 := rfl

theorem listNounF_one {α : Type} (f : α → Noun) (x : α) : listNoun f [x] = C (f x) (A 0) := rfl

/-- **`+put:by`** of a block with no parameters, built by the Nock as `[~ body fin]` from an encoded body and an
encoded end (`tree` of `+switch-chains`). -/
theorem putBlobNil_l2 (lib : Lib) (m : TreapMap Hoon.mugF Blob) (k : Nat) (ln fn : Noun) (l : List Pole)
    (f : Termin) (hl : ln = listNoun Pole.toNoun l) (hf : fn = f.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C (A k) (C (A 0) (C ln fn)))
      (C Pill.by.battery (C (HoonMap.toNoun Blob.toNoun m) Pill.layer2)))) Pill.by.put.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k ⟨[], l, f⟩))) := by
  subst hl hf
  exact putBy_l2 lib Blob.toNoun m k ⟨[], l, f⟩ gul tr

end Link
end Formalization

#print axioms Formalization.Link.swTestN_inj
#print axioms Formalization.Link.swPlainN_inj
#print axioms Formalization.Link.swCaseN_inj
#print axioms Formalization.Link.putBlobNil_l2
