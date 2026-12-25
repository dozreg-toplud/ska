import proofs.Link.Support.SecondFactBase
import proofs.Link.Optimizer.OptPut
import proofs.Sound.Optimizer.OptSwitch

/-!
# The molds of `+switch-chains`: `test`, `plain`, `case`

The three `=*` molds of the arm are tuples of atoms; the driver's model has them as the
structures `STest`, `SPlain`, `SCase` (`proofs/Sound/Optimizer/OptSwitch.lean`).  The encoders are written BY THE
PROJECTIONS: opened at a variable they give the tuple of the fields with no `match`, so the generated scripts may
name the definitions in `simp` (the rule "never the definition" of the generated scripts is for encoders written by a `match`).
The mold entries are in `proofs/generated/tools/linkgen/molds.txt` under the names `sw-test`, `sw-plain`, `sw-case` (the
Hoon's own names `test`, `plain`, `case` are faces of the arm only).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler
open SkaModel.Opt (STest SPlain SCase)

/-- `test`: `[s=@uvre c=@ hit=@uwoo miss=@uwoo y=@uwoo d=@uvre r=@uvre]`. -/
def swTestN (t : STest) : Noun :=
  C (A t.s) (C (A t.c) (C (A t.hit) (C (A t.miss) (C (A t.y) (C (A t.d) (A t.r))))))

/-- `plain`: `[d=@uvre c=@ hit=@uwoo miss=@uwoo r=@uvre]`. -/
def swPlainN (t : SPlain) : Noun := C (A t.d) (C (A t.c) (C (A t.hit) (C (A t.miss) (A t.r))))

/-- `case`: `[c=@ hit=@uwoo r=@uvre]`. -/
def swCaseN (t : SCase) : Noun := C (A t.c) (C (A t.hit) (A t.r))

/-! ## A list kept FOLDED in the run

The derived mold of a list names `listNoun` in `simp`, which opens every encoded list of the goal; then the links of
`+lent`, `+scag`, `+slag` (stated on `listNoun f l`) find no list.  The molds `sw-cases` and `sw-ids` of
`proofs/generated/tools/linkgen/molds.txt` name the lemmas below instead: a list is opened only UNDER a read (`slot?`, `wut`), and
a list of a written length (`[]`, `[x]`) where the Nock builds or compares one. -/

theorem listNounF_slot {α : Type} (f : α → Noun) (x : α) (l : List α) (n : Nat) (h : 1 < n) :
    slot? n (listNoun f (x :: l)) = slot? n (C (f x) (listNoun f l)) := rfl

theorem listNounF_wut_cons {α : Type} (f : α → Noun) (x : α) (l : List α) : wut (listNoun f (x :: l)) = A 0 := rfl

theorem listNounF_wut_nil {α : Type} (f : α → Noun) : wut (listNoun f ([] : List α)) = A 1 := rfl

theorem listNounF_nil {α : Type} (f : α → Noun) : listNoun f ([] : List α) = A 0 := rfl

theorem listNounF_one {α : Type} (f : α → Noun) (x : α) : listNoun f [x] = C (f x) (A 0) := rfl

/-- **`+put:by`** of a block with no parameters, built by the Nock as `[~ body fin]` from an encoded body and an
encoded end (`tree` of `+switch-chains`). -/
theorem putBlobNil_link (lib : Lib) (m : TreapMap Hoon.mugF Blob) (k : Nat) (ln fn : Noun) (l : List Pole)
    (f : Termin) (hl : ln = listNoun Pole.toNoun l) (hf : fn = f.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C (A k) (C (A 0) (C ln fn)))
      (C Pill.by.battery (C (HoonMap.toNoun Blob.toNoun m) Pill.layer2)))) Pill.by.put.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k ⟨[], l, f⟩))) := by
  subst hl hf
  exact putBy_link lib Blob.toNoun m k ⟨[], l, f⟩ gul tr

end Link
end Formalization
