import lemmas.Link.L2Base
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

open Nock SkaModel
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

end Link
end Formalization

#print axioms Formalization.Link.swTestN_inj
#print axioms Formalization.Link.swPlainN_inj
#print axioms Formalization.Link.swCaseN_inj
