import proofs.Link.Support.StdLib
import proofs.Link.Molds.Op

/-!
# `+put:by` of a block whose terminator the run has opened

`putBlob_link` is `putBy_link` at the map of blocks, for a value that stands as `[par body fin]` with `fin` a noun; the
side condition names the terminator, and `blob_fin` closes it from its opened noun.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

theorem putBlob_link (lib : Lib) (m : TreapMap Hoon.mugF Blob) (k : Nat) (p : List Nat) (l : List Pole) (fn : Noun)
    (f : Termin) (hf : fn = f.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C (A k) (C (listNoun A p) (C (listNoun Pole.toNoun l) fn)))
      (C Pill.by.battery (C (HoonMap.toNoun Blob.toNoun m) Pill.layer2)))) Pill.by.put.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k ⟨p, l, f⟩))) := by
  subst hf
  exact putBy_link lib Blob.toNoun m k ⟨p, l, f⟩ gul tr

/-- The encoder of a block, opened at the constructor only. -/
theorem blob_open (p : List Nat) (l : List Pole) (f : Termin) :
    Blob.toNoun ⟨p, l, f⟩ = C (listNoun A p) (C (listNoun Pole.toNoun l) f.toNoun) := rfl

/-- `+weld` of poles, the second list opened. -/
theorem weldP_link (lib : Lib) (l : List Pole) (x : Noun) (l' : List Pole) (hx : x = listNoun Pole.toNoun l') (c gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (listNoun Pole.toNoun l) x) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ l'))) := by
  subst hx
  exact weld_link lib Pole.toNoun l l' c gul tr

theorem poles_nil : A 0 = listNoun Pole.toNoun [] := rfl
theorem poles_equ (l r : Nat) : C (C (A 7696741) (C (A l) (A r))) (A 0) = listNoun Pole.toNoun [Pole.equ l r] := rfl
theorem poles_lob (s : Nat) : C (C (A 6451052) (A s)) (A 0) = listNoun Pole.toNoun [Pole.lob s] := rfl

/-- The second list of `+weld` in `+remove-useless-branching`. -/
macro "weld_poles" : tactic => `(tactic| first | exact poles_nil | exact poles_equ _ _ | exact poles_lob _ | with_reducible rfl)

/-- The terminators whose edges stand opened (the arguments as `~` or as an encoded list). -/
theorem fin_hop0 (t : Nat) : C (A 7368552) (C (A 0) (A t)) = (Termin.hop ⟨[], t⟩).toNoun := rfl
theorem fin_clq2 (s z o : Nat) (a b : List (Option Nat)) :
    C (A 7433315) (C (A s) (C (C (listNoun (unitNoun A) a) (A z)) (C (listNoun (unitNoun A) b) (A o))))
      = (Termin.clq s ⟨a, z⟩ ⟨b, o⟩).toNoun := rfl
theorem fin_eqq2 (l r z o : Nat) (a b : List (Option Nat)) :
    C (A Tag.eqq) (C (A l) (C (A r) (C (C (listNoun (unitNoun A) a) (A z)) (C (listNoun (unitNoun A) b) (A o)))))
      = (Termin.eqq l r ⟨a, z⟩ ⟨b, o⟩).toNoun := rfl
theorem fin_brn2 (s z o : Nat) (a b : List (Option Nat)) :
    C (A Tag.brn) (C (A s) (C (C (listNoun (unitNoun A) a) (A z)) (C (listNoun (unitNoun A) b) (A o))))
      = (Termin.brn s ⟨a, z⟩ ⟨b, o⟩).toNoun := rfl
theorem fin_brz2 (s z o : Nat) (a b : List (Option Nat)) :
    C (A Tag.brz) (C (A s) (C (C (listNoun (unitNoun A) a) (A z)) (C (listNoun (unitNoun A) b) (A o))))
      = (Termin.brz s ⟨a, z⟩ ⟨b, o⟩).toNoun := rfl

/-- The terminator of an opened noun. -/
macro "blob_fin" : tactic => `(tactic| first
  | with_reducible rfl
  | exact fin_hop0 _
  | exact fin_clq2 _ _ _ _ _
  | exact fin_eqq2 _ _ _ _ _ _
  | exact fin_brn2 _ _ _ _ _
  | exact fin_brz2 _ _ _ _ _
  | exact (Termin.toNoun_hop _).symm
  | exact (Termin.toNoun_clq _ _ _).symm
  | exact (Termin.toNoun_eqq _ _ _ _).symm
  | exact (Termin.toNoun_brn _ _ _).symm
  | exact (Termin.toNoun_brz _ _ _).symm
  | exact (Termin.toNoun_jmp _ _).symm
  | exact (Termin.toNoun_jmf _ _ _).symm
  | exact (Termin.toNoun_jsp _ _).symm
  | exact (Termin.toNoun_jsf _ _ _).symm
  | exact (Termin.toNoun_don _).symm
  | exact (Termin.toNoun_dox _ _).symm
  | exact (Termin.toNoun_bom _).symm
  | exact (Termin.toNoun_lti _ _ _ _).symm
  | exact (Termin.toNoun_hop ⟨_, _⟩).symm)

end Link
end Formalization
