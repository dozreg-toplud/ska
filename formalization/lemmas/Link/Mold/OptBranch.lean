import lemmas.Ska.OptBranch
import lemmas.Link.State.Inj
import lemmas.Link.Mold.Op
import lemmas.Link.Mold.PoleList
import lemmas.Link.Mold.OptPut
import lemmas.Link.Lib.Rep
import lemmas.Total.OptKeysT

/-!
# `+remove-useless-branching`: its gate, and the test of two blobs (helper k23)

`+remove-useless-branching` (Hoon 9408) is `+rep:by` with one gate.  Here the gate on a block (`rubG`), the arm as the
fold that `repByK_l2` asks, and the encoders of `blob` and `termin` injective, for the tests `=(nex-z nex-o)` and
`!=(new-fin fin.b)`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

@[simp] theorem Blob.toNoun_inj_iff {a b : Blob} : a.toNoun = b.toNoun ↔ a = b :=
  ⟨fun h => State.blob_inj h, fun h => h ▸ rfl⟩

@[simp] theorem Termin.toNoun_inj_iff {a b : Termin} : a.toNoun = b.toNoun ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h2 : (⟨[], [], a⟩ : Blob).toNoun = (⟨[], [], b⟩ : Blob).toNoun := by simp only [Blob.toNoun, h]
  have h3 := State.blob_inj h2
  exact (Blob.mk.inj h3).2.2

/-- The two blocks of a useless branch, and the block that the gate makes of the one at hand. -/
def rubG2 (bl : TreapMap Hoon.mugF Blob) (o : Nat) (par : List Nat) (body epi : List Pole) (fin : Termin) (ch : Bool)
    (new : TreapMap Hoon.mugF Blob) (zt ot : Nat) : Option (Bool × TreapMap Hoon.mugF Blob) :=
  match HoonMap.get bl zt with
  | none => none
  | some nz =>
    match HoonMap.get bl ot with
    | none => none
    | some no =>
      if nz = no then some (true, HoonMap.put new o ⟨par, body ++ epi, Termin.hop ⟨[], zt⟩⟩)
      else some (ch, HoonMap.put new o ⟨par, body ++ [], fin⟩)

/-- The gate of the `+rep:by` at the block `b` of the name `o`, its cases written out. -/
def rubG (bl : TreapMap Hoon.mugF Blob) (o : Nat) (b : Blob) (ch : Bool) (new : TreapMap Hoon.mugF Blob) :
    Option (Bool × TreapMap Hoon.mugF Blob) :=
  match b with
  | ⟨par, body, fin⟩ =>
    match fin with
    | .clq s ⟨za, zt⟩ ⟨oa, ot⟩ =>
      if za = [] then if oa = [] then rubG2 bl o par body [] (.clq s ⟨za, zt⟩ ⟨oa, ot⟩) ch new zt ot else none else none
    | .eqq l r ⟨za, zt⟩ ⟨oa, ot⟩ =>
      if za = [] then if oa = [] then rubG2 bl o par body [Pole.equ l r] (.eqq l r ⟨za, zt⟩ ⟨oa, ot⟩) ch new zt ot else none
      else none
    | .brn s ⟨za, zt⟩ ⟨oa, ot⟩ =>
      if za = [] then if oa = [] then rubG2 bl o par body [Pole.lob s] (.brn s ⟨za, zt⟩ ⟨oa, ot⟩) ch new zt ot else none
      else none
    | .brz s ⟨za, zt⟩ ⟨oa, ot⟩ =>
      if za = [] then if oa = [] then rubG2 bl o par body [] (.brz s ⟨za, zt⟩ ⟨oa, ot⟩) ch new zt ot else none else none
    | fin => some (ch, HoonMap.put new o ⟨par, body ++ [], fin⟩)

/-- The gate at a two-way end, where it returns. -/
theorem rub2_cases {bl : TreapMap Hoon.mugF Blob} {o : Nat} {par : List Nat} {body epi : List Pole} {fin : Termin}
    {ch : Bool} {new : TreapMap Hoon.mugF Blob} {za oa : List (Option Nat)} {zt ot : Nat}
    {r : Bool × TreapMap Hoon.mugF Blob}
    (h : (if za = [] then if oa = [] then rubG2 bl o par body epi fin ch new zt ot else none else none) = some r) :
    za = [] ∧ oa = [] ∧ ∃ nz, HoonMap.get bl zt = some nz ∧ ∃ no, HoonMap.get bl ot = some no ∧
      ((nz = no ∧ r = (true, HoonMap.put new o ⟨par, body ++ epi, Termin.hop ⟨[], zt⟩⟩)) ∨
       (nz ≠ no ∧ r = (ch, HoonMap.put new o ⟨par, body ++ [], fin⟩))) := by
  by_cases h1 : za = []
  · by_cases h2 : oa = []
    · rw [if_pos h1, if_pos h2] at h
      unfold rubG2 at h
      cases hz : HoonMap.get bl zt with
      | none => rw [hz] at h; cases h
      | some nz =>
        cases ho : HoonMap.get bl ot with
        | none => rw [hz, ho] at h; cases h
        | some no =>
          rw [hz, ho] at h
          dsimp only at h
          refine ⟨h1, h2, nz, rfl, no, rfl, ?_⟩
          by_cases h3 : nz = no
          · rw [if_pos h3] at h; cases h; exact Or.inl ⟨h3, rfl⟩
          · rw [if_neg h3] at h; cases h; exact Or.inr ⟨h3, rfl⟩
    · rw [if_pos h1, if_neg h2] at h; cases h
  · rw [if_neg h1] at h; cases h

theorem rubG2_eq (bl : TreapMap Hoon.mugF Blob) (o : Nat) (par : List Nat) (body epi : List Pole) (fin : Termin) (ch : Bool)
    (new : TreapMap Hoon.mugF Blob) (za oa : List (Option Nat)) (zt ot : Nat) (hf : ∀ j, Termin.hop j ≠ fin) :
    (if za = [] then if oa = [] then rubG2 bl o par body epi fin ch new zt ot else none else none)
      = (rubTwo bl fin ⟨za, zt⟩ ⟨oa, ot⟩ epi).map fun e =>
          (ch || decide (e.2 ≠ fin), HoonMap.put new o (rubBlob ⟨par, body, fin⟩ e)) := by
  unfold rubTwo rubG2
  by_cases h1 : za = []
  · by_cases h2 : oa = []
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      dsimp only
      cases HoonMap.get bl zt with
      | none => rfl
      | some nz =>
        cases HoonMap.get bl ot with
        | none => rfl
        | some no =>
          by_cases h3 : nz = no
          · simp [h3, rubBlob, hf]
          · simp [h3, rubBlob]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; rfl
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]; rfl

theorem rubG_eq (bl : TreapMap Hoon.mugF Blob) (o : Nat) (b : Blob) (ch : Bool) (new : TreapMap Hoon.mugF Blob) :
    rubG bl o b ch new
      = (rubFin bl b.fin).map fun e => (ch || decide (e.2 ≠ b.fin), HoonMap.put new o (rubBlob b e)) := by
  obtain ⟨par, body, fin⟩ := b
  cases fin with
  | clq s z o' => exact rubG2_eq bl o par body [] _ ch new z.args o'.args z.there o'.there (fun _ h => by cases h)
  | eqq l r z o' => exact rubG2_eq bl o par body _ _ ch new z.args o'.args z.there o'.there (fun _ h => by cases h)
  | brn s z o' => exact rubG2_eq bl o par body _ _ ch new z.args o'.args z.there o'.there (fun _ h => by cases h)
  | brz s z o' => exact rubG2_eq bl o par body [] _ ch new z.args o'.args z.there o'.there (fun _ h => by cases h)
  | _ => simp [rubG, rubFin, rubBlob]

theorem rubFold (bl : TreapMap Hoon.mugF Blob) : ∀ (ks : List Nat) (acc : Bool × TreapMap Hoon.mugF Blob),
    ks.foldlM (fun s k => (HoonMap.get bl k).bind fun b => rubG bl k b s.1 s.2) acc
      = ks.foldl (rubStep bl) (some acc)
  | [], _ => rfl
  | k :: ks, acc => by
    have h1 : rubStep bl (some acc) k = (HoonMap.get bl k).bind fun b => rubG bl k b acc.1 acc.2 := by
      simp only [rubG_eq]; rfl
    rw [List.foldlM_cons, List.foldl_cons, h1]
    rcases (HoonMap.get bl k).bind fun b => rubG bl k b acc.1 acc.2 with _ | r
    · rw [rubFold_none]; rfl
    · exact rubFold bl ks r

/-- **`+remove-useless-branching` as the fold of its gate over the keys.** -/
theorem rub_fold (bl : TreapMap Hoon.mugF Blob) :
    (HoonMapKeys.keys bl).foldlM (fun s k => (HoonMap.get bl k).bind fun b => rubG bl k b s.1 s.2)
      (false, HoonMap.empty) = removeUselessBranching bl :=
  rubFold bl _ _

end Link
end Formalization

#print axioms Formalization.Link.rub_fold
#print axioms Formalization.Link.Termin.toNoun_inj_iff
