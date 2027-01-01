import proofs.Sound.Optimizer.StraightCarry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell annotation through `+to-straight`

`StaticAnn` (`EntryStatic.lean`) asks a cell annotation (`Glue.CelAnn`) of every entry of the two caches: every
`%hed s` / `%tal s` of a block comes after a `%cel s` of the same body, or the block is entered only with a cell in
`s`.  An entry is a straight of `+to-straight`.  This file is the carry through that last step, on `renameBlocks` (`Total.renameBlocks_get`, `Total.toStraightF_specN`).

* `chase_back`: what `+chase` lands on carries the annotation back to the jump it started from (a bypassed block
  is an empty hop: its edge condition is the annotation itself).
* `splitReg_ren`, `noWrite_ren`, `nwb_ren`, `cellOut_ren`: a renaming of registers keeps the parts of the annotation
  that speak of the ops of one body.

The annotation of the state in front of `+to-straight` is not here: it is carried backwards through the member finish
and the walk (`celMember`, `CelLazy.lean`, and `celMono`, `CelMono.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

section CelCarry
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-! ## `+chase`, backward -/

open Lean.Order in
/-- **A property of the target of a chase holds of the jump it started
from**, if every bypassed block passes it back from its hop. -/
theorem chase_back (bs : Map Blob) (br : Bool) (Q : Nat → Prop)
    (h : ∀ k b t, HoonMap.get bs k = some b → bypassable br b = true → b.fin = Termin.hop t → Q t.there → Q k) :
    ∀ j j', chase bs br j = some j' → Q j'.there → Q j.there := by
  refine chase.fixpoint_induct bs br (fun f => ∀ j j', f j = some j' → Q j'.there → Q j.there) ?_ ?_
  · exact admissible_pi_apply _ (fun j => admissible_pi _ (fun j' => Option.admissible_eq_some _ j'))
  · intro f ih j j' hf hj
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨b, hb, hf⟩ := hf
    split at hf
    · rename_i t ht
      split at hf
      · rename_i hby
        split at hf
        · exact h _ _ _ hb hby ht (ih t j' hf hj)
        · cases hf
      · cases hf; exact hj
    · cases hf; exact hj

/-- The jumps of a chased end are chased jumps of the end, renamed. -/
theorem chaseFin_jmps {bs : Map Blob} {f : Nat → Nat} {fin fin' : Termin} (hc : chaseFin bs f fin = some fin') :
    ∀ j'' ∈ getJmps fin', ∃ j ∈ getJmps fin, ∃ br j', chase bs br j = some j' ∧ j'' = renJmp f j' := by
  intro j'' hm
  cases fin with
  | clq s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | eqq l q z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | brn s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | brz s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', ht, rfl⟩ := hc
    simp only [getJmps, List.mem_singleton] at hm
    subst hm
    exact ⟨t, by simp [getJmps], _, t', ht, rfl⟩
  | lti _ _ _ _ => simp [chaseFin] at hc
  | bom x =>
    cases x with
    | none => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨_, _, rfl⟩ := hc; simp [getJmps] at hm
  | jmp a v => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | jmf a v n => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | jsp a s => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | jsf a s n => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | don s => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | dox v n =>
    cases v with
    | nil => simp [chaseFin] at hc
    | cons r v => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm

theorem splitReg_ren (f : Nat → Nat) (p : Pole) : splitReg (renPole f p) = (splitReg p).map f := by
  cases p <;> rfl

/-! ## Renaming a block -/

theorem noWrite_ren {f : Nat → Nat} {body : List Pole} {s l : Nat}
    (hw : ∀ q, body[l]? = some q → aliasDst q ≠ some s)
    (hf : ∀ q ∈ body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    ∀ q, (body.map (renPole f))[l]? = some q → aliasDst q ≠ some (f s) := by
  intro q' hq
  rw [List.getElem?_map] at hq
  obtain ⟨q, hq0, rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [aliasDst_ren]
  intro e
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.mp e
  exact hw q hq0 (by rw [hx, hf q (List.mem_of_getElem? hq0) x hx ex])

theorem nwb_ren {f : Nat → Nat} {body : List Pole} {i s : Nat} (hw : NoWriteBefore body i s)
    (hf : ∀ q ∈ body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    NoWriteBefore (body.map (renPole f)) i (f s) :=
  fun l hl => noWrite_ren (hw l hl) hf

theorem cellOut_ren {K : Nat → Nat → Prop} {f : Nat → Nat} {k : Nat} {b : Blob} {fin : Termin} {s : Nat}
    (h : CellOut K k b s) (hf : ∀ q ∈ b.body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    CellOut (fun l s' => ∃ s0, K l s0 ∧ f s0 = s') k ⟨b.par.map f, b.body.map (renPole f), fin⟩ (f s) := by
  rcases h with ⟨h1, h2⟩ | ⟨j, hj, hc, hw⟩
  · refine Or.inl ⟨⟨s, h1, rfl⟩, ?_⟩
    show NoWriteBefore (b.body.map (renPole f)) (b.body.map (renPole f)).length (f s)
    rw [List.length_map]; exact nwb_ren h2 hf
  · refine Or.inr ⟨j, by simpa using hj, by show (b.body.map (renPole f))[j]? = _; rw [List.getElem?_map, hc]; rfl,
      fun l h1 h2 => noWrite_ren (hw l h1 (by simpa using h2)) hf⟩

/-! ## The start block -/

theorem get_start {bl : Map Blob} {o : Nat} {start : Blob} {k : Nat} {b : Blob}
    (hb : HoonMap.get (HoonMap.put (HoonMap.del bl o) 0 start) k = some b) :
    (k = 0 ∧ b = start) ∨ HoonMap.get bl k = some b := by
  rw [HoonMap.get_put] at hb
  split at hb
  · rename_i e; cases hb; exact Or.inl ⟨e, rfl⟩
  · rw [HoonMap.get_del] at hb
    split at hb
    · cases hb
    · exact Or.inr hb

end CelCarry

end Opt
end SkaModel
end Formalization
