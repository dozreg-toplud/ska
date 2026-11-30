import lemmas.Ska.CompStraight
import lemmas.Ska.Contract

/-!
# Entering the function that `+to-straight` makes

`toStraight_entry`: if the model of `+to-straight` returns `c'` for the
blocks `blocks`, the input need `ned` and the entry `o`, and the blocks go
down (`Down`), then entering `c'` with the arguments that `split` takes out
of a subject `s` does what block `o` of `blocks` does from registers that
hold `s` as `ned` asks.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## The fold over the blocks -/

section Fold
variable [HoonMapKeys Map] {bs : Map Blob} {ren : Nat → Nat}

/-- What the fold has done for the keys `done`. -/
def FoldInv (bs : Map Blob) (ren : Nat → Nat) (done : List Nat) (m : Map Blob) : Prop :=
  (∀ k ∈ done, ∀ b, HoonMap.get bs k = some b → ∃ kb, keepBlock bs ren k b = some kb ∧ HoonMap.get m k = kb) ∧
    ∀ k, k ∉ done → HoonMap.get m k = Option.none

theorem renameFold_none (ks : List Nat) :
    ks.foldl (fun acc k => acc.bind fun new =>
      (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
        match kb with
        | Option.none => new
        | some b1 => HoonMap.put new k b1) (Option.none : Option (Map Blob)) = Option.none := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simpa using ih

theorem renameFold_spec : ∀ (ks done : List Nat) (m new : Map Blob), FoldInv bs ren done m →
    ks.foldl (fun acc k => acc.bind fun new =>
      (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
        match kb with
        | Option.none => new
        | some b1 => HoonMap.put new k b1) (some m) = some new → FoldInv bs ren (done ++ ks) new
  | [], done, m, new, hi, h => by simp at h; subst h; simpa using hi
  | x :: ks, done, m, new, hi, h => by
    simp only [List.foldl_cons, Option.bind_some] at h
    cases hb : HoonMap.get bs x with
    | none => rw [hb] at h; simp only [Option.bind_none] at h; rw [renameFold_none] at h; cases h
    | some b =>
      rw [hb] at h
      cases hk : keepBlock bs ren x b with
      | none => rw [Option.bind_some, hk] at h; simp only [Option.map_none] at h; rw [renameFold_none] at h; cases h
      | some kb =>
        rw [Option.bind_some, hk, Option.map_some] at h
        have := renameFold_spec ks (done ++ [x]) _ new ?_ h
        · simpa using this
        refine ⟨fun k hkd b' hb' => ?_, fun k hkd => ?_⟩
        · by_cases e : k = x
          · subst e
            rw [hb] at hb'; cases hb'
            refine ⟨kb, hk, ?_⟩
            cases kb with
            | none =>
              by_cases hd : k ∈ done
              · obtain ⟨kb', hk', hm⟩ := hi.1 k hd b hb
                rw [hk] at hk'; cases hk'; exact hm
              · exact hi.2 k hd
            | some b1 => simp [HoonMap.get_put]
          · have hkd' : k ∈ done := by simpa [e] using hkd
            obtain ⟨kb', hk', hm⟩ := hi.1 k hkd' b' hb'
            refine ⟨kb', hk', ?_⟩
            cases kb with
            | none => exact hm
            | some b1 => simp [HoonMap.get_put, e, hm]
        · have e : k ≠ x := fun e => hkd (by simp [e])
          have hkd' : k ∉ done := fun h' => hkd (by simp [h'])
          cases kb with
          | none => exact hi.2 k hkd'
          | some b1 => simp [HoonMap.get_put, e, hi.2 k hkd']

theorem renameBlocks_spec {new : Map Blob} (h : renameBlocks bs ren = some new) :
    ∀ k b, HoonMap.get bs k = some b → ∃ kb, keepBlock bs ren k b = some kb ∧ HoonMap.get new k = kb := by
  have := renameFold_spec (bs := bs) (ren := ren) (HoonMapKeys.keys bs) [] HoonMap.empty new
    ⟨fun k hk => by simp at hk, fun k _ => HoonMap.get_empty k⟩ h
  intro k b hb
  exact this.1 k (by simpa using (HoonMapKeys.mem_keys bs k).mpr (by simp [hb])) b hb

end Fold

/-! ## Runs of registers -/

theorem isRun_iff : ∀ (ins : List Nat) (r0 i : Nat), isRun ins r0 i = true ↔ ins = List.range' (r0 + i) ins.length
  | [], _, _ => by simp [isRun]
  | r :: rs, r0, i => by
    simp only [isRun, Bool.and_eq_true, beq_iff_eq, List.length_cons, List.range'_succ, List.cons.injEq,
      isRun_iff rs r0 (i + 1)]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [h]; simp [Nat.add_assoc]⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [h]; simp [Nat.add_assoc]⟩

theorem renReg_inj (r0 n : Nat) : Inj (renReg r0 n) := by
  intro a b h
  simp only [renReg] at h
  repeat' split at h
  all_goals omega

theorem get_regsFrom : ∀ (vs : List Noun) (k : Nat) (m : Map (Option Noun)) (x : Nat),
    HoonMap.get (regsFrom k vs m) x =
      if k ≤ x ∧ x < k + vs.length then vs[x - k]?.map some else HoonMap.get m x
  | [], k, m, x => by simp only [regsFrom, List.length_nil, Nat.add_zero]; rw [if_neg (by omega)]
  | v :: vs, k, m, x => by
    simp only [regsFrom, get_regsFrom vs (k + 1), HoonMap.get_put, List.length_cons]
    by_cases e : x = k
    · subst e; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), Nat.sub_self]; rfl
    · by_cases h1 : k + 1 ≤ x ∧ x < k + 1 + vs.length
      · rw [if_pos h1, if_pos (by omega)]
        have : x - k = (x - (k + 1)) + 1 := by omega
        rw [this]; simp
      · rw [if_neg h1, if_neg e, if_neg (by omega)]

/-- The registers of the entry, renamed back: argument `i` in `r0 + i`. -/
theorem renRel_entry (r0 : Nat) (args : List Noun) :
    RenRel (renReg r0 args.length) (regsFrom r0 args (HoonMap.empty : Map (Option Noun))) (regsOf args) := by
  intro r
  simp only [regsOf, get_regsFrom, HoonMap.get_empty, renReg]
  by_cases h1 : r < r0
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : r < r0 + args.length
    · rw [if_pos h2, if_pos (by omega), if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]

/-- Registers that hold the arguments that `split` takes out of `s` hold
`s` as the need asks, when the need's registers are a run. -/
theorem holds_of_split : ∀ (ned : Need) (k : Nat) (s : Noun) (a : List Noun) (R : Map (Option Noun)),
    flattenNeed ned = List.range' k (flattenNeed ned).length →
    SkaModel.split (needToOrd ned) s = some a →
    a.length = (flattenNeed ned).length ∧
      ((∀ i, i < a.length → SkaModel.read (k + i) R = a[i]?) → HoldsN ned R s)
  | Need.none, k, s, a, R, _, h => by
    simp [needToOrd, SkaModel.split] at h; subst h; simp [flattenNeed, HoldsN]
  | Need.this r, k, s, a, R, hf, h => by
    simp [needToOrd, SkaModel.split] at h; subst h
    simp only [flattenNeed, List.length_singleton, List.range'_one, List.cons.injEq, and_true] at hf
    subst hf
    refine ⟨rfl, fun hr => ?_⟩
    have := hr 0 (by simp); simpa [HoldsN] using this
  | Need.pair p q, k, s, a, R, hf, h => by
    cases s with
    | atom _ => simp [needToOrd, SkaModel.split] at h
    | cell u v =>
      simp only [needToOrd, SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a1, h1, a2, h2, rfl⟩ := h
      simp only [flattenNeed, List.length_append] at hf ⊢
      rw [← List.range'_append_1] at hf
      obtain ⟨hp, hq⟩ := List.append_inj hf (by simp)
      obtain ⟨l1, hp'⟩ := holds_of_split p k u a1 R hp h1
      obtain ⟨l2, hq'⟩ := holds_of_split q (k + (flattenNeed p).length) v a2 R hq h2
      refine ⟨by simp [l1, l2], fun hr => ⟨hp' fun i hi => ?_, hq' fun i hi => ?_⟩⟩
      · rw [hr i (by first | omega | (simp only [List.length_append, List.length_cons] at *; omega))]; simp [List.getElem?_append_left hi]
      · rw [← l1, Nat.add_assoc, hr _ (by first | omega | (simp only [List.length_append, List.length_cons] at *; omega))]
        simp [List.getElem?_append_right]
  | Need.both r p q, k, s, a, R, hf, h => by
    cases s with
    | atom _ => simp [needToOrd, SkaModel.split] at h
    | cell u v =>
      simp only [needToOrd, SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a1, h1, a2, h2, rfl⟩ := h
      simp only [flattenNeed, List.length_cons, List.length_append, List.range'_succ, List.cons.injEq] at hf ⊢
      obtain ⟨rfl, hf⟩ := hf
      rw [← List.range'_append_1] at hf
      obtain ⟨hp, hq⟩ := List.append_inj hf (by simp)
      obtain ⟨l1, hp'⟩ := holds_of_split p (r + 1) u a1 R hp h1
      obtain ⟨l2, hq'⟩ := holds_of_split q (r + 1 + (flattenNeed p).length) v a2 R hq h2
      refine ⟨by simp [l1, l2], fun hr => ⟨?_, hp' fun i hi => ?_, hq' fun i hi => ?_⟩⟩
      · have := hr 0 (by simp); simpa using this
      · rw [show r + 1 + i = r + (i + 1) by omega, hr (i + 1) (by first | omega | (simp only [List.length_append, List.length_cons] at *; omega))]
        simp [List.getElem?_append_left hi]
      · rw [← l1, show r + 1 + a1.length + i = r + (a1.length + i + 1) by omega, hr _ (by first | omega | (simp only [List.length_append, List.length_cons] at *; omega))]
        simp [List.getElem?_append_right]

/-! ## The entry -/

end Comp
end SkaModel
end Formalization
