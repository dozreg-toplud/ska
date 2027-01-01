import proofs.Total.NedPar
import proofs.Total.SoftConsCold
import proofs.Total.TermSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The text of `+soft-emit` of a deferred `%mean` behind `+soft-cons`

* `mean_open`: `softEmitRest` at the kind 2 (`softEmitMean`, with `flag`) as the
  states it passes: the block `fail0` (explicit), the walks (`softWalksM`), the loop of the flags (`softFlagLoop`),
  the head and `last` rewritten.
* `softCons_rub`: the register `rub` of `+soft-cons` is a part handed on by the cuts, the result of a walk, a
  register that `kon` defines, or the register at the root of the need.
* `flat_len`: two needs of one shape have as many registers.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)

/-- Two needs of one shape have as many registers. -/
theorem flat_len : ∀ (a b : Need), needToOrd a = needToOrd b → (flattenNeed a).length = (flattenNeed b).length
  | Need.none, b, h => by cases b <;> first | rfl | cases h
  | Need.this _, b, h => by cases b <;> first | rfl | cases h
  | Need.pair p q, b, h => by
    cases b with
    | pair p' q' =>
      have h' : NeedOrd.pair (needToOrd p) (needToOrd q) = NeedOrd.pair (needToOrd p') (needToOrd q') := h
      injection h' with h1 h2
      show (flattenNeed p ++ flattenNeed q).length = (flattenNeed p' ++ flattenNeed q').length
      rw [List.length_append, List.length_append, flat_len p p' h1, flat_len q q' h2]
    | none => cases h
    | this _ => cases h
    | both _ _ _ => cases h
    | lax _ _ _ _ => cases h
  | Need.both _ p q, b, h => by
    cases b with
    | both _ p' q' =>
      have h' : NeedOrd.both (needToOrd p) (needToOrd q) = NeedOrd.both (needToOrd p') (needToOrd q') := h
      injection h' with h1 h2
      show (_ :: (flattenNeed p ++ flattenNeed q)).length = (_ :: (flattenNeed p' ++ flattenNeed q')).length
      rw [List.length_cons, List.length_cons, List.length_append, List.length_append, flat_len p p' h1,
        flat_len q q' h2]
    | none => cases h
    | this _ => cases h
    | pair _ _ => cases h
    | lax _ _ _ _ => cases h
  | Need.lax _ _ p q, b, h => by
    cases b with
    | lax _ _ p' q' =>
      have h' : NeedOrd.lax (needToOrd p) (needToOrd q) = NeedOrd.lax (needToOrd p') (needToOrd q') := h
      injection h' with h1 h2
      show (_ :: _ :: (flattenNeed p ++ flattenNeed q)).length = (_ :: _ :: (flattenNeed p' ++ flattenNeed q')).length
      rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_append,
        List.length_append, flat_len p p' h1, flat_len q q' h2]
    | none => cases h
    | this _ => cases h
    | pair _ _ => cases h
    | both _ _ _ => cases h

/-- **The register of `+soft-cons`**: a part handed on by the cuts, the result of a walk, a register that `kon`
defines, or the register at the root of the need (where no part is handed on at the root). -/
theorem softCons_rub (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen TM)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat)
    (hk : softConsM tom ned axe k g = some ((wal, kon, rub), g')) :
    (∃ p ∈ tom, rub = p.2) ∨ (∃ w ∈ wal, rub = w.2.2.2) ∨ rub ∈ kon.filterMap aliasDst ∨
      needRoot ned = some rub := by
  cases hl : tom.lookup axe with
  | some r' =>
    rw [softConsM.eq_def] at hk; simp only [hl] at hk
    have hmem : ∃ p ∈ tom, r' = p.2 := ⟨(axe, r'), lookup_mem_pair hl, rfl⟩
    cases hnn : needHasNone ned with
    | false =>
      simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hk
      have hk' : some ((([] : List SoftWalk), ([] : List Pole), r'), g) = some ((wal, kon, rub), g') := hk
      cases hk'
      exact Or.inl hmem
    | true =>
      simp only [hnn, ↓reduceIte] at hk
      obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
      have hk' := Option.some.inj hk
      cases hk'
      exact Or.inr (Or.inl ⟨_, List.mem_singleton.2 rfl, rfl⟩)
  | none =>
    cases ned with
    | this r =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      exact Or.inr (Or.inr (Or.inr rfl))
    | both r h t =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      exact Or.inr (Or.inr (Or.inr rfl))
    | lax a b c d =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      simp [crashM] at hk
    | none =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
      cases k with
      | void => simp [crashM] at hk
      | mk c d =>
        have hk' := Option.some.inj hk
        cases hk'
        exact Or.inr (Or.inr (Or.inl (List.mem_singleton.2 rfl)))
    | pair h t =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
      obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
      obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
      have hk' := Option.some.inj hk
      cases hk'
      refine Or.inr (Or.inr (Or.inl ?_))
      rw [List.filterMap_append]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- **`softEmitRest` of a deferred `%mean`** (see the head of the file). -/
theorem mean_open {o : Nat} {e : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {hfin : Termin}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 g' : Comp.Gen TM} {body : Noun}
    (hk : e.kin = 2) (hd2 : g2.drop = false) (haux : e.aux = some body)
    (hrest : softEmitRest mine o e ops tries (jmp0 o) (jmp0 e.plain) hfin wal kon rub g2 = some ((), g')) :
    ∃ (gf : Comp.Gen TM) (fail : Nat) (gW : Comp.Gen TM) (first f : Nat) (gL : Comp.Gen TM),
      gf = { g2 with bo := g2.bo + 1, blocks := HoonMap.put g2.blocks g2.bo ⟨[], kon ++ [Pole.htp TraceTag.mean rub body], Termin.hop (jmp0 e.out)⟩ } ∧
      (softWalksM wal g2.bo : CM TM Nat) gf = some (fail, gW) ∧
      softFlagLoop gW.re tries.reverse (List.range' (gW.re + 1) tries.length).reverse o
          { gW with re := gW.re + 1 + tries.length } = some ((first, f), gL) ∧
      (gL.drop = false → g' = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks e.head (Blob.mk [] (ops ++ [Pole.imm (A 0) gW.re]) (Termin.hop (jmp0 first)))) e.last (Blob.mk [] [] (Termin.brz f (jmp0 e.plain) (jmp0 fail))) }) := by
  unfold softEmitRest at hrest
  rw [ite_eq_left hk] at hrest
  unfold softEmitMean at hrest
  rw [haux] at hrest
  dsimp only at hrest
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  obtain ⟨ef, egf⟩ := emitC_at hd2 hf1
  subst ef
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  obtain ⟨f, gF, hfl, hrest⟩ := bindC_some hrest
  obtain ⟨first, gL, hloop, hgF⟩ := softFlag_static hfl
  cases hrest
  exact ⟨gf, fail, gW, first, f, gL, egf, hw1, hloop, hgF⟩

end Formalization.SkaModel.Total
