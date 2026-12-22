import lemmas.Total.NedPar
import lemmas.Total.SoftConsCold
import lemmas.Total.TermSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The text of `+soft-emit` of a deferred `%mean` behind `+soft-cons` (track TOT, run twenty-five, task 1)

* `mean_open`: `softEmitRest` at the kind 2 (`softEmitMean`, Hoon 5411 to 5431, with `flag`, Hoon 5361) as the
  states it passes: the join block and `fail0` (explicit), the walks (`softWalksM`), `plain` rewritten, the loop of
  the flags (`softFlagLoop`), the head and `last` rewritten, the two copies of the epilogue and the epilogue
  rewritten.  The tests of the text give that `plain` and the epilogue have no parameters and hop, and that the
  last op of the epilogue is the `%hme`.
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

set_option maxHeartbeats 1600000 in
/-- **`softEmitRest` of a deferred `%mean`** (see the head of the file). -/
theorem mean_open {o : Nat} {e : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {hfin : Termin}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 g' : Comp.Gen TM} {epil : Nat} {body : Noun}
    (hk : e.kin = 2) (hd2 : g2.drop = false) (haux : e.aux = some (epil, body))
    (hrest : softEmitRest o e ops tries (jmp0 o) (jmp0 e.plain) hfin wal kon rub g2 = some ((), g')) :
    ∃ (gj gf : Comp.Gen TM) (fail : Nat) (gW : Comp.Gen TM) (pla : Blob) (gP : Comp.Gen TM) (first f : Nat)
        (gL gF : Comp.Gen TM) (epi : Blob),
      gj = { g2 with re := g2.re + 1, bo := g2.bo + 1, blocks := HoonMap.put g2.blocks g2.bo ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩ } ∧
      gf = { gj with bo := g2.bo + 2, blocks := HoonMap.put gj.blocks (g2.bo + 1) ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], g2.bo⟩⟩ } ∧
      (softWalksM wal (g2.bo + 1) : CM TM Nat) gf = some (fail, gW) ∧
      HoonMap.get gW.blocks e.plain = some pla ∧ pla.par = [] ∧ (∃ t, pla.fin = Termin.hop ⟨[], t⟩) ∧
      (gW.drop = false → gP = { gW with blocks := HoonMap.put gW.blocks e.plain ⟨[], pla.body, Termin.hop ⟨[Option.none], g2.bo⟩⟩ }) ∧
      softFlagLoop gP.re tries.reverse (List.range' (gP.re + 1) tries.length).reverse o
          { gP with re := gP.re + 1 + tries.length } = some ((first, f), gL) ∧
      (gL.drop = false → gF = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks e.head (Blob.mk [] (ops ++ [Pole.imm (A 0) gP.re]) (Termin.hop (jmp0 first)))) e.last (Blob.mk [] [] (Termin.brz f (jmp0 e.plain) (jmp0 fail))) }) ∧
      HoonMap.get gF.blocks epil = some epi ∧ epi.par = [] ∧ (∃ t, epi.fin = Termin.hop t) ∧
      (∃ pre a v ff, epi.body = pre ++ [Pole.hme a v ff]) ∧
      (gF.drop = false → g' = { gF with bo := gF.bo + 2, blocks := HoonMap.put (HoonMap.put (HoonMap.put gF.blocks gF.bo ⟨[], epi.body.getLast?.toList, epi.fin⟩) (gF.bo + 1) ⟨[], [Pole.hde Tag.mean g2.re body], epi.fin⟩) epil ⟨[], epi.body.dropLast, Termin.brz f (jmp0 gF.bo) (jmp0 (gF.bo + 1))⟩ }) := by
  unfold softEmitRest at hrest
  rw [if_pos hk] at hrest
  unfold softEmitMean at hrest
  rw [haux] at hrest
  dsimp only at hrest
  obtain ⟨rum, ga, ha, hrest⟩ := bindC_some hrest
  obtain ⟨e1, e2⟩ := reC_at ha
  subst e1; subst e2
  obtain ⟨join, gj, hj, hrest⟩ := bindC_some hrest
  obtain ⟨ej, egj⟩ := emitC_at (g := { g2 with re := g2.re + 1 }) hd2 hj
  subst ej
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  have hdj : gj.drop = false := by rw [egj]; exact hd2
  obtain ⟨ef, egf⟩ := emitC_at hdj hf1
  subst ef
  have ebj : gj.bo = g2.bo + 1 := by rw [egj]
  have ebq : ({ g2 with re := g2.re + 1 } : Comp.Gen TM).bo = g2.bo := rfl
  rw [ebj, ebq] at hrest egf
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  obtain ⟨pla, gq, hq, hrest⟩ := bindC_some hrest
  have hq' : (HoonMap.get gW.blocks e.plain).map (fun b => (b, gW)) = some (pla, gq) := hq
  cases hgp : HoonMap.get gW.blocks e.plain with
  | none => rw [hgp] at hq'; cases hq'
  | some pla0 =>
    rw [hgp] at hq'
    have eq1 := Option.some.inj hq'
    cases eq1
    split at hrest
    · cases hrest
    · rename_i hcP
      have hpP : pla.par = [] := Classical.not_not.1 (fun h => hcP (Or.inl h))
      have hfP : (hopJmp pla.fin).map (·.args) = some [] := Classical.not_not.1 (fun h => hcP (Or.inr h))
      have hfP' : ∃ t, pla.fin = Termin.hop ⟨[], t⟩ := by
        cases hpf : pla.fin with
        | hop t =>
          rw [hpf] at hfP
          have hfP : some t.args = some [] := hfP
          obtain ⟨ta, tt⟩ := t
          have : ta = [] := Option.some.inj hfP
          subst this
          exact ⟨tt, rfl⟩
        | _ => rw [hpf] at hfP; cases hfP
      obtain ⟨uu, gp, hem, hrest⟩ := bindC_some hrest
      obtain ⟨f, gF, hfl, hrest⟩ := bindC_some hrest
      obtain ⟨first, gL, hloop, hgF⟩ := softFlag_static hfl
      obtain ⟨epi, gx, hbe, hrest⟩ := bindC_some hrest
      have hbe' : (HoonMap.get gF.blocks epil).map (fun b => (b, gF)) = some (epi, gx) := hbe
      cases hge : HoonMap.get gF.blocks epil with
      | none => rw [hge] at hbe'; cases hbe'
      | some epi0 =>
        rw [hge] at hbe'
        have eq2 := Option.some.inj hbe'
        cases eq2
        split at hrest
        · cases hrest
        · rename_i hcE
          have hpE : epi.par = [] := Classical.not_not.1 (fun h => hcE (Or.inl h))
          have hfE : ∃ t, epi.fin = Termin.hop t := by
            cases hpf : epi.fin with
            | hop t => exact ⟨t, rfl⟩
            | _ => exact absurd (Or.inr (by rw [hpf]; rfl)) hcE
          split at hrest
          · cases hrest
          · rename_i hcH
            obtain ⟨epa, gy, hea, hrest⟩ := bindC_some hrest
            obtain ⟨epb, gz, heb, hrest⟩ := bindC_some hrest
            refine ⟨gj, gf, fail, gW, pla, gp, first, f, gL, gF, epi, egj, ?_, hw1, hgp, hpP, hfP', ?_, hloop, ?_,
              hge, hpE, hfE, hme_of_last hcH, ?_⟩
            · rw [egf]
            · intro hdW
              exact emirC_at hdW hem
            · exact hgF
            · intro hdF
              obtain ⟨ea, egy⟩ := emitC_at hdF hea
              subst ea
              have hdy : gy.drop = false := by rw [egy]; exact hdF
              obtain ⟨eb, egz⟩ := emitC_at hdy heb
              subst eb
              have hdz : gz.drop = false := by rw [egz]; exact hdy
              have := emirC_at hdz hrest
              rw [this, egz, egy]

#print axioms flat_len
#print axioms softCons_rub
#print axioms mean_open

end Formalization.SkaModel.Total
