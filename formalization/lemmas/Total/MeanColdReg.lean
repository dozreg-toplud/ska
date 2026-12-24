import lemmas.Total.SoftColdReg
import lemmas.Total.GFlag

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cold blocks of a deferred `%mean` as a region (track TOT, run twenty-five, task 1)

The cold path of `softEmitMean` (Hoon 5411 to 5431): the block `fail0` (the ops `kon` of `+soft-cons`, then the
push of the trap `%hdp %mean`, then the hop to the join block with the trap as its argument) and, in front of it,
the blocks of the walks of `+soft-cons` (`softWalksM`).  `meanCold_reg`: they are a `Reg` (`Reg.lean`) from the
state behind the join block; the one jump that leaves the region goes from `fail0` to the join block.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

theorem hop_args_regs' {args : List (Option Nat)} {t r : Nat} (h : r ∈ finRegs (Termin.hop ⟨args, t⟩)) :
    some r ∈ args := by
  have h : r ∈ args.filterMap id := h
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 h
  have e : a = some r := e
  rw [← e]
  exact ha

set_option maxHeartbeats 3200000 in
/-- **The cold blocks of a deferred `%mean`** (see the head of the file). -/
theorem meanCold_reg {B N M : Nat} {gj gf gW : Comp.Gen TM} {Sx Sa : Nat → Prop} {wal : List SoftWalk}
    {kon : List Pole} {rub fail : Nat} {body : Noun}
    (hlab : Lab gj) (hbj : gj.bo = N + 1) (hdj : gj.drop = false) (hrj : M < gj.re) (hB : B ≤ M)
    (hpJ : ∀ b2, HoonMap.get gj.blocks N = some b2 → b2.par.length = 1)
    (hf0 : (emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], N⟩⟩ : CM TM Nat) gj =
      some (N + 1, gf))
    (hw : (softWalksM wal (N + 1) : CM TM Nat) gf = some (fail, gW))
    (hwal : ∀ w ∈ wal, w.1 < M ∧ w.2.2.2 < M ∧ B ≤ w.2.2.2 ∧ needHasNone w.2.1 = true ∧ Sx w.1 ∧ Sa w.1)
    (hwnd : (wal.map (·.2.2.2)).Nodup) (hknd : (kon.filterMap aliasDst).Nodup)
    (hkd : ∀ d ∈ kon.filterMap aliasDst, B ≤ d ∧ d < M)
    (hkw : ∀ w ∈ wal, w.2.2.2 ∉ kon.filterMap aliasDst)
    (hkr : ∀ p ∈ kon, ∀ x ∈ poleRegs p, x < M)
    (hK : KonOK (fun r => Sx r ∨ ∃ w ∈ wal, r = w.2.2.2) kon)
    (hrub : Sx rub ∨ (∃ w ∈ wal, rub = w.2.2.2) ∨ rub ∈ kon.filterMap aliasDst) (hrublt : rub < M) :
    fail + 1 = gW.bo ∧ N + 1 ≤ fail ∧ (∀ b, HoonMap.get gW.blocks fail = some b → b.par = []) ∧
    HoonMap.get gW.blocks (N + 1) =
      some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], N⟩⟩ ∧
    ∃ lo, Reg B (N + 1) gj gW lo (fun t => N ≤ t) (fun _ r => Sx r) (fun r => Sa r ∨ r = rub)
        (fun r => (B ≤ r ∧ r < M) ∨ (gj.re ≤ r ∧ r < gW.re)) ∧
      (∀ x b j, N + 1 ≤ x → HoonMap.get gW.blocks x = some b → j ∈ getJmps b.fin → j.there = N → x = N + 1) ∧
      (∀ x b j r, N + 2 ≤ x → HoonMap.get gW.blocks x = some b → j ∈ getJmps b.fin → some r ∈ j.args →
        Sa r ∨ (B ≤ r ∧ ∃ y b', N + 2 ≤ y ∧ HoonMap.get gW.blocks y = some b' ∧
          r ∈ b'.body.filterMap aliasDst)) := by
  have hdsts : (kon ++ [Pole.hdp Tag.mean rub body]).filterMap aliasDst = kon.filterMap aliasDst :=
    defs_snoc_none rfl
  have KK : KonOK (fun r => Sx r ∨ ∃ w ∈ wal, r = w.2.2.2) (kon ++ [Pole.hdp Tag.mean rub body]) := by
    refine KonOK.append hK ⟨fun r hr => ?_, trivial⟩
    have hr : r ∈ [rub] := hr
    rw [List.mem_singleton.1 hr]
    rcases hrub with c | c | c
    · exact Or.inl (Or.inl c)
    · exact Or.inl (Or.inr c)
    · exact Or.inr c
  -- the block `fail0`
  obtain ⟨_, ebf, erf, ecf, edf, hgf, Rf⟩ := reg_emit (B := B) (lo0 := N + 1) (fun _ => N + 1) (T := fun t => t = N)
    (Src := fun _ r => Sx r ∨ ∃ w ∈ wal, r = w.2.2.2) (ASrc := fun r => r = rub)
    (Dfs := fun r => r ∈ kon.filterMap aliasDst) hf0 hdj hlab
    (fun j hj => by
      have := hop_jmp hj
      subst this
      exact ⟨by rw [hbj]; exact Nat.lt_succ_self _, rfl⟩)
    (Nat.le_refl _)
    (fun i r hr => by
      rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨hi, hf⟩
      · rcases KK.read hop hrr with c | c
        · exact Or.inr (Or.inr c)
        · exact Or.inr (Or.inl c)
      · have e := List.mem_singleton.1 (hop_args_regs' hf)
        have e : r = rub := Option.some.inj e
        rcases hrub with c | c | c
        · exact Or.inr (Or.inr (Or.inl (by rw [e]; exact c)))
        · exact Or.inr (Or.inr (Or.inr (by rw [e]; exact c)))
        · right; left
          rw [hi]
          show r ∈ ((kon ++ [Pole.hdp Tag.mean rub body]).take (kon ++ [Pole.hdp Tag.mean rub body]).length).filterMap
            aliasDst
          rw [List.take_length, hdsts, e]
          exact c)
    (fun r hr => by
      have hr : r ∈ ([] : List Nat) ++ (kon ++ [Pole.hdp Tag.mean rub body]).filterMap aliasDst := hr
      rw [List.nil_append, hdsts] at hr
      exact hr)
    (by
      show (([] : List Nat) ++ (kon ++ [Pole.hdp Tag.mean rub body]).filterMap aliasDst).Nodup
      rw [List.nil_append, hdsts]
      exact hknd)
    (fun r hr => by cases hr)
    (fun j hj r hr => by
      have := hop_jmp hj
      subst this
      exact Or.inl (Option.some.inj (List.mem_singleton.1 hr)))
    (fun j hj b2 hb2 => by
      have := hop_jmp hj
      subst this
      exact (hpJ b2 hb2).symm)
    (fun h => by simp [twoWay] at h)
    (fun r hr => by
      rcases List.mem_append.1 hr with c | c
      · cases c
      · rcases List.mem_append.1 c with c | c
        · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 c
          rcases List.mem_append.1 hp with d | d
          · have := hkr p d r hx
            omega
          · rw [List.mem_singleton.1 d] at hx
            have hx : r ∈ [rub] := hx
            rw [List.mem_singleton.1 hx]
            omega
        · have e := List.mem_singleton.1 (hop_args_regs' c)
          have e : r = rub := Option.some.inj e
          omega)
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
  have hbf : gf.bo = N + 2 := by rw [ebf, hbj]
  have hdf : gf.drop = false := by rw [edf]; exact hdj
  have hgf' : HoonMap.get gf.blocks (N + 1) =
      some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], N⟩⟩ := by
    rw [← hbj]; exact hgf
  -- the walks
  obtain ⟨e3, p3, lo3, R3, d3⟩ := softWalks_reg B (N + 1) wal (N + 1) gf fail gW hw hdf Rf.lab (by omega)
    (Nat.le_refl _)
    (fun w hw' => by
      obtain ⟨a, b, c, _⟩ := hwal w hw'
      rw [erf]
      exact ⟨by omega, by omega, c⟩) hwnd
    (fun b2 hb2 => by
      rw [hgf'] at hb2
      cases hb2
      rfl)
  have h3re := R3.re
  have h3bo := R3.bo
  have RA := Reg.app (T := fun t => N ≤ t) (S := fun _ r => Sx r) (A := fun r => Sa r ∨ r = rub)
    (D := fun r => (B ≤ r ∧ r < M) ∨ (gj.re ≤ r ∧ r < gW.re)) Rf R3
    (fun t ht => by have ht : t = N := ht; omega) (fun t ht => by have ht : N + 1 ≤ t := ht; omega)
    (fun x b j hx hb hj y hy hy' hlt' => by
      have h1 : N + 1 ≤ j.there := (R3.jmp x b j hx hb hj).2.1
      omega)
    (fun x r hx hx' hs => by
      rcases hs with c | ⟨w, hw', c⟩
      · exact Or.inl c
      · obtain ⟨y, b', hy, hb', hd, hlo⟩ := d3 w hw' (hwal w hw').2.2.2.1
        exact Or.inr ⟨y, b', hy, by rw [hlo]; omega, hb', by rw [c]; exact hd⟩)
    (fun x r hx hs => by
      obtain ⟨w, hw', c⟩ := hs
      rw [c]
      exact (hwal w hw').2.2.2.2.1)
    (fun r hr => Or.inl (Or.inr hr))
    (fun r hr => by
      obtain ⟨w, hw', c⟩ := hr
      rw [c]
      exact Or.inl (hwal w hw').2.2.2.2.2)
    (fun r hr => Or.inl (hkd r hr))
    (fun r hr => by
      rcases hr with ⟨w, hw', c⟩ | h2
      · have := hwal w hw'
        exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, h2.2⟩)
    (fun r h1 h2 => by
      have h1 : r ∈ kon.filterMap aliasDst := h1
      have := hkd r h1
      rcases h2 with ⟨w, hw', c⟩ | h2
      · exact hkw w hw' (by rw [← c]; exact h1)
      · omega)
  refine ⟨e3, by omega, p3, ?_, _, RA, fun x b j hx hb hj hjN => ?_, fun x b j r hx hb hj hr => ?_⟩
  · rw [R3.keep (N + 1) (by omega)]
    exact hgf'
  · refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) hx
    have h1 : N + 1 ≤ j.there := (R3.jmp x b j (by omega) hb hj).2.1
    omega
  · rcases R3.arg x b j r (by omega) hb hj hr with ⟨w, hw', c⟩ | ⟨hB', y, b', hy, hb', hd⟩
    · rw [c]
      exact Or.inl (hwal w hw').2.2.2.2.2
    · exact Or.inr ⟨hB', y, b', by omega, hb', hd⟩

#print axioms meanCold_reg

end Formalization.SkaModel.Total
