import lemmas.RunS.RunMono
import lemmas.RunS.RunMonoC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# (M), (G), (K) across `+mono-try-call`: the writer of the mono blocks (track RN1, run 46, 2026-12-23)

`mono_loop_monoC`: `monoTryLoop fail ned r o` from a state with (M), where the blocks at `o` (the optimistic call
block) and at `fail` (the pessimistic one) are guarded and `r` is no proxy, hands back a state with (M); the
block it returns is guarded (it is `o`, a `[%mov r rn]` block, or the test `%clq`, whose body is empty), and
(K) holds across it.  The side conditions are those of `mono_loop` (`RunMono.lean`) and the two `CelLab`.

This is the kit of `lemmas/RunS/RunMonoC.lean` at its one site that writes a block which is not guarded
(`MonoC.emitTry`), by the induction of `mono_loop_shape`.
-/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A register at or above `re-gen` of a well formed state is no proxy. -/
theorem StOK.cond_none_ge {s : GenSf TM} (h : StOK s) {r : Nat} (hr : s.g.re ≤ r) :
    HoonMap.get s.g.cond r = none := by
  cases hg : HoonMap.get s.g.cond r with
  | none => rfl
  | some e => have := (h.cond r e hg).1; omega

/-- **(M), (G) of the block handed back, and (K), across `+mono-try-call`.** -/
theorem mono_loop_monoC (fail : Nat) : ∀ (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat),
    liftS (monoTryLoop fail ned r o) s = some (o', s') → StOK s →
    (HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none) → r < s.g.re →
    (∀ k ∈ flattenNeed ned, k < s.g.re) → (∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) →
    o < s.g.bo → fail < s.g.bo → HoonMap.get s.g.cond r = none → CelLab s o → CelLab s fail → MonoC s →
    MonoC s' ∧ CelLab s' o' ∧ CelKeep s s'
  | Need.none, r, o, s, s', o', hrun, _, _, _, _, _, _, _, _, hco, _, hM => by
    have h' : some (o, s) = some (o', s') := hrun
    cases h'
    exact ⟨hM, hco, CelKeep.refl s⟩
  | Need.lax _ _ _ _, r, o, s, s', o', hrun, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [monoTryLoop, liftS, crashM] at hrun
  | Need.this rn, r, o, s, s', o', hrun, hok, _, _, _, _, ho, _, _, hco, _, hM => by
    by_cases hrn : r = rn
    · simp [monoTryLoop, hrn, liftS, crashM] at hrun
    · have hrun' : liftS (emit ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩) s = some (o', s') := by
        simpa [monoTryLoop, hrn] using hrun
      cases (emit_eq s _ hok.nodrop).symm.trans hrun'
      exact ⟨hM.emitS_noSplit (by simp [splitOf])
          (fun t ht => by simp only [finTargets, jmp0, List.mem_singleton] at ht; subst ht; exact hco),
        CelLab.emitS_noSplit s (by simp [splitOf]), CelKeep.emitS s _⟩
  | Need.pair h t, r, o, s, s', o', hrun, hok, hsn, hr, hreg, hcn, ho, hfl, hcr, hco, hcf, hM => by
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (re_eq s).symm.trans h1
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (re_eq (reS s)).symm.trans h2
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    have eB : (reS (reS s)).g.re = s.g.re + 2 := rfl
    have eBo : (reS (reS s)).g.bo = s.g.bo := rfl
    have eRh : (reS s).g.re = s.g.re + 1 := rfl
    rw [eRh] at hlh hrun
    have hrh : ∀ k ∈ flattenNeed h, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    have hrt : ∀ k ∈ flattenNeed t, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    have aT1 : (reS (reS s)).g.re > s.g.re := by rw [eB]; omega
    have aT2 : ∀ k ∈ flattenNeed t, k < (reS (reS s)).g.re := fun k hk => by rw [eB]; have := hrt k hk; omega
    have aT3 : ∀ k ∈ flattenNeed t, HoonMap.get (reS (reS s)).g.cond k = none :=
      fun k hk => hcn k (by simp [flattenNeed, hk])
    obtain ⟨⟨Xt, _⟩, Dt, _⟩ := mono_loopU fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      aT1 aT2 aT3 ho hfl
    obtain ⟨MT, CT, KT⟩ := mono_loop_monoC fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      aT1 aT2 aT3 ho hfl (hok.cond_none_ge (Nat.le_refl _)) (hco.same rfl) (hcf.same rfl) (hM.same rfl rfl)
    have hreT : s.g.re + 2 ≤ sT.g.re := Xt.re_le
    have hboT : s.g.bo ≤ sT.g.bo := Xt.bo_le
    have hcT : sT.g.cond = s.g.cond := Xt.cond
    have hot : ot < sT.g.bo := by
      rcases Dt with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    have hsot : HoonMap.get sT.soft ot = none := by
      rw [Xt.soft]
      rcases Dt with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsn.1
      · exact soft_none_of_ge hok h'
    have hsfT : HoonMap.get sT.soft fail = none := by rw [Xt.soft]; exact hsn.2
    have hcfT : CelLab sT fail := KT fail hfl (hcf.same rfl)
    have aH1 : s.g.re + 1 < sT.g.re := by omega
    have aH2 : ∀ k ∈ flattenNeed h, k < sT.g.re := fun k hk => by have := hrh k hk; omega
    have aH3 : ∀ k ∈ flattenNeed h, HoonMap.get sT.g.cond k = none :=
      fun k hk => by rw [hcT]; exact hcn k (by simp [flattenNeed, hk])
    have hflT : fail < sT.g.bo := by omega
    obtain ⟨⟨Xh, _⟩, Dh, _⟩ := mono_loopU fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ aH1 aH2 aH3 hot hflT
    obtain ⟨MH, CH, KH⟩ := mono_loop_monoC fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ aH1 aH2 aH3
      hot hflT (by rw [hcT]; exact hok.cond_none_ge (Nat.le_succ _)) CT hcfT MT
    have hreH : sT.g.re ≤ sH.g.re := Xh.re_le
    have hboH : sT.g.bo ≤ sH.g.bo := Xh.bo_le
    have hoh : oh < sH.g.bo := by
      rcases Dh with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    have hsoh : HoonMap.get sH.soft oh = none := by
      rw [Xh.soft]
      rcases Dh with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsot
      · exact soft_none_of_ge Xt.ok h'
    have hcfH : CelLab sH fail := KH fail hflT hcfT
    obtain ⟨os, sO, he, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq sH _ Xh.ok.nodrop).symm.trans he
    have XS := MonoExt.emit' Xh.ok ⟨[], [Pole.hed r (s.g.re + 1), Pole.tal r s.g.re], Termin.hop (jmp0 oh)⟩
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsoh)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega)
    cases (emit_eq _ _ XS.ok.nodrop).symm.trans hrun
    refine ⟨MH.emitTry Xh.ok.lab (monoBodyAt_two r _ _ (by omega) (by omega) (by omega)) (fun q hq => ?_) (by rw [Xh.cond, hcT]; exact hcr) CH hoh
        hcfH (by omega), CelLab.emitS_new _ opsCel_nil,
      (((CelKeep.trans (CelKeep.same rfl : CelKeep s (reS (reS s))) KT (Nat.le_refl _)).trans KH hboT).trans
        (CelKeep.emitS sH _) (by omega)).trans (CelKeep.emitS _ _) (by show s.g.bo ≤ sH.g.bo + 1; omega)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl <;> simp [Opt.aliasDst] <;> omega
  | Need.both rn h t, r, o, s, s', o', hrun, hok, hsn, hr, hreg, hcn, ho, hfl, hcr, hco, hcf, hM => by
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (re_eq s).symm.trans h1
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (re_eq (reS s)).symm.trans h2
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    have eB : (reS (reS s)).g.re = s.g.re + 2 := rfl
    have eBo : (reS (reS s)).g.bo = s.g.bo := rfl
    have eRh : (reS s).g.re = s.g.re + 1 := rfl
    rw [eRh] at hlh hrun
    have hrnlt : rn < s.g.re := hreg rn (by simp [flattenNeed])
    have hrh : ∀ k ∈ flattenNeed h, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    have hrt : ∀ k ∈ flattenNeed t, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    have aT1 : (reS (reS s)).g.re > s.g.re := by rw [eB]; omega
    have aT2 : ∀ k ∈ flattenNeed t, k < (reS (reS s)).g.re := fun k hk => by rw [eB]; have := hrt k hk; omega
    have aT3 : ∀ k ∈ flattenNeed t, HoonMap.get (reS (reS s)).g.cond k = none :=
      fun k hk => hcn k (by simp [flattenNeed, hk])
    obtain ⟨⟨Xt, _⟩, Dt, _⟩ := mono_loopU fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      aT1 aT2 aT3 ho hfl
    obtain ⟨MT, CT, KT⟩ := mono_loop_monoC fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      aT1 aT2 aT3 ho hfl (hok.cond_none_ge (Nat.le_refl _)) (hco.same rfl) (hcf.same rfl) (hM.same rfl rfl)
    have hreT : s.g.re + 2 ≤ sT.g.re := Xt.re_le
    have hboT : s.g.bo ≤ sT.g.bo := Xt.bo_le
    have hcT : sT.g.cond = s.g.cond := Xt.cond
    have hot : ot < sT.g.bo := by
      rcases Dt with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    have hsot : HoonMap.get sT.soft ot = none := by
      rw [Xt.soft]
      rcases Dt with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsn.1
      · exact soft_none_of_ge hok h'
    have hsfT : HoonMap.get sT.soft fail = none := by rw [Xt.soft]; exact hsn.2
    have hcfT : CelLab sT fail := KT fail hfl (hcf.same rfl)
    have aH1 : s.g.re + 1 < sT.g.re := by omega
    have aH2 : ∀ k ∈ flattenNeed h, k < sT.g.re := fun k hk => by have := hrh k hk; omega
    have aH3 : ∀ k ∈ flattenNeed h, HoonMap.get sT.g.cond k = none :=
      fun k hk => by rw [hcT]; exact hcn k (by simp [flattenNeed, hk])
    have hflT : fail < sT.g.bo := by omega
    obtain ⟨⟨Xh, _⟩, Dh, _⟩ := mono_loopU fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ aH1 aH2 aH3 hot hflT
    obtain ⟨MH, CH, KH⟩ := mono_loop_monoC fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ aH1 aH2 aH3
      hot hflT (by rw [hcT]; exact hok.cond_none_ge (Nat.le_succ _)) CT hcfT MT
    have hreH : sT.g.re ≤ sH.g.re := Xh.re_le
    have hboH : sT.g.bo ≤ sH.g.bo := Xh.bo_le
    have hoh : oh < sH.g.bo := by
      rcases Dh with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    by_cases hrn : r = rn
    · simp [hrn, liftS, crashM] at hrun
    rw [if_neg hrn] at hrun
    have hsoh : HoonMap.get sH.soft oh = none := by
      rw [Xh.soft]
      rcases Dh with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsot
      · exact soft_none_of_ge Xt.ok h'
    have hcfH : CelLab sH fail := KH fail hflT hcfT
    obtain ⟨os, sO, he, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq sH _ Xh.ok.nodrop).symm.trans he
    have XS := MonoExt.emit' Xh.ok
      ⟨[], [Pole.hed r (s.g.re + 1), Pole.tal r s.g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsoh)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega)
    cases (emit_eq _ _ XS.ok.nodrop).symm.trans hrun
    refine ⟨MH.emitTry Xh.ok.lab (monoBodyAt_three r _ _ rn (by omega) (by omega) (by omega) (fun e => hrn e.symm)) (fun q hq => ?_) (by rw [Xh.cond, hcT]; exact hcr) CH
        hoh hcfH (by omega), CelLab.emitS_new _ opsCel_nil,
      (((CelKeep.trans (CelKeep.same rfl : CelKeep s (reS (reS s))) KT (Nat.le_refl _)).trans KH hboT).trans
        (CelKeep.emitS sH _) (by omega)).trans (CelKeep.emitS _ _) (by show s.g.bo ≤ sH.g.bo + 1; omega)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [Opt.aliasDst] <;> omega

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.mono_loop_monoC
