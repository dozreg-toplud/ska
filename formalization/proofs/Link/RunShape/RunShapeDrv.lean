import proofs.Link.RunShape.Drop
import proofs.Link.RunShape.PureCongr
import proofs.Link.Mono.MeanKonst
import proofs.Total.DrvStatic
import proofs.Total.ColBake

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link.Shape

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The code table -/

theorem codeTab_nomm (code : FinMap Bell (VarEntry FinMap)) : (codeTabOf code).nomm = realOf code := by
  funext b
  show ((code.1 b).map fun e => (e.nomm, e.flags)).map Prod.fst = (code.1 b).map (·.nomm)
  rw [Option.map_map]; rfl

/-- A bell with code has the flags of its entry in the table that the trap of `+run` reads. -/
theorem codeTab_flags {code : FinMap Bell (VarEntry FinMap)}
    {b : Bell} {m : Nomm} (hm : realOf code b = some m) : ∃ p, (codeTabOf code).flags b = some p ∧
      flagsOf code b = some p := by
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm
  have he' : code.1 b = some e := he
  refine ⟨e.flags, ?_, ?_⟩
  · show ((code.1 b).map fun e => (e.nomm, e.flags)).map (·.2) = some e.flags
    rw [he']; rfl
  · show (code.1 b).map (·.flags) = some e.flags
    rw [he']; rfl

/-- **Where the driver's `+mean-konst` returns, the pill's does**, with the same product. -/
theorem konst_ret {lib : Lib} {L : LongB FinMap} (hB : InvB lib L) {T : Drv.Tab} (hc : T.code = realOf L.code) (hg : T.flag = flagX L)
    (b : Bell) (k : Bool) (h : Drv.konS T b = some k) :
    ∃ v, meanKonstC (codeTabOf L.code) b = some v ∧ v.isSome = k := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hv' : PokeF.meanKonstF (realOf L.code) (flagX L) b = some v := by rw [← hc, ← hg]; exact hv
  obtain ⟨m, hm, hm2⟩ := Option.bind_eq_some_iff.mp hv'
  have hcl : ∀ c ∈ callB m, ∃ m', realOf L.code c = some m' := fun c hi =>
    scan_closed hB b m hm c hi
  obtain ⟨r, hr⟩ := efGo_retI (codeTabOf L.code).flags m b.less (scan_wf hB b m hm)
      (scan_a10 hB b m hm) fun c hi => by
    obtain ⟨m', hm'⟩ := hcl c (infoB_sub_callB m c hi)
    obtain ⟨p, hp, -⟩ := codeTab_flags hm'
    exact ⟨p, hp⟩
  have hC : meanKonstC (codeTabOf L.code) b = some (if r.2.1 then known r.1 else Option.none) := by
    unfold meanKonstC efFin
    rw [codeTab_nomm, hm]
    simp only [Option.bind_some, hr, Option.map_some]
  refine ⟨_, hC, ?_⟩
  have h2 := meanKonstC_meanKonstF _ _ _ hC
  have h3 : PokeF.meanKonstF (codeTabOf L.code).nomm (codeTabOf L.code).pure b =
      PokeF.meanKonstF (realOf L.code) (flagX L) b := by
    unfold PokeF.meanKonstF
    rw [codeTab_nomm, hm]
    simp only [Option.bind_some]
    congr 1
    refine efGo_congrB _ _ m b.less fun c hi => ?_
    obtain ⟨m', hm'⟩ := hcl c hi
    obtain ⟨p, hp, hp2⟩ := codeTab_flags hm'
    show ((codeTabOf L.code).pure c).map _ = (flagX L c).map _
    have e1 : (codeTabOf L.code).pure c = some p.1 := by
      have : (codeTabOf L.code).pure c = ((codeTabOf L.code).flags c).map (·.1) := by
        simp only [CodeTab.pure, CodeTab.flags, Option.map_map]; rfl
      rw [this, hp]; rfl
    have e2 : flagX L c = some p.1 := by unfold flagX; rw [hp2]; rfl
    rw [e1, e2]
  rw [h3, hv'] at h2
  exact congrArg Option.isSome (Option.some.inj h2).symm

variable {lib : Lib} {L : LongB FinMap} {m : Nomm} {b : Bell}

theorem mean_total (hI : InvB lib L) (hm : realOf L.code b = some m) :
    ∃ v, meanKonstC (codeTabOf L.code) b = some v :=
  meanKonstC_ret (codeTabOf L.code) b (by rw [codeTab_nomm]; exact hm) (scan_wf hI b m hm)
    (scan_a10 hI b m hm) fun k hk => by
    obtain ⟨m', hm'⟩ := scan_closed hI b m hm k (infoB_sub_callB m k hk)
    obtain ⟨p,hp,-⟩ := codeTab_flags hm'
    exact ⟨p,hp⟩

theorem sound_depth (hI : InvB lib L) (ha : Axis10 m)
    (hc : ∀ x, x ∈ callB m → ∃ n, realOf L.code x = some n) (k : Nat) :
    SndD (realOf L.code) k m := by
  induction k generalizing m with
  | zero => exact ha
  | succ k ih =>
    refine ⟨ha,fun x hx => ?_⟩
    obtain ⟨n,hn⟩ := hc x (infoB_sub_callB m x hx)
    exact ⟨n,hn,ih (scan_a10 hI x n hn) (scan_closed hI x n hn)⟩

theorem drop_ok (hI : InvB lib L) (ha : Axis10 m)
    (hc : ∀ x, x ∈ callB m → ∃ n, realOf L.code x = some n) :
    ShOK (dropEnv (codeTabOf L.code)) m := by
  apply shOK_of
  · apply calledS_of
    · intro x hx
      obtain ⟨n,hn⟩ := hc x hx
      obtain ⟨p,hp,-⟩ := codeTab_flags hn
      obtain ⟨v,hv⟩ := mean_total hI hn
      refine ⟨⟨⟨p.1,?_⟩,⟨v.isSome,?_⟩⟩,scan_less hI x n hn⟩
      · change (codeTabOf L.code).pure x = _
        have he : (codeTabOf L.code).pure x = ((codeTabOf L.code).flags x).map (·.1) := by
          simp only [CodeTab.pure,CodeTab.flags,Option.map_map]; rfl
        rw [he,hp]; rfl
      · exact congrArg (Option.map Option.isSome) hv
    · exact fun _ _ => ⟨.this,rfl,by simp [NormO]⟩
  · change SndD (codeTabOf L.code).nomm 3 m
    rw [codeTab_nomm]
    exact sound_depth hI ha hc _

theorem summary (hI : InvB lib L) (ha : Axis10 m)
    (hc : ∀ x, x ∈ callB m → ∃ n, realOf L.code x = some n) (less : Cape) :
    ∃ l s t, runShape (S := LS) (dropEnv (codeTabOf L.code)) m .done rsSt0 = some (l,s) ∧
      sureOfS l.sure.ned l.sure.lok less = some t := by
  obtain ⟨l,s,hl,hok⟩ := runShape_done (drop_ok hI ha hc)
  obtain ⟨t,ht⟩ := sureOfS_ret _ _ less hok.sure.1 hok.sure.2
  exact ⟨l,s,t,hl,ht⟩

end Formalization.Link.Shape
