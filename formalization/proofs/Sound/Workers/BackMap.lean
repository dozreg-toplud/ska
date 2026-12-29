import proofs.Sound.Workers.ForwardMap
import proofs.Sound.Backward.BwdToneNary
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open RunSpec
variable {l : Masks} {N M K : Needs} {lib : Lib} {τ : Type} {ν : τ → Needs} {st : τ}
  {a b r : Tone} {t tm : Trace} {F : Frame → Frame}
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Lazy
variable {libS : Lib} [LibAt libS] {gul : Noun} {σ : Type}
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
set_option maxHeartbeats 650000

theorem Boundary.back_sim {τ : Type} {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} (h : Boundary l N M code need)
    (hc : CodeOK libT code)
    (hle : ∀ st, Inv st → M ≤ ν st) (hS : OracleSteps Inv ν O) (hB : SkaModel.OracleBwd libT Inv ν O)
    (e : Tone) :
    OracleSimES (Carries libT l N ν) (Stands libT N) (fun s (_ : σ) => Inv s) True e
      gul (pull l (projectFrame l) wrap O) (escH (gul := gul) (σ := σ) code need e) where
  call := by
    intro s q b m vals t ton s' hI hst hA
    obtain ⟨⟨a,q'⟩,hA',eq⟩ := Option.map_eq_some_iff.mp hA
    cases eq
    have hI' := (hS.call s b m _ _ gul a s' hI hA').1
    by_cases hL : LegitCall code need b m vals
    · refine Or.inl ?_
      rw [escH_call_legit hL]
      unfold LegitCall at hL
      obtain ⟨hcb, hl⟩ := hL
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hcb
      -- the answer stands for the answer of the reference on ANY subject with the arguments
      have key : ∀ (z : Noun) (r0 : Tone) (m0 : Nat), SkaModel.Fits b.less z → argsFor N b m z = some vals →
          nommF libT gul code m0 t z nm = some r0 → Carries libT l N ν s' (onTone wrap a) r0 := by
        intro z r0 m0 hz ha hr0
        have hM : Mink libT gul t z b.fol r0 := (mink_ref hc hnm hz gul t r0).2 ⟨m0, hr0⟩
        obtain ⟨rr, hrr, rfl⟩ := mink_app.1 hM
        refine carries_call hst fun tmc htmc => ?_
        obtain ⟨r, hMr, hTR⟩ := hB.call s b m _ _ gul a s' hI hA' z tmc hz (h.argsFor_call (hle s hI) ha)
          ((h.frames (hle s hI)).trace htmc)
        obtain ⟨rr', hrr', rfl⟩ := mink_app.1 hMr
        cases Mink.det hrr hrr'
        exact hTR
      -- the reference returns on a subject with the arguments on which `+mink` returns
      have ret : ∀ (z : Noun), SkaModel.Fits b.less z → argsFor N b m z = some vals →
          ∃ m1 r1, nommF libT gul code m1 t z nm = some r1 := by
        intro z hz ha
        obtain ⟨tm0, htm0⟩ := hst
        obtain ⟨r, hM, -⟩ := hB.call s b m _ _ gul a s' hI hA' z tm0 hz (h.argsFor_call (hle s hI) ha)
          ((h.frames (hle s hI)).trace htm0)
        obtain ⟨rr, hrr, -⟩ := mink_app.1 hM
        obtain ⟨m1, hr1⟩ := (mink_ref hc hnm hz gul t _).1 (mink_app.2 ⟨rr, hrr, rfl⟩)
        exact ⟨m1, _, hr1⟩
      cases m with
      | false =>
        rw [ite_eq_right (by decide)] at hl
        obtain ⟨x, hx, hv⟩ := hl
        obtain ⟨m1, r1, hr1⟩ := ret x hx (argsFor_args h.args (Needs.le_refl _) hv)
        obtain ⟨r0, h0⟩ := refA_of (gul := gul) hnm hx hv hr1
        obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
        rw [hnm] at hb0
        cases hb0
        have e3 : fallL (gul := gul) code need b false vals t = some r0 := h0
        rw [e3]
        exact ⟨r0, q, rfl, key x0 r0 m0 hx0 (argsFor_args h.args (Needs.le_refl _) hv0) hr0, hI'⟩
      | true =>
        rw [ite_eq_left rfl] at hl
        obtain ⟨y, rfl, hy⟩ := hl
        obtain ⟨nd, hnd⟩ := h.mono b nm hnm
        have ha : argsFor N b true y = some [y] := argsFor_subj (Needs.le_refl _) hnd y
        obtain ⟨m1, r1, hr1⟩ := ret y hy ha
        have e3 : fallL (gul := gul) code need b true [y] t = some r1 := refS_eq (gul := gul) hnm hr1
        rw [e3]
        exact ⟨r1, q, rfl, key y r1 m1 hy ha hr1, hI'⟩
    · exact Or.inr ⟨trivial, q, escH_call_esc hL⟩
  nok := by
    intro s q u f ton s' hI hA
    obtain ⟨⟨a,q'⟩,hA',eq⟩ := Option.map_eq_some_iff.mp hA
    cases eq
    obtain ⟨r, ⟨n, hn⟩, hTR⟩ := hB.nok s u f gul a s' hI hA'
    refine ⟨r, q, ?_, carries_rel hTR, (hS.nok s u f gul a s' hI hA').1⟩
    rw [escH_nok, refN_eq hn]
    rfl
