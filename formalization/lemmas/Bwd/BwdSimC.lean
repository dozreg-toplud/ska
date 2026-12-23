import lemmas.Bwd.BwdEsc
import lemmas.Fin.FinFrameBlur
import lemmas.Ska.Theorems

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): the oracle of the contract is simulated by the oracle of the converse (track BWD, run four, 2026-12-23)

The one statement that run three left of the backward bridge.  The contract (`lemmas/Ska/Contract.lean`) is asked
against an oracle `O` WITH A STATE that is backward in the sense of `SkaModel.OracleBwd`: an answer at a call of
`b`, on the arguments `argsFor (ν st) b m s` of a subject that fits and at a code trace `ti` that STANDS FOR a
trace `tm` of `+mink` (`Forall2 (FrameRel lib (ν st)) ti tm`), is a return of `+mink` on the formula of `b`.  The
converse of the laws is about `escH code need e` (`BwdEsc.lean`): the reference BY NOMM at a legitimate call, the
escape at any other, state unchanged.

* (B2) `mink_ref`: `+mink` on the formula of a bell and the reference on the nomm of the bell return the same
  tones, on a subject that fits, at every gate and trace: `nomm_agree` at the nomm that `CodeOK` gives.
  `ref_of_mink`: the same from the trace of `+mink` to a code trace that stands for it.
* THE NEEDS: `argsFor_args`, `argsFor_subj`: the arguments that `LegitCall` splits by the need of the table are
  the arguments `argsFor` of the contract, at every needs above the needs `N` the code was compiled against,
  when `N` holds the needs of the table by arguments (`hNa`) and answers by subject at every bell that has a nomm
  (`hNm`).
* `Stands lib N t`: the code trace `t` stands for some trace of `+mink`.
* `contract_simE`: **THE SIMULATION**, at the scry gate `A 0` and at the traces that stand:
  `OracleSimE T (Stands libT N) I True e (A 0) O (escH code need e)`, with `T` = equal up to the content of mean
  frames and `I s _ := Inv s`.  No hypothesis on the traces: the call clause of `OracleSimE` is asked at a trace
  of `P`, and `P` is `Stands`.
* `contract_simT`: the same at EVERY trace, into `(escH code need e).escAt (Stands libT N) e` (the escape also at
  a trace that stands for none).

`Stands` is not closed under the push of a frame (a mean frame of the code stands for one of `+mink` only when
its content is right), so `execEntry_simE` takes `contract_simT`, not `contract_simE`; that the escape for a
trace is not taken is the named hypothesis `TraceIn` of `BwdContractB.lean`.

Nothing here cases on `FrameRel`: related traces are read through `forall2_frameRel_blur`, `ToneRel.blur`
(`lemmas/Fin/FinFrameBlur.lean`) and `FrameRel.mono` only.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The relation on tones -/

theorem blur_some (x : Tone) : blur (some x) = some (x.mapTr blurFrame) := by
  cases x <;> rfl

/-- **"Equal up to the content of mean frames" is a relation the simulation takes.** -/
theorem toneSim_blur : ToneSim (fun a b : Tone => blur (some a) = blur (some b)) := by
  have e : (fun a b : Tone => blur (some a) = blur (some b)) =
      (fun a b : Tone => a.mapTr blurFrame = b.mapTr blurFrame) := by
    funext a b
    rw [blur_some, blur_some]
    exact propext ⟨Option.some.inj, congrArg some⟩
  rw [e]
  exact toneSim_map blurFrame

/-! ## 2. (B2): the reference by formula and the reference by nomm, on the callee -/

/-- **(B2)**: on a subject that fits the bell, `+mink` on the formula of the bell returns exactly what the
reference returns on the nomm of the bell, at every gate and from every trace. -/
theorem mink_ref {code : Bell → Option Nomm} (hc : CodeOK libT code) {b : Bell} {nm : Nomm}
    (hb : code b = some nm) {x : Noun} (hx : SkaModel.Fits b.less x) (gul : Noun) (t : Trace) (r : Tone) :
    Mink libT gul t x b.fol r ↔ ∃ m, nommF libT gul code m t x nm = some r :=
  nomm_agree libT gul code hc (hc b nm hb) hx t r

/-- (B2) from the trace of `+mink` to a trace that is the same up to the content of mean frames. -/
theorem ref_of_mink {code : Bell → Option Nomm} (hc : CodeOK libT code) {b : Bell} {nm : Nomm}
    (hb : code b = some nm) {x : Noun} (hx : SkaModel.Fits b.less x) {gul : Noun} {t tm : Trace}
    (ht : t.map blurFrame = tm.map blurFrame) {r : Tone} (h : Mink libT gul tm x b.fol r) :
    ∃ m r1, nommF libT gul code m t x nm = some r1 ∧ blur (some r) = blur (some r1) := by
  obtain ⟨m, hm⟩ := (mink_ref hc hb hx gul tm r).1 h
  obtain ⟨r1, hr1, hbl⟩ := isSome_of_blur (nommF_blur code gul m tm t x nm ht.symm) hm
  exact ⟨m, r1, hr1, hbl⟩

/-! ## 3. The needs -/

/-- The arguments by the need of the table are the arguments of the contract, at every needs above `N`. -/
theorem argsFor_args {N N' : Needs} {need : Bell → Option NeedOrd}
    (hNa : ∀ b nd, need b = some nd → N b false = some nd) (hle : N ≤ N') {b : Bell} {x : Noun}
    {vals : List Noun} (hv : (need b).bind (fun nd => split nd x) = some vals) :
    argsFor N' b false x = some vals := by
  obtain ⟨nd, hnd, hs⟩ := Option.bind_eq_some_iff.1 hv
  have hle' : Needs.le N N' := hle
  unfold argsFor
  rw [hle' b false nd (hNa b nd hnd)]
  simpa using hs

/-- The argument of a call by subject is the argument of the contract, where the needs answer by subject. -/
theorem argsFor_subj {N N' : Needs} (hle : N ≤ N') {b : Bell} {nd : NeedOrd} (h : N b true = some nd)
    (y : Noun) : argsFor N' b true y = some [y] := by
  have hle' : Needs.le N N' := hle
  unfold argsFor
  rw [hle' b true nd h]
  rfl

/-! ## 4. The simulation -/

/-- **The code trace `t` stands for a trace of `+mink`.** -/
def Stands (lib : Lib) (N : Needs) (t : Trace) : Prop := ∃ tm, Forall2 (FrameRel lib N) t tm

theorem Stands.mono {lib : Lib} {N N' : Needs} (hN : N ≤ N') {t : Trace} (h : Stands lib N t) :
    Stands lib N' t :=
  let ⟨tm, htm⟩ := h
  ⟨tm, htm.imp fun _ _ => FrameRel.mono hN⟩

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The oracle of the contract is simulated by the oracle of the converse**, at the scry gate `A 0` and at
the traces that stand for a trace of `+mink`.  `O` is any oracle with `OracleSteps` and the backward clause of
the contract, from the states of `Inv`, whose needs are above `N`.  Where `O` answers a call at such a trace:
at a legitimate call `escH` answers the reference, the same up to the content of mean frames; at any other,
the escape.  The state of `escH` does not move; the invariant goes on (`OracleSteps`).

* `hc`: `CodeOK` of the table (for (B2)).
* `hdet`, `hdetT`: (NEED-DET) in its two directions (a call by arguments is answered on SOME subject that
  splits so: `argsDet_of_needDet`).
* `hNa`: the needs by arguments of the table are in `N`.
* `hNm`: `N` answers by subject at every bell that has a nomm. -/
theorem contract_simE {τ : Type} {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {N : Needs}
    (hc : CodeOK libT code) (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hle : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O) (hB : SkaModel.OracleBwd libT Inv ν O)
    (e : Tone) :
    OracleSimE (fun a b : Tone => blur (some a) = blur (some b)) (Stands libT N) (fun s (_ : σ) => Inv s) True e
      gul O (escH (gul := gul) (σ := σ) code need e) where
  call := by
    intro s q b m vals t ton s' hI hst hA
    obtain ⟨tm, htm⟩ := hst
    have hI' := (hS.call s b m vals t gul ton s' hI hA).1
    have htm' : Forall2 (FrameRel libT (ν s)) t tm := htm.imp fun _ _ => FrameRel.mono (hle s hI)
    have hbl := forall2_frameRel_blur htm
    by_cases hL : LegitCall code need b m vals
    · refine Or.inl ?_
      rw [escH_call_legit hL]
      unfold LegitCall at hL
      obtain ⟨hcb, hl⟩ := hL
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hcb
      cases m with
      | false =>
        rw [if_neg (by decide)] at hl
        obtain ⟨x, hx, hv⟩ := hl
        have ha : argsFor (ν s) b false x = some vals := argsFor_args hNa (hle s hI) hv
        obtain ⟨r, hM, hTR⟩ := hB.call s b false vals t gul ton s' hI hA x tm hx ha htm'
        obtain ⟨m1, r1, hr1, hb1⟩ := ref_of_mink hc hnm hx hbl hM
        obtain ⟨r0, h0⟩ := refA_of (gul := gul) hnm hx hv hr1
        obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
        rw [hnm] at hb0
        cases hb0
        obtain ⟨m', r', hr', hbl'⟩ :=
          argsDet_of_needDet (gul := gul) hdet hdetT b nm x x0 vals t m1 r1 hnm hx hx0 hv hv0 hr1
        have e2 : r' = r0 := nommF_det code gul hr' hr0
        subst e2
        have e3 : fallL (gul := gul) code need b false vals t = some r' := h0
        rw [e3]
        exact ⟨r', q, rfl, hTR.blur.trans (hb1.trans hbl'.symm), hI'⟩
      | true =>
        rw [if_pos rfl] at hl
        obtain ⟨y, rfl, hy⟩ := hl
        obtain ⟨nd, hnd⟩ := hNm b nm hnm
        have ha : argsFor (ν s) b true y = some [y] := argsFor_subj (hle s hI) hnd y
        obtain ⟨r, hM, hTR⟩ := hB.call s b true [y] t gul ton s' hI hA y tm hy ha htm'
        obtain ⟨m1, r1, hr1, hb1⟩ := ref_of_mink hc hnm hy hbl hM
        have e3 : fallL (gul := gul) code need b true [y] t = some r1 := refS_eq (gul := gul) hnm hr1
        rw [e3]
        exact ⟨r1, q, rfl, hTR.blur.trans hb1, hI'⟩
    · exact Or.inr ⟨trivial, q, escH_call_esc hL⟩
  nok := by
    intro s q u f ton s' hI hA
    obtain ⟨r, ⟨n, hn⟩, hTR⟩ := hB.nok s u f gul ton s' hI hA
    refine ⟨r, q, ?_, hTR.blur, (hS.nok s u f gul ton s' hI hA).1⟩
    rw [escH_nok, refN_eq hn]
    rfl

/-- **The same at every trace**, into the oracle of the converse with the escape also at a trace that stands for
no trace of `+mink`: what `execEntry_simE` takes (at `P` = all traces). -/
theorem contract_simT {τ : Type} {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {N : Needs}
    (hc : CodeOK libT code) (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hle : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O) (hB : SkaModel.OracleBwd libT Inv ν O)
    (e : Tone) :
    OracleSimE (fun a b : Tone => blur (some a) = blur (some b)) (fun _ => True) (fun s (_ : σ) => Inv s) True e
      gul O ((escH (gul := gul) (σ := σ) code need e).escAt (Stands libT N) e) :=
  (contract_simE (gul := gul) hc hdet hdetT hNa hNm hle hS hB e).escAt

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.toneSim_blur
#print axioms Formalization.SkaModel.RunSpec.mink_ref
#print axioms Formalization.SkaModel.RunSpec.ref_of_mink
#print axioms Formalization.SkaModel.RunSpec.argsFor_args
#print axioms Formalization.SkaModel.RunSpec.argsFor_subj
#print axioms Formalization.SkaModel.RunSpec.contract_simE
#print axioms Formalization.SkaModel.RunSpec.contract_simT
