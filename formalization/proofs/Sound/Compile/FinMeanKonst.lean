import proofs.Sound.Compile.FinPureStatic
import proofs.Sound.Run.RunMeanKonst
import proofs.Sound.Interpreter.Contract

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (MEAN): the constant of `+mean-konst` is the product of the trap's arm

Since the fifth Hoon round `+mean-konst` takes the bell `b` of the trap's arm alone and runs
`+eval-finalized` on `less.b`: `PokeF.meanKonstF nm pu b` (`proofs/Sound/Analysis/EvalFin.lean`) gives `[~ n]` when
the trap `nomm-loop` says `pure` and the product sock is known whole, `n` its data.  The model's driver reads it
through `Drv.konstOf T b` and `(envOf T ..).konst` (`FinEnvDef.lean`).  `MeanOK env code b`
(`proofs/Sound/Run/RunMeanKonst.lean`) is the statement that `n` IS the product of the arm.  Here it is a theorem:

* `fitsCape_all`, `known_fits`: a noun that fits a fully known sock is its data;
* `meanKonstF_ok`: from `efGo_pure` (`FinEnvPure.lean`): on every subject that fits `b.less`, whenever the run of
  the arm's nomm ends, it returns `n`;
* `meanKonstF_static`: from `efGo_static` (`FinPureStatic.lean`): the run DOES end, at one fuel `N` on every
  subject that fits, at every trace and gate, with the product `n`;
* `mackRel_of_konst`: **the node fact of `FrameRel.meac`** (`proofs/Sound/Interpreter/Contract.lean`): for a trap that fits
  `b.less` and is a cell with the head `b.fol` (the two last premises of `Annot.mean` say both of every product
  of the trap formula), `MackRel libT trap n`: `+mink` of the trap gives `n`;

At `libT`, as `efGo_pure`, `CodeOK libT` and `MeanOK` are.
-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.PokeF

/-- **A noun that fits a cape that is `&` everywhere is the data.** -/
theorem fitsCape_all : ∀ (c : Cape) (d n : Noun), Ca.all c = true → FitsCape c d n → n = d
  | Cape.yes, d, n, _, h => h
  | Cape.no, _, _, ha, _ => by simp [Ca.all] at ha
  | Cape.cell h t, d, n, ha, hf => by
    simp only [Ca.all, Bool.and_eq_true] at ha
    simp only [FitsCape] at hf
    rcases hf with hno | ⟨dh, dt, nh, nt, rfl, rfl, fh, ft⟩
    · simp only [Bool.and_eq_true] at hno
      have h0 := Bake.isNo_all hno.1
      rw [ha.1] at h0
      cases h0
    · rw [fitsCape_all h dh nh ha.1 fh, fitsCape_all t dt nt ha.2 ft]

/-- **A noun that fits a fully known sock is its data.** -/
theorem known_fits {s : Sock} {n v : Noun} (hk : Bake.known s = some n) (hv : SkaModel.Fits s v) : v = n := by
  cases s with
  | void => cases hk
  | mk c d =>
    have hk' : (if Ca.all c = true then some d else none) = some n := hk
    by_cases ha : Ca.all c = true
    · rw [ite_eq_left ha] at hk'
      cases hk'
      exact fitsCape_all c _ v ha hv
    · rw [ite_eq_right ha] at hk'
      cases hk'

/-- A constant of `+mean-konst`: the trap `nomm-loop` says `pure` on the bell's sock, with a fully known
product sock. -/
theorem meanKonstF_some {code : Bell → Option Nomm} {pu : Bell → Option Bool} {b : Bell} {nb : Nomm} {n : Noun}
    (hk : meanKonstF code pu b = some (some n)) (hb : code b = some nb) :
    ∃ s tot, efGo (fun c => (pu c).map fun p => (p, false)) b.less nb = some (s, true, tot) ∧
      Bake.known s = some n := by
  unfold meanKonstF at hk
  rw [hb] at hk
  simp only [Option.bind_some, Option.map_eq_some_iff] at hk
  obtain ⟨⟨s, pur, tot⟩, he, hif⟩ := hk
  have hif' : (if pur = true then Bake.known s else none) = some n := hif
  cases pur with
  | false => simp at hif'
  | true =>
    rw [ite_eq_left rfl] at hif'
    exact ⟨s, tot, he, hif'⟩

/-- **(MEAN) of `+mean-konst`**: on every subject that fits the bell, whenever the run of the arm's nomm ends,
it returns the constant. -/
theorem meanKonstF_ok {code : Bell → Option Nomm} (hc : CodeOK libT code) {pu : Bell → Option Bool}
    (hpu : ∀ c, pu c = some true → PureBell (gul := gul) code c) {b : Bell} {nb : Nomm} {n : Noun}
    (hn : sockNorm b.less = true) (hk : meanKonstF code pu b = some (some n)) (hb : code b = some nb) :
    ∀ x, SkaModel.Fits b.less x → ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.zero n := by
  intro x hx m t r hr
  obtain ⟨s, tot, he, hkn⟩ := meanKonstF_some hk hb
  have hS : FlagSound (gul := gul) code (fun c => (pu c).map fun p => (p, false)) := by
    intro c tot' hc'
    obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hc'
    cases e
    exact hpu c hp
  obtain ⟨-, hf⟩ := efGo_pure (gul := gul) hc hS nb b.less s tot he hn
  obtain ⟨v, rfl, hv⟩ := hf x hx ⟨_, _, hc b nb hb, hx⟩ m t r hr
  rw [known_fits hkn hv]

/-- **The arm of a constant runs statically, with the constant as its product**: one fuel for every subject that
fits, every trace and every gate. -/
theorem meanKonstF_static {code : Bell → Option Nomm} (hc : CodeOK libT code) {pu : Bell → Option Bool}
    (hpu : ∀ c, pu c = some true → PureBellN code c) {b : Bell} {nb : Nomm} {n : Noun}
    (hn : sockNorm b.less = true) (hk : meanKonstF code pu b = some (some n)) (hb : code b = some nb) :
    ∃ N, ∀ x, SkaModel.Fits b.less x → StatV code nb N x n := by
  obtain ⟨s, tot, he, hkn⟩ := meanKonstF_some hk hb
  have hS : FlagStatic code (fun c => (pu c).map fun p => (p, false)) := by
    intro c tot' hc'
    obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hc'
    cases e
    exact hpu c hp
  obtain ⟨N, hN⟩ := efGo_static hc hS nb b.less s tot he hn
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := hN x hx ⟨_, _, hc b nb hb, hx⟩
  have e := meanKonstF_ok (gul := A 0) hc (fun c h => (hpu c h).toPure) hn hk hb x hx N [] _ (hv.at (A 0) [])
  cases e
  exact hv

/-- **The node fact of `FrameRel.meac`**: `+mink` of a trap that fits the bell of its arm and has the bell's
formula as its head gives the constant of `+mean-konst`. -/
theorem mackRel_of_konst {code : Bell → Option Nomm} (hc : CodeOK libT code) {pu : Bell → Option Bool}
    (hpu : ∀ c, pu c = some true → PureBellN code c) {b : Bell} {nb : Nomm} {n : Noun}
    (hn : sockNorm b.less = true) (hk : meanKonstF code pu b = some (some n)) (hb : code b = some nb)
    {trap t0 : Noun} (hfit : SkaModel.Fits b.less trap) (hcell : trap = C b.fol t0) : MackRel libT trap n := by
  obtain ⟨N, hN⟩ := meanKonstF_static hc hpu hn hk hb
  exact ⟨b.fol, t0, hcell,
    (nomm_agree libT (A 0) code hc (hc b nb hb) hfit [] (Tone.zero n)).2 ⟨N, (hN trap hfit).at (A 0) []⟩⟩

/-! ## The environment of the driver -/

/-- A constant of the environment of a compile is a constant of `+mean-konst` on the table. -/
theorem konstOf_of_env {T : Tab} {scc : List Bell} {ml top : Tbl NeedOrd} {c : Cache} {b : Bell} {n : Noun}
    (h : meanKonst (envOf T scc ml top c) b = some n) : konstOf T b = some (some n) := by
  have h' : (konstOf T b).getD Option.none = some n := h
  cases hk : konstOf T b with
  | none => rw [hk] at h'; cases h'
  | some o =>
    rw [hk] at h'
    exact congrArg some h'

/-- **The node fact of `FrameRel.meac` at the environment of a compile**, from a table whose flagged bells run
statically. -/
theorem mackRel_envOf {T : Tab} (hc : CodeOK libT T.code) (hS : ∀ c, FlagB T c → PureBellN T.code c)
    (hnorm : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {scc : List Bell} {ml top : Tbl NeedOrd}
    {c : Cache} {b : Bell} {nb : Nomm} {n : Noun} (hk : meanKonst (envOf T scc ml top c) b = some n)
    (hb : T.code b = some nb) {trap t0 : Noun} (hfit : SkaModel.Fits b.less trap) (hcell : trap = C b.fol t0) :
    MackRel libT trap n :=
  mackRel_of_konst hc hS (hnorm b nb hb) (konstOf_of_env hk) hb hfit hcell

/-- **The premise `KonT` of the walk of `+run-shape`** (`FinDetTab.lean`), from a table whose flagged bells run
statically: where `+mean-konst` gives a constant, `+mink` on the bell's formula returns it on every subject that
fits the bell (`meanKonstF_static` through `nomm_agree`). -/
theorem konT_of_static {T : Tab} (hc : CodeOK libT T.code) (hS : ∀ c, FlagB T c → PureBellN T.code c)
    (hnorm : ∀ b nb, T.code b = some nb → sockNorm b.less = true) : KonT T := by
  intro b hb
  obtain ⟨o, ho, hsome⟩ := Option.map_eq_some_iff.1 (show (konstOf T b).map Option.isSome = some true from hb)
  cases o with
  | none => cases hsome
  | some n =>
    have hk : PokeF.meanKonstF T.code T.flag b = some (some n) := ho
    cases hcb : T.code b with
    | none =>
      unfold PokeF.meanKonstF at hk
      rw [hcb] at hk
      cases hk
    | some nb =>
      obtain ⟨N, hN⟩ := meanKonstF_static hc hS (hnorm b nb hcb) hk hcb
      exact ⟨n, fun x hx => (nomm_agree libT (A 0) T.code hc (hc b nb hcb) hx [] (Tone.zero n)).2
        ⟨N, (hN x hx).at (A 0) []⟩⟩

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The node fact of `FrameRel.meac` at the table read off a state of the pokes**: no premise beside
`InvPS`. -/
theorem mackRel_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) {sc : List Bell}
    {ml top : Tbl NeedOrd} {c : Cache} {b : Bell} {nb : Nomm} {n : Noun}
    (hk : meanKonst (envOf (tabX fS L j sccs scc inl) sc ml top c) b = some n)
    (hb : (tabX fS L j sccs scc inl).code b = some nb) {trap t0 : Noun}
    (hfit : SkaModel.Fits b.less trap) (hcell : trap = C b.fol t0) : MackRel libT trap n :=
  mackRel_envOf (codeOKS_tabX hP.invP.invK fS j sccs scc inl).toCodeOK
    (fun c hc => pureBellN_tabX (gul := gul) hP fS sccs scc inl hc)
    (sockNorm_tabX hP.invP.invK.invB fS j sccs scc inl) hk hb hfit hcell

end QRet
end SkaModel
end Formalization
