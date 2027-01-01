import proofs.Sound.Compile.FwdOracle
import proofs.Sound.Backward.BwdToneNary
import proofs.Sound.Compile.FinFallRead

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The forward clause of the contract of an entry that is the model's compile

`ContractFwdAt lib N P k s f args c` (`proofs/Sound/Interpreter/Contract.lean`): for every oracle that answers as `+mink`
does below a fuel (`OracleFwdAt`) and whose states behind a call have the shapes of the table `P` (`OracleRets`),
where `+mink` returns `r` on `[s f]` with that fuel from the trace `tm`, the code, entered at a trace that stands
for `tm`, returns a tone that stands for `r`.  Here it is a theorem of an entry by
subject (slack 0) and of an entry by arguments (slack 1) that are the model's compile.

* `ContractFwdTAt gul ..`: the clause at one scry gate (the environment of the compile is given per gate);
  `contractFwd_of_at`: at every gate it is `ContractFwdAt`.
* **`fwd_tail`**: the end of the chain.  The run of the code under the source `srcO code need P (ν st) c` is alike,
  as an outcome of the hybrid instance at `ν st`, to the outcome `rr.app ti` of `+mink` from the code trace; so
  it returns, and (SIM-FWD) (`fwd_sim`, `FwdSim.lean`) gives the run under the oracle of the contract, whose
  tone stands for `rr.app tm` (`toneRel_of_alike`, `toneRel_app`, the second half of `StandsFor`).
* **`contractFwdT_mono`**: the clause at slack 0 of the straight of a compile by subject of an annotation `nm` of
  the formula, at a formula under `%bare` at its root too.  The chain: `+mink` with the fuel `c + 1` returns; the
  reference over the answers `capB code gul c` returns the same (`nommA_fwd_capB`); the law over answers
  (`finMonoAtA`) at the hybrid instance, against the source (`srcO_atA`); `fwd_tail`.
* **`contractFwdT_monoB`**: the same of an entry `MonoOKBL` at a bell of the code table.
* **`contractFwdT_nary`**: the clause at slack 1 of an entry `NaryOKBL`.  The law over answers (`finAtA_of_member`)
  decides by the subject: where the straight FALLS to its bell by subject, `fall_fwd` (with (NEED-DET-M) of the
  bell); else the chain as by subject.

THE SHAPES.  The code was compiled against the shapes of its environment (`env.rets`, `env.mine`); the oracle of the
contract reads the table `P`.  The clause `(∀ a r, env.rets a = some r → P a = some r)` of `MonoOKBL` / `NaryOKBL`
puts the first inside the second: it is the clause `rets` of the source (`srcO_atA`).  `hPa` (the table has every
bell with code and a need) is what (SIM-FWD) takes.  The fall of a pessimized straight answers through
`fitRet env.mine` (`IsFall`), and the open law toward `%done` asks that a product has the pairs of `env.mine`: both
come from the last clause of `NaryOKBL`, `RetsSound` of the bell at `env.mine` (P1 of the member's own shape), so NO
`fitRet` stands in a statement of this file.

Inputs that are theorems at the pokes: `BellMAll` (`QRet.bellMJ`), `NeedDetM` (`QRet.needDetMJ`),
(NEED-DET) in its two directions at the gate `A 0` (for the node facts of the hybrid instance).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The statement at one gate -/

/-- **The forward clause of the contract at the scry gate `gul`**: the text of `ContractFwdAt` with the gate
fixed. -/
def ContractFwdTAt (gul : Noun) (lib : Lib) (N : Needs) (P : RetsOf) (k : Nat) (s f : Noun) (args : List Noun)
    (c : Straight TM) : Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) (ti tm : Trace) (r : Tone),
    (∀ st, Inv st → N ≤ ν st) → OracleRets Inv O P →
    OracleSteps Inv ν O → SkaModel.OracleFwdAt lib Inv ν O n k →
    minkF lib gul n tm s f = some r →
    ∀ st, Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    ∃ ton st', execEntry lib O st c args ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

/-- **At every gate it is the forward half of the contract at that slack.** -/
theorem contractFwd_of_at {lib : Lib} {N : Needs} {P : RetsOf} {k : Nat} {s f : Noun} {args : List Noun}
    {c : Straight TM}
    (h : ∀ gul, ContractFwdTAt gul lib N P k s f args c) : ContractFwdAt lib N P k s f args c :=
  fun σ Inv ν O n gul ti tm r => h gul σ Inv ν O n ti tm r

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf}

/-! ## 2. The end of the chain -/

/-- **The end of the chain**: a run of the code under the source that is alike, at the hybrid instance at the
table of the state, to the outcome of `+mink` from the code trace, is followed by a run under the oracle of the
contract whose tone stands for the outcome of `+mink` from the trace of `+mink`.  `hPa`: the table of shapes
has every bell with code and a need; `hR`: the oracle reads the shapes of the table behind a call. -/
theorem fwd_tail {N : Needs} {τ : Type} {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {c k : Nat}
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    (hle : ∀ st, Inv st → N ≤ ν st) (hR : OracleRets Inv O P) (hS : OracleSteps Inv ν O)
    (hO : SkaModel.OracleFwdAt libT Inv ν O (c + 1) k)
    {s f : Noun} {rr : Tone} (hrr : minkF libT gul (c + 1) [] s f = some rr)
    {st : τ} (hI : Inv st) {ti tm : Trace} (htm : Forall2 (FrameRel libT (ν st)) ti tm)
    {str : Straight TM} {vals : List Noun}
    (h : blurO (standHO libT (ν st))
        ((execEntry libT (srcO (σ := Unit) code need P (ν st) c) () str vals ti gul).map (·.1)) =
      blurO (standHO libT (ν st)) (some (rr.app ti))) :
    ∃ ton st', execEntry libT O st str vals ti gul = some (ton, st') ∧ ToneRel libT (ν st') ton (rr.app tm) := by
  have hN' : Needs.le N (ν st) := hle st hI
  cases hrun : execEntry libT (srcO (σ := Unit) code need P (ν st) c) () str vals ti gul with
  | none =>
    rw [hrun] at h
    exact absurd h.symm blurO_some_ne_none
  | some aw =>
    obtain ⟨a, w⟩ := aw
    rw [hrun] at h
    have hal : blurO (standHO libT (ν st)) (some a) = blurO (standHO libT (ν st)) (some (rr.app ti)) := h
    have hM : Mink libT gul [] s f rr := ⟨c + 1, hrr⟩
    have h3 : ToneRel libT (ν st) a (rr.app tm) := toneRel_of_alike hal (toneRel_app hM htm)
    obtain ⟨ton, st', hex, hSF, hI', hle2⟩ :=
      fwd_sim (gul := gul) (code := code) (need := need) (Inv := fun x => Inv x ∧ ν st ≤ ν x) (ν := ν) (O := O)
        (N0 := ν st) (P := P) (n := c + 1) (k := k) (c := c)
        (fun b nd h => hN' b false nd (hNa b nd h))
        (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩)
        hPa (hR.weaken (fun _ hx => hx.1) (RetsOf.le_refl _))
        (hS.from (ν st)) (hO.weaken (fun _ hx => hx.1) (Nat.le_refl _) (Nat.le_refl _)) (Nat.lt_succ_self c)
        str vals ti (s := st) ⟨hI, Needs.le_refl _⟩ (Needs.le_refl _) hrun
    exact ⟨ton, st', hex, hSF.2 hle2 _ h3⟩

/-- `+mink` from the code trace: the outcome from the empty trace, moved. -/
theorem minkF_split {lib : Lib} {g : Noun} {n : Nat} {tm : Trace} {s f : Noun} {r : Tone}
    (h : minkF lib g n tm s f = some r) (ti : Trace) :
    ∃ rr, minkF lib g n [] s f = some rr ∧ r = rr.app tm ∧ minkF lib g n ti s f = some (rr.app ti) := by
  rw [minkF_trace] at h
  obtain ⟨rr, hrr, e⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rr, hrr, e.symm, ?_⟩
  rw [minkF_trace, hrr]
  rfl

/-! ## 3. An entry by subject -/

/-- **The forward clause of the contract of the straight of a compile by subject**, at slack 0: the compile
(`unaryDone`) of the nomm `nm`, which stands for the formula `f` on the subjects of `P`, in an environment below
the table of needs and whose shapes are shapes of the table `P` (`hrl`), with the node facts at the hybrid instance
at every table above `N`. -/
theorem contractFwdT_mono {N : Needs} (hc : CodeOK libT code) (hB : BellMAll code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {str : Straight TM} {Ps : Noun → Prop} {f : Noun}
    (hA : Annot libT code Ps f nm) (hlen : ∀ a nd, env.need a = some nd → need a = some nd)
    (hrl : ∀ a r, env.rets a = some r → P a = some r)
    (hen : EnvOK (gul := gul) env snd code) (hu : unaryDone env snd nm = some str)
    (hmean : ∀ N0, N ≤ N0 →
      @MeanFrames _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0) env code)
    {s : Noun} (hP : Ps s) (hf : Fits (gul := gul) code nm s) :
    ContractFwdTAt gul libT N P 0 s f [s] str := by
  intro τ Inv ν O n ti tm r hle hR hS hO hmink st hI htm
  cases n with
  | zero => cases hmink
  | succ c =>
    obtain ⟨rr, hrr, rfl, hti⟩ := minkF_split hmink ti
    obtain ⟨m, hm⟩ := nommA_fwd_capB (c := c) hc (Nat.le_refl _) hA hP hti
    haveI I := blurStandH libT (ν st)
    have law : @FinMonoAtA libS _ _ (standH libT (ν st)) (standHO libT (ν st)) (Stands libT (ν st))
        (blurStandH libT (ν st)) (capB code gul c) env code nm str gul := by
      intro σ'
      exact finMonoAtA (ans := capB code gul c) env snd code nm hc hen hu
    have h := law (srcO (σ := Unit) code need P (ν st) c) () ti s m ⟨tm, htm⟩
      (srcO_atA hc hB hlen hrl (hmean (ν st) (hle st hI)) m 0) hf (by rw [hm]; rfl)
    rw [hm, blur_eq_blurO] at h
    exact fwd_tail hNa hNm hPa hle hR hS hO hrr hI htm h

/-- **The forward clause of the contract of an entry by subject that is the model's compile, at the scry gate
`gul`** (`MonoOKBL`), at a bell of the code table.  The counterpart of `contractBwdT_monoB`. -/
theorem contractFwdT_monoB {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ lib' : Lib, @FolOK lib' ⟨⟩ code gul) (hB : BellMAll code need)
    (hdet0 : NeedDet (gul := A 0) code need) (hdetT0 : NeedDetT (gul := A 0) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : MonoOKBL (gul := gul) need P code nm str)
    {s : Noun} (hb : SkaModel.Fits b.less s) :
    ContractFwdTAt gul libT N P 0 s b.fol [s] str := by
  obtain ⟨env, snd, hle, hen, hu, -, -, hK, hrl⟩ := h
  exact contractFwdT_mono (hc libS) hB hNa hNm hPa (hc libS b nm hcb) hle hrl (hen libS) hu
    (fun N0 hN => meanFrames_standH hK.here hle
      (fun a nd h => (show Needs.le N N0 from hN) a false nd (hNa a nd (hle a nd h)))
      (hen libS).bell (hc libS) hdet0 hdetT0)
    hb (@fits_of_table libS ⟨⟩ gul code (hc libS) (hfol libS) b nm s hcb hb)

/-! ## 4. An entry by arguments -/

/-- **The forward clause of the contract of an entry by arguments that is the model's compile, at the scry gate
`gul`** (`NaryOKBL`), at slack 1, at an annotation `nm` of the formula of the bell at its sock (the nomm of the code
table is `nmc`).  Where the straight falls to its bell by subject: `fall_fwd`, whose premise on the products of
the bell is the last clause of `NaryOKBL` (`RetsSound` at `env.mine`); the same clause gives the open law its
premise on the product of the reference. -/
theorem contractFwdT_nary {N : Needs} (hc : CodeOK libT code) (hB : BellMAll code need)
    (hdet0 : NeedDet (gul := A 0) code need) (hdetT0 : NeedDetT (gul := A 0) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    {b : Bell} {nm nmc : Nomm} {str : Straight TM} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h : NaryOKBL (gul := gul) need P code b nm str) (hM : NeedDetM libT need b)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s) (hf : Fits (gul := gul) code nm s)
    (hs : split str.need s = some vals) :
    ContractFwdTAt gul libT N P 1 s b.fol vals str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hlen, hen, hsr, hcl, hm, hstr, hOw, -, -, hK, hrl,
    hRS⟩ := h
  subst hstr
  intro τ Inv ν O n ti tm r hle hR hS hO hmink st hI htm
  cases n with
  | zero => cases hmink
  | succ c =>
    haveI I := blurStandH libT (ν st)
    have h0 : @FinAtA libS _ _ (standH libT (ν st)) (standHO libT (ν st)) (Stands libT (ν st))
        (blurStandH libT (ν st)) (capB code gul c) env code b nm out.str gul :=
      finAtA_of_member (ans := capB code gul c) env snd code b nm hc (hen libS) (hsr libS) hcl hm hOw
    rcases h0 s vals hb hs with hfall | hlaw
    · -- the straight falls to its bell by subject; the product of that call has the pairs of `env.mine` (P1)
      have hfall' : IsFall env.mine need b out.str s vals := ⟨hlen b _ hfall.1, hfall.2⟩
      exact fall_fwd gul hfall' (hNm b nmc hcb) hM hb
        (fun n' tm' v hv => hRS libS s gul v hb ⟨n', mink_nil_of_zero hv⟩) hle hO hmink hI htm
    · obtain ⟨rr, hrr, rfl, hti⟩ := minkF_split hmink ti
      obtain ⟨m, hm'⟩ := nommA_fwd_capB (c := c) hc (Nat.le_refl _) hin hb hti
      have h1 := hlaw (srcO (σ := Unit) code need P (ν st) c) () ti m ⟨tm, htm⟩
        (srcO_atA hc hB hlen hrl (meanFrames_standH hK.here hlen
          (fun a nd h => (show Needs.le N (ν st) from hle st hI) a false nd (hNa a nd (hlen a nd h)))
          (hen libS).bell hc hdet0 hdetT0) m 0) hf (by rw [hm']; rfl)
        (fun v hv => by
          rw [hm'] at hv
          exact hRS libS s gul v hb ⟨c + 1, mink_nil_of_zero (hti.trans hv)⟩)
      rw [hm', blur_eq_blurO] at h1
      exact fwd_tail hNa hNm hPa hle hR hS hO hrr hI htm h1

end

end Formalization.SkaModel.RunSpec
