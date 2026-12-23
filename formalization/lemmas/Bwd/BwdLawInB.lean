import lemmas.Bwd.BwdFinA
import lemmas.Bwd.BwdLawInF
import lemmas.Bwd.BwdBlurStand
import lemmas.Bwd.BwdBridge
import lemmas.RunS.RunGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The bridge: (LAW-IN) from the law over answers at an instance of the class (track BWD, run six)

`NaryLawIn` / `MonoLawIn` (`BwdLawInF.lean`) were the two named inputs of `htr` of the backward clause.  Here they
are THEOREMS, from the port of FIN's forward chain to answers (`BwdFinA.lean`, generic in the class `BlurAt` since
RN1's spread), with ONE named hypothesis: the node fact `hot` of `MeanFrames` at the instance (`HotE`).

* The instances of the class at the relation of the converse (no global instance: `haveI`):
  - `blurStand lib N : BlurAt (standT lib N) blurFrame (Stands lib N)`, the finer one of `BwdBlurStand.lean` (a
    frame of a trace register is read as THE SET of the frames of `+mink` it stands for).  Its node facts need
    `MackRel` / `MackSame` of the traps.  Not used by the bridge; it is the trace side of `ToneRel`.
  - `blurStandE lib N : BlurAt (standE lib N) blurFrame (Stands lib N)`, the one the bridge uses: a frame of a
    trace register is read as WHETHER it stands for a frame of `+mink` at all (and its coarse blur).  That is all
    the law `same` asks (`Stands.cons_iff`: a trace stands iff each of its frames stands for something), and all
    (LAW-IN) asks: its oracle is right at the traces that stand and its conclusion is the coarse likeness.
* The node facts at `standE` (`MeanFrames`): `konst` and `cold` are THEOREMS WITH NO INPUT (`standE_konst`: a
  frame `[%meac n]` stands for the frame `[%mean [[1 n] 0]]`; `standE_cold`: a `%mean` frame stands for itself).
  `hot` is `HotE`, the NAMED HYPOTHESIS: the frame `[%meaf bell args]` of a deferred `%mean` stands for a frame.
  It is false as RN1's field states it today (the root bell of a `%full` poke on an atom formula is no bell that
  `+validate-bell` takes); after FIN's premise `(∃ a c, bl.fol = C a c)` of `Annot.mean` and RN1's follow-up on
  `MeanFrames.hot` it is `hotE_of_cell` (proved here: from the cell formula, `EnvOK.bell`, and the need in `N`).
* `oracleAtA_constE`: the oracle premise of (LAW-IN) (`OracleOAt (Stands lib N')`), CUT TO THE SET (`gate`,
  `lemmas/RunS/RunGate.lean`), is the oracle of the law over answers at the constant answers, at the instance.
* **`lawInF_of_finAtA`**, **`lawInMono_of_finMonoAtA`**: the bridge.  The law over answers is read at the cut
  oracle; the run with the cut oracle returns (the reference does), so it is the run with the oracle
  (`execEntry_mono`).
* **`naryLawIn`**, **`monoLawIn`**: the two named inputs of `BwdLawInF.lean` as theorems, from `CodeOK` at every
  library and `HotE`.
* `QRet.naryBornL_contractBwdH`, `QRet.monoBornL_contractBwdH`: the backward clauses from the births with `hL`
  discharged; named input left: `HotE` alone.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}
variable {lib : Lib} {N : Needs}

/-! ## 1. The two instances -/

/-- **The finer instance** (`BwdBlurStand.lean`): the four laws of `standT`. -/
theorem blurStand (lib : Lib) (N : Needs) : BlurAt (standT lib N) blurFrame (Stands lib N) :=
  ⟨standT_law, fun _ _ _ ht h => Stands.push_stop ht h, fun _ _ h => standT_same h, fun _ _ h => Stands.tail h⟩

/-- What the law of the bridge reads of a frame of a trace register: whether it stands for a frame of `+mink`, and
its coarse blur. -/
def standE (lib : Lib) (N : Needs) (f : Frame) : Prop × Frame := (∃ m, FrameRel lib N f m, blurFrame f)

theorem Stands.cons_iff {f : Frame} {t : Trace} :
    Stands lib N (f :: t) ↔ (∃ m, FrameRel lib N f m) ∧ Stands lib N t := by
  constructor
  · rintro ⟨tm, htm⟩
    cases htm with
    | cons h1 h2 => exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨tm, htm⟩⟩
    exact ⟨m :: tm, Forall2.cons hm htm⟩

/-- **Law `same`** at `standE`. -/
theorem standE_same : ∀ {t t' : Trace}, t.map (standE lib N) = t'.map (standE lib N) →
    (Stands lib N t ↔ Stands lib N t')
  | [], [], _ => Iff.rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: t, b :: t', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have e : (∃ m, FrameRel lib N a m) = (∃ m, FrameRel lib N b m) := congrArg Prod.fst h.1
    rw [Stands.cons_iff, Stands.cons_iff, e, standE_same h.2]

/-- **The instance of the bridge.** -/
theorem blurStandE (lib : Lib) (N : Needs) : BlurAt (standE lib N) blurFrame (Stands lib N) :=
  ⟨fun _ _ h => congrArg Prod.snd h, fun _ _ _ ht h => Stands.push_stop ht h, fun _ _ h => standE_same h,
   fun _ _ h => Stands.tail h⟩

/-- Alike under `standE`, alike under the coarse blur (the law on traces). -/
theorem standE_lawT {t t' : Trace} (h : t.map (standE lib N) = t'.map (standE lib N)) :
    t.map blurFrame = t'.map blurFrame :=
  BlurAt.lawT (blurStandE lib N) h

/-! ## 2. The node facts at `standE` -/

theorem standE_of {f g : Frame} (hf : ∃ m, FrameRel lib N f m) (hg : ∃ m, FrameRel lib N g m)
    (hb : blurFrame f = blurFrame g) : standE lib N f = standE lib N g :=
  Prod.ext (propext ⟨fun _ => hg, fun _ => hf⟩) hb

/-- `+mack` of the trap `[[1 n] 0]` is `n`. -/
theorem mackRel_one (lib : Lib) (n : Noun) : MackRel lib (C (C (A 1) n) (A 0)) n :=
  ⟨C (A 1) n, A 0, rfl, 1, rfl⟩

/-- **The constant kind**: no input. -/
theorem standE_konst (n trap : Noun) : standE lib N (Tag.meac, n) = standE lib N (Tag.mean, trap) :=
  standE_of ⟨_, FrameRel.meac (mackRel_one lib n)⟩ ⟨_, FrameRel.same rfl⟩ (by rw [bF_meac, bF_mean])

/-- **The cold kind**: no input. -/
theorem standE_cold (S trap : Noun) : standE lib N (Tag.mean, S) = standE lib N (Tag.mean, trap) :=
  standE_of ⟨_, FrameRel.same rfl⟩ ⟨_, FrameRel.same rfl⟩ (by rw [bF_mean, bF_mean])

/-- **The hot kind, THE NAMED HYPOTHESIS of the bridge** (the text of the field `hot` of `MeanFrames` at `standE`):
the frame `[%meaf bell args]` of a deferred `%mean` is read as the frame `[%mean trap]` of the reference, i.e. it
stands for a frame of `+mink`.  It closes by `hotE_of_cell` once the field has the premise of a cell formula. -/
def HotE (lib : Lib) (N : Needs) (env : CallEnv) (code : Bell → Option Nomm) : Prop :=
  ∀ b nd trap vals, env.need b = some nd → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → split nd trap = some vals →
    standE lib N (Tag.meaf, C b.toNoun (listNoun id vals)) = standE lib N (Tag.mean, trap)

/-- A bell with a sock that is not `%void` and a cell formula is a bell that `+validate-bell` takes. -/
theorem bell_valid {b : Bell} (hl : b.less ≠ Sock.void) (hc : ∃ a c, b.fol = C a c) :
    Bell.ofNoun? b.toNoun = some b := by
  obtain ⟨less, fol⟩ := b
  obtain ⟨a, c, rfl⟩ : ∃ a c, fol = C a c := hc
  cases less with
  | void => exact absurd rfl hl
  | mk cp d => exact Bell.ofNoun?_toNoun cp d a c

/-- **The hot kind with the premise of a cell formula** (what closes `HotE` after RN1's follow-up on
`MeanFrames.hot`): from the need of the bell in `N` and a sock that is not `%void` (`EnvOK.bell`). -/
theorem hotE_of_cell {env : CallEnv} (hN : ∀ a nd, env.need a = some nd → N a false = some nd)
    (hv : ∀ a nd, env.need a = some nd → a.less ≠ Sock.void) (b : Bell) (nd : NeedOrd) (trap : Noun)
    (vals : List Noun) (hn : env.need b = some nd) (hc : ∃ a c, b.fol = C a c)
    (hf : SkaModel.Fits b.less trap) (ht : ∃ t, trap = C b.fol t) (hs : split nd trap = some vals) :
    standE lib N (Tag.meaf, C b.toNoun (listNoun id vals)) = standE lib N (Tag.mean, trap) := by
  obtain ⟨t, rfl⟩ := ht
  exact standE_of
    ⟨_, FrameRel.meaf (bell_valid (hv b nd hn) hc) hf rfl (hN b nd hn) hs
      ⟨_, _, _, _, rfl, rfl, fun _ => Iff.rfl, Iff.rfl⟩⟩
    ⟨_, FrameRel.same rfl⟩ (by rw [bF_meaf, bF_mean])

/-- **The node facts at `standE`**: `konst` and `cold` with no input, `hot` the named hypothesis. -/
theorem meanFrames_standE {env : CallEnv} {code : Bell → Option Nomm} (hot : HotE lib N env code) :
    @MeanFrames _ (standE lib N) blurFrame (Stands lib N) (blurStandE lib N) env code :=
  @MeanFrames.mk _ (standE lib N) blurFrame (Stands lib N) (blurStandE lib N) env code
    (fun _ n trap _ _ _ _ => standE_konst n trap) (fun b nd trap vals hn hnb _ hf ht hs => hot b nd trap vals hn hnb hf ht hs)
    (fun _ _ trap S _ _ _ _ _ _ => standE_cold S trap)

/-! ## 3. The oracle of (LAW-IN), cut to the set, is the oracle of the law over answers -/

/-- The likeness of answers at an instance whose outcome function is the coarse one is the coarse likeness. -/
theorem sameAnswer_blurFrame {Q : Type} {bT : Frame → Q} {G : Trace → Prop} (I : BlurAt bT blurFrame G)
    {a b : Option (Tone × σ)} (h : @sameAnswer σ _ blurFrame blurFrame (fun _ => True) blurCoarse a b) :
    @sameAnswer σ Q bT blurFrame G I a b := h

/-- The likeness of outcomes at such an instance is the coarse likeness. -/
theorem blur_blurFrame {Q : Type} {bT : Frame → Q} {G : Trace → Prop} (I : BlurAt bT blurFrame G)
    (r : Option Tone) : @blur Q bT blurFrame G I r = @blur _ blurFrame blurFrame (fun _ => True) blurCoarse r := by
  cases r with
  | none => rfl
  | some t => cases t <;> rfl

/-- **`oracleAtA_const` at the instance of the bridge**: the oracle premise of (LAW-IN), cut to the traces that
stand, at the constant answers and every fuel. -/
theorem oracleAtA_constE {O : Oracle σ} {env : CallEnv} {code : Bell → Option Nomm}
    {ask : Trace → Noun → Bell → Option Tone} {mk0 : Noun → Noun → Option Tone} {N' : Needs}
    (hA : AskOK (gul := gul) env code ask mk0)
    (hO : OracleOAt (gul := gul) (Stands lib N') O code env.need ask mk0)
    (hot : HotE lib N' env code) (n k : Nat) :
    @OracleAtA libS _ σ _ (standE lib N') blurFrame (Stands lib N') (blurStandE lib N')
      (gate (Stands lib N') O) (constAns ask (mkOf mk0)) gul code env n k := by
  haveI I := blurStandE lib N'
  exact
    { args := fun st b nm x vals t r m _ hb hx hv hr hG =>
        gate_same hG (sameAnswer_blurFrame I (hO.args st b nm x vals t r hG hb hx hv hr))
      subj := fun st b nm x t r m _ hb hx hr hG =>
        gate_same hG (sameAnswer_blurFrame I (hO.subj st b nm x t r hG hb hx hr))
      soft := fun st b nm nd x y t r m _ hb hn hx hy hr hG =>
        gate_same hG (sameAnswer_blurFrame I (hO.soft st b nm nd x y t r hG hb hn hx hy hr))
      nok := fun st u f r m _ hr => hO.nok st u f r (by rw [← mkOf_nil mk0 u f]; exact hr)
      trace := gate_trace (fun st b m vals t t' gul hG hG' e =>
        sameAnswer_blurFrame I (hO.trace st b m vals t t' gul hG hG' (standE_lawT e)))
      mean := meanFrames_standE hot
      mono := fun _ _ _ _ _ h => h
      monoN := fun _ _ _ _ _ h => h
      mkTr := fun m t u f => by
        show (mk0 u f).map (Tone.app t) = ((mk0 u f).map (Tone.app [])).map (Tone.app t)
        cases mk0 u f with
        | none => rfl
        | some r => simp [tone_app_nil]
      prod := fun m t x b v hr => hA.prod t x b v hr
      prodN := fun m u f v hr => hA.prodN u f v (by rw [← mkOf_nil mk0 u f]; exact hr)
      tr := fun m b x t t' ht => by
        rw [blur_blurFrame I, blur_blurFrame I]
        exact hA.tr b x t t' (standE_lawT ht)
      frm := fun b k trap => rfl
      pure := fun _ m b nb hpb hb x hx t r hr => hA.pure b nb hpb hb x hx t r hr
      sure := fun m b ned hn hns _ nb hb x hx hp t r hr => hA.sure b ned hn hns nb hb x hx hp t r hr
      read := fun _ m b nb hb x hx z a hz hza t r hr => hA.read b nb hb x hx z a hz hza t r hr }

/-- The cut oracle answers less than the oracle. -/
theorem gate_le (G : Trace → Prop) (O : Oracle σ) : OracleLe (gate G O) O :=
  ⟨fun st a m vals t gul r h => gate_call_le O st a m vals t gul r h, fun _ _ _ _ _ h => h⟩

/-- **The step back from the cut oracle**: a run of the straight with the cut oracle that is alike to an outcome
that is there is the run with the oracle. -/
theorem exec_ungate {G : Trace → Prop} {O : Oracle σ} {st : σ} {str : Straight TM} {vals : List Noun}
    {trace : Trace} {ref : Option Tone} (hr : ref.isSome = true)
    (h : blur ((execEntry libT (gate G O) st str vals trace gul).map (·.1)) = blur ref) :
    blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur ref := by
  have hs : (execEntry libT (gate G O) st str vals trace gul).isSome = true := by
    have := blur_isSome h
    rw [hr, Option.isSome_map] at this
    exact this
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 hs
  rw [execEntry_mono (gate_le G O) str st vals trace gul r hr']
  rw [hr'] at h
  exact h

/-! ## 4. The bridge -/

/-- **(LAW-IN) by arguments, in the ruled form, from the law over answers at the instance `standE`.** -/
theorem lawInF_of_finAtA {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm} {str : Straight TM}
    (hot : ∀ N', N ≤ N' → HotE libT N' env code)
    (hA : ∀ (N' : Needs) (ans : CallAns),
      @FinAtA libS _ _ (standE libT N') blurFrame (Stands libT N') (blurStandE libT N') ans env code b nm str gul) :
    LawInF env N code b nm str gul := by
  intro subj vals hb hs
  by_cases hfall : IsFall env.need b str subj vals
  · exact Or.inl hfall
  refine Or.inr fun {σ} N' O st trace ask mk0 hN hst hAsk hO hF hr => ?_
  rcases hA N' (constAns ask (mkOf mk0)) subj vals hb hs with h | h
  · exact absurd h hfall
  have e := nommA_const libT gul ask (mkOf mk0) nm (depth nm + 1) (Nat.lt_succ_self _) trace subj
  have h1 := h (gate (Stands libT N') O) st trace (depth nm + 1) hst (oracleAtA_constE hAsk hO (hot N' hN) _ _) hF
    (by rw [e]; exact hr)
  rw [e, blur_blurFrame, blur_blurFrame] at h1
  exact exec_ungate hr h1

/-- **(LAW-IN) by subject from the law over answers at the instance `standE`.** -/
theorem lawInMono_of_finMonoAtA {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {str : Straight TM}
    (hot : ∀ N', N ≤ N' → HotE libT N' env code)
    (hA : ∀ (N' : Needs) (ans : CallAns),
      @FinMonoAtA libS _ _ (standE libT N') blurFrame (Stands libT N') (blurStandE libT N') ans env code nm str gul) :
    LawInMono env N code nm str gul := by
  intro σ N' O st trace subj ask mk0 hN hst hAsk hO hF hr
  have e := nommA_const libT gul ask (mkOf mk0) nm (depth nm + 1) (Nat.lt_succ_self _) trace subj
  have h1 := hA N' (constAns ask (mkOf mk0)) (gate (Stands libT N') O) st trace subj (depth nm + 1) hst
    (oracleAtA_constE hAsk hO (hot N' hN) _ _) hF (by rw [e]; exact hr)
  rw [e, blur_blurFrame, blur_blurFrame] at h1
  exact exec_ungate hr h1

/-- The hypothesis `hbl` of the ladder by arguments (`BwdFinA.lean`) at an instance whose outcome function is the
coarse one. -/
theorem hbl_blurFrame {Q : Type} {bT : Frame → Q} {G : Trace → Prop} (I : BlurAt bT blurFrame G)
    (r r' : Option Tone) (h : blurO blurFrame r = blurO blurFrame r') :
    @blur Q bT blurFrame G I r = @blur Q bT blurFrame G I r' := by
  rw [blur_blurFrame I, blur_blurFrame I, ← blurO_coarse]
  exact h

/-! ## 5. The two named inputs of `BwdLawInF.lean`, as theorems -/

/-- **`NaryLawIn` IS A THEOREM**, from `CodeOK` at every library and the named hypothesis `HotE` (per
environment of the birth, at every library and every finer table of needs). -/
theorem naryLawIn {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hot : ∀ (env : CallEnv), (∀ a nd, env.need a = some nd → need a = some nd) →
      ∀ (lib' : Lib) (N' : Needs), N ≤ N' → HotE lib' N' env code) :
    NaryLawIn (gul := gul) N need code b nm str := by
  intro env snd sf keep was prev topB out hle hen hsr hcl hm hstr hOw lib'
  haveI : Comp.LibAt lib' := ⟨⟩
  subst hstr
  refine lawInF_of_finAtA (libS := lib') (fun N' hN => hot env hle lib' N' hN) (fun N' ans => ?_)
  haveI I := blurStandE lib' N'
  exact finAtA_of_member (libS := lib') (hbl_blurFrame I) env snd code b nm (hc lib') (hen lib') (hsr lib') hcl hm
    hOw

/-- **`MonoLawIn` IS A THEOREM**, from the same. -/
theorem monoLawIn {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hot : ∀ (env : CallEnv), (∀ a nd, env.need a = some nd → need a = some nd) →
      ∀ (lib' : Lib) (N' : Needs), N ≤ N' → HotE lib' N' env code) :
    MonoLawIn (gul := gul) N need code nm str := by
  intro env snd hle hen hu lib'
  haveI : Comp.LibAt lib' := ⟨⟩
  intro σ
  exact lawInMono_of_finMonoAtA (libS := lib') (fun N' hN => hot env hle lib' N' hN) (fun N' ans => by
    haveI I := blurStandE lib' N'
    intro σ'
    exact finMonoAtA (libS := lib') (ans := ans) env snd code nm (hc lib') (hen lib') hu)

end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **THE NAMED HYPOTHESIS of the backward clauses at a state of the pokes**: `HotE` at every environment below
the ghost table of needs, every library, every table of needs above the needs of the state. -/
def HotJ (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) : Prop :=
  ∀ (env : CallEnv), (∀ a nd, env.need a = some nd → need a = some nd) →
    ∀ (lib' : Lib) (N' : Needs), N ≤ N' → HotE lib' N' env code

/-- **The backward clause of an entry by subject at the pokes of the instance**: `hL` of
`monoBornL_contractBwdF` discharged.  Named input left: `HotJ`. -/
theorem monoBornL_contractBwdH (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (hB : ∀ gul, MonoBornL st Q b s gul)
    (hH : HotJ (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q)
      (realOf st.long.code))
    {x : Noun} (hx : SkaModel.Fits b.less x) :
    ContractBwdG libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol [x] s :=
  monoBornL_contractBwdF A0 hsoft hW hWN hF hI hQ hcb hB
    (fun _ => monoLawIn (fun lib' => (hI.invK lib').codeOKS.toCodeOK) hH) hx

/-- **The backward clause of an entry by arguments from its birth, at the pokes of the instance**: `hL` of
`naryBornL_contractBwdF` discharged.  Named input left: `HotJ`. -/
theorem naryBornL_contractBwdH (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF' : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nmc : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nmc)
    (hB : ∀ gul, NaryBornL st Q b s gul)
    (hH : HotJ (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q)
      (realOf st.long.code))
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x) (hs : split s.need x = some vals) :
    ContractBwdG libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol vals s :=
  naryBornL_contractBwdF A0 hsoft hW hWN hF' hI hQ hcb hB
    (fun _ _ => naryLawIn (fun lib' => (hI.invK lib').codeOKS.toCodeOK) hH) hx hs

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.blurStand
#print axioms Formalization.SkaModel.RunSpec.blurStandE
#print axioms Formalization.SkaModel.RunSpec.hotE_of_cell
#print axioms Formalization.SkaModel.RunSpec.meanFrames_standE
#print axioms Formalization.SkaModel.RunSpec.oracleAtA_constE
#print axioms Formalization.SkaModel.RunSpec.lawInF_of_finAtA
#print axioms Formalization.SkaModel.RunSpec.lawInMono_of_finMonoAtA
#print axioms Formalization.SkaModel.RunSpec.naryLawIn
#print axioms Formalization.SkaModel.RunSpec.monoLawIn
#print axioms Formalization.SkaModel.QRet.monoBornL_contractBwdH
#print axioms Formalization.SkaModel.QRet.naryBornL_contractBwdH
