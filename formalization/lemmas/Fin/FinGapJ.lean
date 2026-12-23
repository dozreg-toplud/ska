import lemmas.Bwd.BwdGhostL
import lemmas.Fin.FinGapTop
import lemmas.Fin.FinRetPre
import lemmas.Fin.FinSoftStatic
import lemmas.Total.SoftRetFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Sound` and `Gap` of the instance at the JOINT invariant (track FIN, run nineteen: the restatement)

`lemmas/Fin/FinGapC.lean` and `FinGapTop.lean` state the invariant of the assembly (`InvG`), the two named
hypotheses on the code of a cache entry (`NaryCode`, `MonoCode`) and the tops (`soundG`, `gapG`, `soundGX`,
`gapGX`) at ONE library and ONE scry gate.  The contract (`lemmas/Ska/Contract.lean`) quantifies the gate inside,
and its backward half is proved through other libraries, so `NaryCode` / `MonoCode` at one gate cannot be proved.
The ruling (2026-12-23): the invariant of the top is the joint one, and the hypotheses on the code stand at the
births that both halves of the contract take.  This file is that restatement, above the backward track's
`lemmas/Bwd/BwdGhostJ.lean` and `BwdGhostL.lean`, whose definitions it uses as they are:

* `InvGL lib pk st := InvJ st ∧ ReadStTJ st ∧ ∃ Q, GhostJ pk st Q ∧ GhostCon lib pk st Q`: the proved parts at
  every library and gate (`InvJ`, `lemmas/Bwd/BwdInvJ.lean`), (GK-READ-T) at every library and gate (`ReadStTJ`,
  `BwdGhostL.lean`), ONE ghost table at every library and gate (`GhostJ`), and the contract of its entries
  (`GhostCon`, `FinGapC.lean`, which names no gate).
* The named hypotheses are the backward track's `NaryCodeL lib pk`, `MonoCodeL lib pk` (`BwdGhostJ.lean`): an
  entry BORN at a state (`∀ gul, NaryBornL st Q b s gul`, `∀ gul, MonoBornL ..`) satisfies `BellContractAt` at
  the needs the poke answers with.  NAMED, NOT PROVED.  Owners: this track forward, the backward track backward,
  over RN1's law.
* `ghostCon_stepL`, `pokeStepsGL`: the clause (k) behind a poke and `PokeSteps` at `InvGL`, from the backward
  track's THEOREM `ghostKeepsLT`, the wrapper `needKeepsJ` and `pokeKeepsJ`.
* `direCode_of_conL`, `fullCode_of_conL`: the two code clauses at the cache entry, at `InvGL`.
* `soundGL`, `gapGL`, `soundGXL`, `gapGXL`: the tops.  No gate in their statements, so the five entries
  `soundG`, `soundGX`, `ghostKeepsG`, `gapG`, `gapGX` of `lemmas/RunS/DEFAULT-GATE.txt` have no twin here.
* `optStepGXL`: the distance (OPT) at `InvGL` and one more state predicate, from `CacheOpt`: track OPT's
  `optStepGX` (`lemmas/Opt/OptStepInst.lean`) with the invariant replaced; its proof reads only OPT's generic
  `optStep_of_straight` and `optAt_of_cache`.  It is here so that `lemmas/Opt/GapOpt.lean` can follow by a change
  of names.

**The soft return is no binder of the tops.**  `hsoft : SoftRetX ..` (asked at every library by `pokeKeepsJ` and
`ghostKeepsLT`) is the totality track's THEOREM `softRetX_of` (`lemmas/Total/SoftRetFold.lean`) from `SoftPre`,
`WalkPreN` and half 2a, and half 2a is the THEOREM `retPre2a` below: `retPre_s3` (`lemmas/Fin/FinRetPre.lean`)
at the three facts of the state behind `+coerce-lazy` (`reqSh_s3`, `reqNodes_s3`, `reqNorm_s3`,
`lemmas/Fin/FinSoftStatic.lean`).  So the tops take NOTHING in the place of `hsoft` and of `hF : FinishOpt`:
* no binder since run twenty: `Total.SoftPre`, the facts before a soft call, is the theorem `RunSpec.softPre`,
  `lemmas/Fin/FinSoftStatic.lean`, passed inside; `FinishOpt` is `finishOpt_of_softPre` of it;
* no binder since run twenty-three: the named premise `RetGapS3` (the facts of the structure `RetGap` at `s3`
  under the hypotheses of `SoftPre`) is DELETED with the structure.  Its last two fields are theorems of the
  walk track: `norm` by `run_reqNorm` and `run_entNorm` (the fields `rnorm`, `enorm` of `S1All`, through
  `reqNorm_s3`), `epi` by the field `epi` of `CallShape` (`StOK.epiShape`), read in `retPre_of_preR`.
`softRetX_all` is the passage: from `WalkPreN` alone.

**What the tops take, each with its owner.**  `gapGXL`: `hd0`, `hpm`, `hls`, `hlf`, `hmf` (the pill link); `hhe`,
`hrf` (facts of the instance's `env`); `hW`, `hWN` (RN1); `hC : NaryCodeL`, `hCM : MonoCodeL`; `hX`, `hXf`,
`hX0`, `hO` (track OPT).

The old statements stay in `FinGapC.lean` / `FinGapTop.lean` until `lemmas/Opt/GapOpt.lean` reads these.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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

/-! ## 1. The soft return: a theorem from the walk premise at mono `|` -/

/-- **HALF 2a OF (SOFT-RET) IS A THEOREM** (run twenty-three): at the state `s3` behind `+coerce-lazy` of a
`%done` compile (the hypotheses of `Total.SoftPre`), every open call has `RetPre`: the text that the totality
track's `softRet_of` / `softRetX_of` take as `h2a`, word for word.  `retPre_s3` at the three facts of `s3` that
the walk gives under the statics: (REQ-SHAPE) (`reqSh_s3`), the nodes of the recorded requests pairwise apart
(`reqNodes_s3`), their needs normal (`reqNorm_s3`).  Until this run the last was the named premise `RetGapS3`,
with (EPI-SHAPE); both are deleted. -/
theorem retPre2a :
    ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
      (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
      EnvStat env (Comp.sndOf code) → (∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) →
      Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
      runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      Total.PreOptN nex s1 →
      collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
      coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
      ∀ x e, HoonMap.get s3.soft x = some e → RetPre s3.g x e :=
  fun env code nm nex s1 cape nedF g2 s3 hst hno hsof hh hc ha hrun hpre hcol hco =>
    retPre_s3 RunSpec.softPre env code nm nex s1 cape nedF g2 s3 hst hno hsof hh hc ha hrun hpre hcol hco
      (reqSh_s3 hst hno hc hrun hcol hco) (reqNodes_s3 hst hno hc hrun hcol hco)
      (reqNorm_s3 hst hno hc hrun hco)

/-- **The soft return at every library**, from the walk premise at mono `|` alone: the totality track's
`softRetX_of` at the facts before a soft call (`RunSpec.softPre`) and half 2a (`retPre2a`), both theorems. -/
theorem softRetX_all {R : Type} (hWN : WalkPreN) (fS : SccFuel M) :
    ∀ lib' : Lib, SoftRetX M R lib' fS :=
  fun lib' => Total.softRetX_of RunSpec.softPre hWN retPre2a lib' fS

/-! ## 2. The invariant and the step -/

/-- **The invariant of the assembly on states, at every library and gate**: the proved parts, (GK-READ-T), one
ghost table, and the contract of its entries. -/
def InvGL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) : Prop :=
  InvJ st ∧ ReadStTJ st ∧ ∃ Q, GhostJ pk st Q ∧ GhostCon lib pk st Q

/-- `InvGL` gives the joint invariant. -/
theorem InvGL.invJ {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    (h : InvGL lib pk st) : InvJ st := h.1

/-- **The clause (k) behind a `%dire` or a `%full` poke, at the joint forms**: an old entry keeps its contract by
(NEED-KEEPS), a new one gets it from (NARY-CODE) / (MONO-CODE) at the state behind. -/
theorem ghostCon_stepL {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hC : NaryCodeL lib pk) (hCM : MonoCodeL lib pk) (hM' : InvJ st')
    (hc : GhostCon lib pk st Q) (hle : SkaModel.needOf pk st ≤ SkaModel.needOf pk st') (hQ' : GhostJ pk st' Q')
    (hb : ∀ b s, Q' b = some s → Q b = some s ∨ ∀ gul, NaryBornL st' Q' b s gul)
    (hm : ∀ b s, Treap.get st'.cache.mono b = some s →
      Treap.get st.cache.mono b = some s ∨ ∀ gul, MonoBornL st' Q' b s gul) :
    GhostCon lib pk st' Q' where
  con := fun b s h => by
    rcases hb b s h with h1 | h1
    · exact SlackContract.needs_le hle (hc.con b s h1)
    · exact hC st' Q' hM' hQ' b s h h1
  conM := fun b s h => by
    rcases hm b s h with h1 | h1
    · exact SlackContract.needs_le hle (hc.conM b s h1)
    · exact hCM st' Q' hM' hQ' b s h h1

/-- The joint ghost table behind a poke that only adds answers: `ghostAt_step` at every library and gate. -/
theorem ghostJ_step {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hQ : GhostJ pk st Q)
    (hle : SkaModel.needOf pk st ≤ SkaModel.needOf pk st') (hT : GhostTabJ st' Q')
    (hk : ∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) :
    GhostJ pk st' Q' := fun lib' gul => by
  haveI : Comp.LibAt lib' := ⟨⟩
  exact ghostAt_step (libS := lib') (gul := gul) (hQ lib' gul) hle (hT lib' gul) hk

/-- The joint ghost table behind a `%fast` poke: `ghostAt_fast` at every library and gate. -/
theorem ghostJ_fast {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hQ : GhostJ pk st Q) (hT : GhostTabJ st' Q')
    (hk : Q' = (fun _ => none) ∨ (Q' = Q ∧ SkaModel.needOf pk st' = SkaModel.needOf pk st)) :
    GhostJ pk st' Q' := fun lib' gul => by
  haveI : Comp.LibAt lib' := ⟨⟩
  exact ghostAt_fast (libS := lib') (gul := gul) (hQ lib' gul) (hT lib' gul) hk

/-- **`PokeSteps` of the instance at `InvGL`.**  The step of the ghost table is the backward track's
`ghostKeepsLT`, (NEED-KEEPS) is `needKeepsJ`, the joint invariant is kept by `pokeKeepsJ`. -/
theorem pokeStepsGL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    PokeSteps (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) where
  dire := fun st b m p st' hI hp => by
    obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hT, hR', hk, hb, hm⟩ :=
      (ghostKeepsLT A0 hrf hsoft hW hWN hF).dire st Q b m p st' hJ hQ hR hp
    have hle := (needKeepsJ A0 hrf (hsoft libT) hW hWN hF).dire st b m p st' hJ hp
    have hJ' := (pokeKeepsJ A0 hrf hsoft hW hWN hF _).dire st b m p st' hJ hp
    have hA' := ghostJ_step hQ hle hT hk
    exact ⟨⟨hJ', hR', Q', hA', ghostCon_stepL hC hCM hJ' hc hle hA' hb hm⟩, hle⟩
  full := fun st s f p st' hI hp => by
    obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hT, hR', hk, hb, hm⟩ :=
      (ghostKeepsLT A0 hrf hsoft hW hWN hF).full st Q s f p st' hJ hQ hR hp
    have hle := (needKeepsJ A0 hrf (hsoft libT) hW hWN hF).full st s f p st' hJ hp
    have hJ' := (pokeKeepsJ A0 hrf hsoft hW hWN hF _).full st s f p st' hJ hp
    have hA' := ghostJ_step hQ hle hT hk
    exact ⟨⟨hJ', hR', Q', hA', ghostCon_stepL hC hCM hJ' hc hle hA' hb hm⟩, hle⟩

/-- **`InvGL` at the empty state.** -/
theorem invGL_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (lib : Lib) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    InvGL (M := M) (H := H) lib (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) :=
  ⟨invJ_emptyN hot, readStTJ_of_empty (fun b => by simp [emptyN, Treap.get_empty]), _,
    ghostJ_emptyN A0 env fold frozen opt hot, ghostCon_emptyN A0 lib env fold frozen opt hot⟩

/-- **A `%fast` poke keeps `InvGL`.** -/
theorem fastKeepsGL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {r : Bool} {q : Noun} {p : Prod TM}
    (hI : InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast r q) = some (p, st')) :
    InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' := by
  obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
  obtain ⟨Q', ⟨hT, hR'⟩, hk⟩ := (ghostKeepsLT A0 hrf hsoft hW hWN hF).fast st Q r q p st' hJ hQ hR hp
  refine ⟨fastKeepsJ A0 _ hJ hp, hR', Q', ghostJ_fast hQ hT hk, ghostCon_fast hc hk ?_⟩
  rcases Total.fast_needOf A0 env fold frozen _ hp with h1 | ⟨h1, h2⟩
  · left
    intro b
    rw [h1]
    simp [dropCache, Treap.get_empty]
  · exact Or.inr ⟨by rw [h1], h2⟩

/-! ## 3. The two code clauses at the cache entry -/

/-- **`dire_code` at the cache entry is the clause (k) of the ghost table**, at `InvGL` (`direCode_of_con`). -/
theorem direCode_of_conL {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (ho : OptInvX M Total.Regs libT) (hMO : MemberOpt)
    (hs : PokeSteps (pokeSF A (optArm passesH)) (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH)))) :
    DireCode libT (pokeSF A some) (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH))) := by
  intro st b m p st' hI hp
  simp only [pokeSF] at hp
  cases hcs : compileStepF A some st b m with
  | none => rw [hcs] at hp; cases hp
  | some q =>
    obtain ⟨c, st0⟩ := q
    rw [hcs] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hN := (hI.1.at (Noun.atom 0)).n
    obtain ⟨c', hc'⟩ := Opt.QRetO.step_ret hA hsoft ho hMO hN hcs
    have hp' : pokeSF A (optArm passesH) st (Ovum.dire b m) = some (Prod.ir b c' (Noun.atom 0), st0) := by
      simp only [pokeSF, Opt.compileStepF_join hcs hc', Option.map_some]
    obtain ⟨hM', hR', Q', hQ', hc0⟩ := (hs.dire st b m _ st0 hI hp').1
    have hE := Opt.QRetO.step_entry hA hN.inv hcs
    refine ⟨b, c, Noun.atom 0, rfl, SlackContract.needs_le (needOf_opt_le st0) ?_⟩
    cases m with
    | false => exact hc0.con b c ((hQ' libS (Noun.atom 0)).sub b c hE)
    | true => exact hc0.conM b c hE

/-- **`full_code` at the cache entry is the clause (k)**, at `InvGL` (`fullCode_of_con`). -/
theorem fullCode_of_conL {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A)
    (hj : ∀ j h b, A.jetRoot j h b = none)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (ho : OptInvX M Total.Regs libT) (hMO : MemberOpt)
    (hs : PokeSteps (pokeSF A (optArm passesH)) (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH))))
    (hscan : ∀ (st : StX M H) s f r, InvGL libT (pokeSF A (optArm passesH)) st →
      A.skaPoke s f st.long st.jets st.hot = some r →
      InvXN (M := M) (H := H) libT RGN ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H))
    (hroot : ∀ (st : StX M H) s f r, InvGL libT (pokeSF A (optArm passesH)) st →
      A.skaPoke s f st.long st.jets st.hot = some r → r.1.fol = f ∧ SkaModel.Fits r.1.less s) :
    FullCode libT (pokeSF A some) (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH))) := by
  intro st s f p st' hI hp
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  rw [hj] at hp
  obtain ⟨q, hcs, hp2⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨c, st0⟩ := q
  simp only [Prod.mk.injEq] at hp2
  obtain ⟨rfl, rfl⟩ := hp2
  have hN1 := hscan st s f r hI hk
  obtain ⟨c', hc'⟩ := Opt.QRetO.step_ret hA hsoft ho hMO hN1 hcs
  have hp' : pokeSF A (optArm passesH) st (Ovum.full s f) = some (Prod.ir r.1 c' r.2.2.2, st0) := by
    simp only [pokeSF, hk, Option.bind_some, hj, Opt.compileStepF_join hcs hc', Option.map_some]
  obtain ⟨hM', hR', Q', hQ', hc0⟩ := (hs.full st s f _ st0 hI hp').1
  have hm : Treap.get st0.cache.mono r.1 = some c := Opt.QRetO.step_entry hA hN1.inv hcs
  obtain ⟨hfol, hfit⟩ := hroot st s f r hI hk
  have hcon := SlackContract.needs_le (needOf_opt_le st0) (hc0.conM r.1 c hm) s hfit [s] rfl
  rw [hfol] at hcon
  have hone := (hM'.at (Noun.atom 0)).w.one r.1 c hm
  exact ⟨r.1, c, r.2.2.2, rfl, hone.2, hone.1, hcon.1, hcon.2⟩

/-! ## 4. The tops -/

/-- **`Sound` of the instance at `InvGL` and one more state predicate `X`** that the two pokes keep by itself
(`hX`); (OPT) is asked at that invariant (`hO`).  `soundGX` at the joint invariant, the soft return by
`softRetX_all`. -/
theorem soundGXL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hO : OptStep libT (armsI A0 env fold frozen)
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) := by
  have hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX := softRetX_all hWN sccFuelX
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  have hs := pokeStepsGL A0 hrf hsoft hW hWN hF hC hCM
  have hd := (direCode_of_conL (stepArms_I A0 env fold frozen) (hsoft libT) (optInvX_of_walkPre hW (hsoft libT))
    (memberOpt_of hWN hF) hs).imp
    (Inv' := fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)
    (fun st h => h.1)
  have hf := (fullCode_of_conL (stepArms_I A0 env fold frozen) (armsI_jetRoot A0 env fold frozen) (hsoft libT)
    (optInvX_of_walkPre hW (hsoft libT)) (memberOpt_of hWN hF) hs
    (fun st s f r hI hk =>
      ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N (hI.1.at (A 0)).n.inv hk, (hI.1.at (A 0)).n.nary⟩)
    (fun st s f r hI hk => scanArmX_root (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
      (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) (hI.1.at (A 0)).ps.invP.invK.invB hk)).imp
    (Inv' := fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)
    (fun st h => h.1)
  exact sound_of_parts (pokeSteps_and hs hX) (hO hd hf).1 (hO hd hf).2

/-- **`Assembly.Gap` over a bridge at `InvGL` and one more state predicate `X`**: `gapGX` at the joint invariant.
`X` is kept by the two pokes (`hX`) and by a `%fast` poke (`hXf`) from `X` alone, and holds at the empty state
(`hX0`); (OPT) is asked at the stronger invariant (`hO`). -/
theorem gapGXL (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hXf : ∀ st r q p st', X st →
      (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st (Ovum.fast r q) = some (p, st') → X st')
    (hX0 : X (emptyN hot))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (fun st =>
        InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) where
  pokeModel := hpm
  contract := sound_bridge B (soundGXL A0 hrf hW hWN hC hCM hX hO)
  halting := halting_of B (fun st s f₁ f₂ hI =>
    fullAnswersJ A0 hhe hrf (softRetX_all hWN sccFuelX libT) hW st s f₁ f₂ hI.1.1)
  invStart := invStart_of B hd0 ⟨invGL_emptyN A0 libT env fold frozen _ hot, hX0⟩
  invKept := invKept_of B (fun st r q p st' hI hp =>
    ⟨fastKeepsGL A0 hrf (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) hI.1 hp,
      hXf st r q p st' hI.2 hp⟩)
  libSlam := hls
  libFormat := hlf
  mookFormat := hmf

/-- **`Sound` of the instance at `InvGL`** (no further state predicate): `soundG` at the joint invariant. -/
theorem soundGL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) := by
  have hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX := softRetX_all hWN sccFuelX
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  have hs := pokeStepsGL A0 hrf hsoft hW hWN hF hC hCM
  have hd := direCode_of_conL (stepArms_I A0 env fold frozen) (hsoft libT) (optInvX_of_walkPre hW (hsoft libT))
    (memberOpt_of hWN hF) hs
  have hf := fullCode_of_conL (stepArms_I A0 env fold frozen) (armsI_jetRoot A0 env fold frozen) (hsoft libT)
    (optInvX_of_walkPre hW (hsoft libT)) (memberOpt_of hWN hF) hs
    (fun st s f r hI hk =>
      ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N (hI.1.at (A 0)).n.inv hk, (hI.1.at (A 0)).n.nary⟩)
    (fun st s f r hI hk => scanArmX_root (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
      (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) (hI.1.at (A 0)).ps.invP.invK.invB hk)
  exact sound_of_parts hs (hO hd hf).1 (hO hd hf).2

/-- **`Assembly.Gap` over a bridge at `InvGL`**: `gapG` at the joint invariant. -/
theorem gapGL (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) where
  pokeModel := hpm
  contract := sound_bridge B (soundGL A0 hrf hW hWN hC hCM hO)
  halting := halting_of B (fun st s f₁ f₂ hI =>
    fullAnswersJ A0 hhe hrf (softRetX_all hWN sccFuelX libT) hW st s f₁ f₂ hI.1)
  invStart := invStart_of B hd0 (invGL_emptyN A0 libT env fold frozen _ hot)
  invKept := invKept_of B (fun st r q p st' hI hp =>
    fastKeepsGL A0 hrf (softRetX_all hWN sccFuelX) hW hWN (finishOpt_of_softPre RunSpec.softPre) hI hp)
  libSlam := hls
  libFormat := hlf
  mookFormat := hmf

/-! ## 5. The distance (OPT) at the joint invariant -/

/-- **The distance (OPT) of the instance at `InvGL` and one more state predicate**, from `CacheOpt` at the states
with both: track OPT's `optStepGX` with the invariant replaced (its proof reads OPT's `optStep_of_straight` and
`optAt_of_cache`, which are generic in the invariant). -/
theorem optStepGXL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hW : WalkPre) (hWN : WalkPreN)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hCO : ∀ st, InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st →
      Opt.QRetO.CacheOpt libT st) :
    OptStep libT (armsI A0 env fold frozen)
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) := by
  have hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX := softRetX_all hWN sccFuelX
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  have hsX := pokeSteps_and (pokeStepsGL A0 hrf hsoft hW hWN hF hC hCM) hX
  exact Opt.QRetO.optStep_of_straight hsX
    (Opt.QRetO.optAt_of_cache (stepArms_I A0 env fold frozen) (hsoft libT) (optInvX_of_walkPre hW (hsoft libT))
      (memberOpt_of hWN hF) (fun st hI => (hI.1.1.at (A 0)).n) hsX
      (fun st s f r hI hk =>
        ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N (hI.1.1.at (A 0)).n.inv hk, (hI.1.1.at (A 0)).n.nary⟩)
      (fun st hI b c hm => ((hI.1.1.at (A 0)).w.one b c hm).2) hCO)

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.retPre2a
#print axioms Formalization.SkaModel.QRet.softRetX_all
#print axioms Formalization.SkaModel.QRet.ghostCon_stepL
#print axioms Formalization.SkaModel.QRet.pokeStepsGL
#print axioms Formalization.SkaModel.QRet.invGL_emptyN
#print axioms Formalization.SkaModel.QRet.fastKeepsGL
#print axioms Formalization.SkaModel.QRet.direCode_of_conL
#print axioms Formalization.SkaModel.QRet.fullCode_of_conL
#print axioms Formalization.SkaModel.QRet.soundGXL
#print axioms Formalization.SkaModel.QRet.gapGXL
#print axioms Formalization.SkaModel.QRet.soundGL
#print axioms Formalization.SkaModel.QRet.gapGL
#print axioms Formalization.SkaModel.QRet.optStepGXL
