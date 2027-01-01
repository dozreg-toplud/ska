import proofs.Sound.Backward.BwdGhostL
import proofs.Sound.Compile.FinGapTop
import proofs.Sound.Compile.FinRetPre
import proofs.Sound.Compile.FinSoftStatic
import proofs.Total.SoftRetFold
import proofs.Total.RetsShapeSt
import proofs.Total.RetsPokeB

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Sound` of the model of the poke, at an invariant that holds at every library and every scry gate

`Sound` (`proofs/Sound/Interpreter/Contract.lean`) says that the pokes keep the invariant, that the needs a `%dire`
answers with only grow, and that the code handed out keeps its contract.  The contract speaks of every scry gate, and
the proof of its backward half (where the code returns, the reference returns the same) runs the code at other
libraries.  A library (`Lib`) is the four things that the models take from hoon.hoon without modelling them.  So the
invariant here is a joint one: its parts hold at every library and every gate.

* `InvGL lib pk st := InvJ st ∧ ReadStTJ st ∧ ∃ Q, GhostJ pk st Q ∧ GhostCon lib pk Total.shapeSt st Q`: the proved parts
  (`InvJ`, `proofs/Sound/Backward/BwdInvJ.lean`), the entries of `sure.cache` in the direction the backward half needs
  (`ReadStTJ`, `BwdGhostL.lean`), one ghost table for all libraries and gates (`GhostJ`; a ghost table is the table of
  straights by arguments from which nothing is removed, `proofs/Sound/Compile/FinGhostTab.lean`), and the contract of its
  entries (`GhostCon`), at the table of shapes of the state (`Total.shapeSt`, `proofs/Total/RetsShapeSt.lean`).
* The two tables of shapes of `Sound` are `Total.retsSt` (the reader of `rets.cache`) and `Total.shapeSt`.  What
  the proofs here take of them is the structure `TabLaws`: the six table clauses of `PokeSteps` at the joint
  invariant, the cover of the code table, that the table does not read `reg.jets`, and (GK-TAB).
* The hypotheses of this file are `NaryCodeL lib pk tab`, `MonoCodeL lib pk tab` (`proofs/Sound/Backward/BwdGhostJ.lean`):
  an entry made at a state satisfies `BellContractAt` at the needs the poke answers with.  Both are theorems at the
  pokes of the model, in two halves: forward `naryCodeFwdL`, `monoCodeFwdL` (`proofs/Sound/Compile/FwdCode.lean`),
  backward `naryCodeBwdL`, `monoCodeBwdL` (`proofs/Sound/Backward/BwdToneCode.lean`).
  `proofs/Sound/MainTheorem.lean` puts them in.
* `ghostCon_stepL`, `pokeStepsGL`: the contract of the entries behind a poke, and `PokeSteps` at `InvGL`, from the
  theorems `ghostKeepsLT`, `needKeepsJ`, `pokeKeepsJ` and the laws of the two tables.
* `direCode_of_conL`, `fullCode_of_conL`: the two code clauses of `Sound` at the cache entry, before `+optimize`.
* `optStepGXL`: the same two clauses at the optimized code, at `InvGL` and one more state predicate, from `CacheOpt`.
* `soundGXL`: `Sound` at `InvGL` and that state predicate.
* `softRetX_all`: `+soft-done` returns at every `%done` compile of a member (`SoftRetX`), from `WalkPreN` alone.  It uses
  `softRetX_of` (`proofs/Total/SoftRetFold.lean`), `RunSpec.softPre` (`proofs/Sound/Compile/FinSoftStatic.lean`) and
  the theorem `retPre2a` below: `retPre_s3` (`proofs/Sound/Compile/FinRetPre.lean`) at the three facts of the state
  behind `+coerce-lazy` (`reqSh_s3`, `reqNodes_s3`, `reqNorm_s3`, `FinSoftStatic.lean`).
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

/-- At the state `s3` behind `+coerce-lazy` of a
`%done` compile (the hypotheses of `Total.SoftPre`), every open call has `RetPre`: the text that
`softRet_of` / `softRetX_of` take as `h2a`.  `retPre_s3` at the three facts of `s3` that
the walk gives under the statics: (REQ-SHAPE) (`reqSh_s3`), the nodes of the recorded requests pairwise apart
(`reqNodes_s3`), their needs normal (`reqNorm_s3`). -/
theorem retPre2a :
    ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
      (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
      EnvStat env (Comp.sndOf code) → (∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) →
      Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
      runModel false env (Comp.sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      Total.PreOptN nex s1 →
      collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
      coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
      ∀ x e, HoonMap.get s3.soft x = some e → RetPre s3.g x e :=
  fun env code nm nex s1 cape nedF g2 s3 hst hno hsof hh hc ha hrun hpre hcol hco =>
    retPre_s3 RunSpec.softPre env code nm nex s1 cape nedF g2 s3 hst hno hsof hh hc ha hrun hpre hcol hco
      (reqSh_s3 hst hno hc hrun hcol hco) (reqNodes_s3 hst hno hc hrun hcol hco)
      (reqNorm_s3 hst hno hc hrun hco)

/-- **The soft return at every library**, from the walk premise at mono `|` alone: `softRetX_of` at the facts before a
soft call (`RunSpec.softPre`) and half 2a (`retPre2a`), both theorems. -/
theorem softRetX_all {R : Type} (hWN : WalkPreN) (fS : SccFuel M) :
    ∀ lib' : Lib, SoftRetX M R lib' fS :=
  fun lib' => Total.softRetX_of RunSpec.softPre hWN retPre2a lib' fS

/-! ## 2. The invariant and the step -/

/-- **The invariant of the assembly on states, at every library and gate**: the proved parts, (GK-READ-T), one
ghost table, and the contract of its entries. -/
def InvGL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) : Prop :=
  InvJ st ∧ ReadStTJ st ∧ ∃ Q, GhostJ pk st Q ∧ GhostCon lib pk Total.shapeSt st Q

/-- **The laws of the two tables of shapes of a poke**, at the joint invariant.  `rets` is the reader of
`rets.cache`, `tab` the table that code is compiled against.  The first six are the table clauses of `PokeSteps`
(`proofs/Sound/Interpreter/Contract.lean`); `cover` is what the two halves of the code statements take
(`TabCover`); `reg` is what the `%fast` clause takes (`TabReg`); `run` is (GK-TAB): behind a `%dire` or a `%full`
poke the table of the state behind has the shapes the run of the poke reads (`DrvRetsLe`,
`proofs/Total/NeedKeeps.lean`). -/
structure TabLaws (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (rets tab : StX M H → RetsOf) : Prop where
  direR : ∀ st b m p st', InvJ st → pk st (Ovum.dire b m) = some (p, st') → RetsOf.le (rets st) (rets st')
  fullR : ∀ st s f p st', InvJ st → pk st (Ovum.full s f) = some (p, st') → RetsOf.le (rets st) (rets st')
  direT : ∀ st b m p st', InvJ st → pk st (Ovum.dire b m) = some (p, st') → RetsOf.le (tab st) (tab st')
  fullT : ∀ st s f p st', InvJ st → pk st (Ovum.full s f) = some (p, st') → RetsOf.le (tab st) (tab st')
  agr : ∀ st, InvJ st → ∀ b x y, rets st b = some x → tab st b = some y → x = y
  direK : ∀ st b p st', InvJ st → pk st (Ovum.dire b false) = some (p, st') → ∃ x, rets st' b = some x
  cover : TabCover tab
  reg : TabReg tab
  run : ∀ (st st' : StX M H) (o : Ovum) (p : Prod TM), InvJ st →
    ((∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f) → pk st o = some (p, st') →
    DrvRetsLe st'.long st'.jets (cacheOf st.cache).rets (tab st')

/-- **The laws of the two tables of shapes at the pokes of the instance**, at `Total.retsSt` and `Total.shapeSt`:
`rets.cache` keeps its entries over a `%dire` and a `%full` poke (`Total.retsSt_poke`), the table of shapes only
grows over them (`Total.shapeSt_poke`), an entry of `rets.cache` is the entry of the table (`Total.retsSt_agr`),
every bell with code has a shape (`Total.tabCover_shapeSt`), the table does not read `reg.jets` (`shapeSt_reg`),
a `%dire` at mono `|` that answers leaves an entry of `rets.cache` for its bell (`InvM.direK`, from the clause
`nr` of `InvM`: a bell with a straight in `nary.cache` has an entry in `rets.cache`), and behind such a poke the
table has the shapes the run of the poke reads (`Total.drvRetsLe_poke`).  No hypothesis on the tables is left. -/
theorem tabLawsI (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) :
    TabLaws (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt where
  direR := fun _ b m _ _ hI hp => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact Total.retsSt_poke (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) (Or.inl ⟨b, m, rfl⟩) hp
  fullR := fun _ s f _ _ hI hp => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact Total.retsSt_poke (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) (Or.inr ⟨s, f, rfl⟩) hp
  direT := fun _ b m _ _ hI hp => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact Total.shapeSt_poke (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) (Or.inl ⟨b, m, rfl⟩) hp
  fullT := fun _ s f _ _ hI hp => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact Total.shapeSt_poke (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) (Or.inr ⟨s, f, rfl⟩) hp
  agr := fun _ hI _ _ _ hx hy => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact Total.retsSt_agr (hI Comp.libRow (A 0)).n.inv.inv.inv hx hy
  direK := fun _ b _ _ hI hp => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact InvM.direK (libS := Comp.libRow) (gul := A 0) A0 _ (hI Comp.libRow (A 0)) hp
  cover := Total.tabCover_shapeSt
  reg := shapeSt_reg
  run := fun _ _ _ _ hI ho hp => by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact Total.drvRetsLe_poke (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) ho hp

/-- **The clause (k) behind a `%dire` or a `%full` poke, at the joint forms**: an old entry keeps its contract by
(NEED-KEEPS) and the growth of the table of shapes, a new one gets it from (NARY-CODE) / (MONO-CODE) at the state
behind. -/
theorem ghostCon_stepL {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {tab : StX M H → RetsOf}
    {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hC : NaryCodeL lib pk tab) (hCM : MonoCodeL lib pk tab) (hM' : InvJ st')
    (hc : GhostCon lib pk tab st Q) (hle : SkaModel.needOf pk st ≤ SkaModel.needOf pk st')
    (hT : RetsOf.le (tab st) (tab st')) (hQ' : GhostJ pk st' Q')
    (hb : ∀ b s, Q' b = some s → Q b = some s ∨ ∀ gul, NaryBornL st' Q' (tab st') b s gul)
    (hm : ∀ b s, Treap.get st'.cache.mono b = some s →
      Treap.get st.cache.mono b = some s ∨ ∀ gul, MonoBornL st' Q' (tab st') b s gul) :
    GhostCon lib pk tab st' Q' where
  con := fun b s h => by
    rcases hb b s h with h1 | h1
    · exact SlackContract.needs_le hle hT (hc.con b s h1)
    · exact hC st' Q' hM' hQ' b s h h1
  conM := fun b s h => by
    rcases hm b s h with h1 | h1
    · exact SlackContract.needs_le hle hT (hc.conM b s h1)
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

/-- **`PokeSteps` of the instance at `InvGL`**, from the laws of the two tables.  The step of the ghost table is
`ghostKeepsLT`, (NEED-KEEPS) is `needKeepsJ`, the joint invariant is kept by `pokeKeepsJ`; an old entry keeps its
contract over the growth of the table of shapes (`direT`, `fullT`). -/
theorem pokeStepsGL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hT : TabLaws (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt)
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt) :
    PokeSteps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt
      (InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) where
  dire := fun st b m p st' hI hp => by
    obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hTb, hR', hk, hb, hm⟩ :=
      (ghostKeepsLT A0 hsoft hW hWN hF hT.reg hT.run).dire st Q b m p st' hJ hQ hR hp
    have hle := (needKeepsJ A0 (hsoft libT) hW hWN hF).dire st b m p st' hJ hp
    have hJ' := (pokeKeepsJ A0 hsoft hW hWN hF _).dire st b m p st' hJ hp
    have hA' := ghostJ_step hQ hle hTb hk
    exact ⟨⟨hJ', hR', Q', hA', ghostCon_stepL hC hCM hJ' hc hle (hT.direT st b m p st' hJ hp) hA' hb hm⟩, hle⟩
  full := fun st s f p st' hI hp => by
    obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hTb, hR', hk, hb, hm⟩ :=
      (ghostKeepsLT A0 hsoft hW hWN hF hT.reg hT.run).full st Q s f p st' hJ hQ hR hp
    have hle := (needKeepsJ A0 (hsoft libT) hW hWN hF).full st s f p st' hJ hp
    have hJ' := (pokeKeepsJ A0 hsoft hW hWN hF _).full st s f p st' hJ hp
    have hA' := ghostJ_step hQ hle hTb hk
    exact ⟨⟨hJ', hR', Q', hA', ghostCon_stepL hC hCM hJ' hc hle (hT.fullT st s f p st' hJ hp) hA' hb hm⟩, hle⟩
  direR := fun st b m p st' hI hp => hT.direR st b m p st' hI.1 hp
  fullR := fun st s f p st' hI hp => hT.fullR st s f p st' hI.1 hp
  direT := fun st b m p st' hI hp => hT.direT st b m p st' hI.1 hp
  fullT := fun st s f p st' hI hp => hT.fullT st s f p st' hI.1 hp
  agr := fun st hI => hT.agr st hI.1
  direK := fun st b p st' hI hp => hT.direK st b p st' hI.1 hp

/-- **`InvGL` at the empty state.** -/
theorem invGL_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (lib : Lib) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    InvGL (M := M) (H := H) lib (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) :=
  ⟨invJ_emptyN hot, readStTJ_of_empty (fun b => by simp [emptyN, Treap.get_empty]), _,
    ghostJ_emptyN A0 env fold frozen opt hot, ghostCon_emptyN A0 lib env fold frozen opt Total.shapeSt hot⟩

/-- **A `%fast` poke keeps `InvGL`.** -/
theorem fastKeepsGL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {r : Bool} {q : Noun} {p : Prod TM}
    (hI : InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast r q) = some (p, st')) :
    InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' := by
  obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
  obtain ⟨Q', ⟨hT, hR'⟩, hk⟩ := ghost_fastL A0 env fold frozen (shapeSt_reg (M := M) (H := H)) hQ.tab hR hp
  refine ⟨fastKeepsJ A0 _ hJ hp, hR', Q', ghostJ_fast hQ hT (hk.imp id (fun h => ⟨h.1, h.2.1⟩)),
    ghostCon_fast hc hk ?_⟩
  rcases fast_needOf_tab A0 env fold frozen _ (shapeSt_reg (M := M) (H := H)) hp with h1 | ⟨h1, -, h2, h3⟩
  · left
    intro b
    rw [h1]
    simp [dropCache, Treap.get_empty]
  · exact Or.inr ⟨by rw [h1], h2, h3⟩

/-! ## 3. The two code clauses at the cache entry -/

/-- **`dire_code` at the cache entry is the clause (k) of the ghost table**, at `InvGL`. -/
theorem direCode_of_conL {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (ho : OptInvX M Total.Regs libT) (hMO : MemberOpt)
    (hs : PokeSteps (pokeSF A (optArm passesH)) Total.retsSt Total.shapeSt
      (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH)))) :
    DireCode libT (pokeSF A some) Total.shapeSt (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH))) := by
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
    refine ⟨b, c, Noun.atom 0, rfl, SlackContract.needs_le (needOf_opt_le st0) (RetsOf.le_refl _) ?_⟩
    cases m with
    | false => exact hc0.con b c ((hQ' libS (Noun.atom 0)).sub b c hE)
    | true => exact hc0.conM b c hE

/-- **`full_code` at the cache entry is the clause (k)**, at `InvGL`. -/
theorem fullCode_of_conL {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A)
    (hj : ∀ j h b, A.jetRoot j h b = none)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (ho : OptInvX M Total.Regs libT) (hMO : MemberOpt)
    (hs : PokeSteps (pokeSF A (optArm passesH)) Total.retsSt Total.shapeSt
      (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH))))
    (hscan : ∀ (st : StX M H) s f r, InvGL libT (pokeSF A (optArm passesH)) st →
      A.skaPoke s f st.long st.jets st.hot = some r →
      InvXN (M := M) (H := H) libT ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H))
    (hroot : ∀ (st : StX M H) s f r, InvGL libT (pokeSF A (optArm passesH)) st →
      A.skaPoke s f st.long st.jets st.hot = some r → r.1.fol = f ∧ SkaModel.Fits r.1.less s) :
    FullCode libT (pokeSF A some) Total.shapeSt (InvGL (M := M) (H := H) libT (pokeSF A (optArm passesH))) := by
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
  have hcon := SlackContract.needs_le (needOf_opt_le st0) (RetsOf.le_refl _) (hc0.conM r.1 c hm) s hfit [s] rfl
  rw [hfol] at hcon
  have hone := (hM'.at (Noun.atom 0)).w.one r.1 c hm
  exact ⟨r.1, c, r.2.2.2, rfl, hone.2, hone.1, hcon.1, hcon.2⟩

/-! ## 4. The tops -/

/-- **`Sound` of the instance at `InvGL` and one more state predicate `X`** that the two pokes keep by itself
(`hX`); (OPT) is asked at that invariant (`hO`).  The soft return is
`softRetX_all`. -/
theorem soundGXL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool}
    (hW : WalkPre) (hWN : WalkPreN)
    (hT : TabLaws (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt)
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt)
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hO : OptStep libT (armsI A0 env fold frozen) Total.shapeSt
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) := by
  have hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX := softRetX_all hWN sccFuelX
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  have hs := pokeStepsGL A0 hsoft hW hWN hF hT hC hCM
  have hd := (direCode_of_conL (stepArms_I A0 env fold frozen) (hsoft libT) (optInvX_of_walkPre hW (hsoft libT))
    (memberOpt_of hWN hF) hs).imp
    (Inv' := fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)
    (fun st h => h.1)
  have hf := (fullCode_of_conL (stepArms_I A0 env fold frozen) (armsI_jetRoot A0 env fold frozen) (hsoft libT)
    (optInvX_of_walkPre hW (hsoft libT)) (memberOpt_of hWN hF) hs
    (fun st s f r hI hk =>
      ⟨scanKeepsD _ (hI.1.at (A 0)).n.inv hk, (hI.1.at (A 0)).n.nary⟩)
    (fun st s f r hI hk => scanArmX_root (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
      (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) (hI.1.at (A 0)).ps.invP.invK.invB hk)).imp
    (Inv' := fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)
    (fun st h => h.1)
  exact sound_of_parts (pokeSteps_and hs hX) (hO hd hf).1 (hO hd hf).2

/-! ## 5. The distance (OPT) at the joint invariant -/

/-- **The distance (OPT) of the instance at `InvGL` and one more state predicate**, from `CacheOpt` at the states with
both, by `optStep_of_straight` and `optAt_of_cache`. -/
theorem optStepGXL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool}
    (hW : WalkPre) (hWN : WalkPreN)
    (hT : TabLaws (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.retsSt Total.shapeSt)
    (hC : NaryCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt)
    (hCM : MonoCodeL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) Total.shapeSt)
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hCO : ∀ st, InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st →
      Opt.QRetO.CacheOpt libT st) :
    OptStep libT (armsI A0 env fold frozen) Total.shapeSt
      (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) := by
  have hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX := softRetX_all hWN sccFuelX
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  have hsX := pokeSteps_and (pokeStepsGL A0 hsoft hW hWN hF hT hC hCM) hX
  exact Opt.QRetO.optStep_of_straight hsX
    (Opt.QRetO.optAt_of_cache (stepArms_I A0 env fold frozen) (hsoft libT) (optInvX_of_walkPre hW (hsoft libT))
      (memberOpt_of hWN hF) (fun st hI => (hI.1.1.at (A 0)).n) hsX
      (fun st s f r hI hk =>
        ⟨scanKeepsD _ (hI.1.1.at (A 0)).n.inv hk, (hI.1.1.at (A 0)).n.nary⟩)
      (fun st hI b c hm => ((hI.1.1.at (A 0)).w.one b c hm).2) hCO)

end QRet
end SkaModel
end Formalization
