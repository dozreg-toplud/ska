import lemmas.Fin.FinGapC
import lemmas.Fin.FinRoot
import lemmas.Total.NeedKeepsI
import lemmas.Total.GhostKeepsI
import lemmas.Total.DireReg
import lemmas.Opt.OptStepInst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `Sound` and `Gap` of the instance from the named parts (track FIN, run eighteen)

The tops of `lemmas/Fin/FinGapC.lean`.  They are here because they read the totality track's proof of (NEED-KEEPS)
(`needKeepsI`, `lemmas/Total/NeedKeepsI.lean`) and track OPT's `step_entry` / `step_ret`
(`lemmas/Opt/OptStepInst.lean`), and both files import `FinGapC.lean`.

**The two code clauses at the cache entry are THEOREMS** (2026-12-23; until then the hypotheses `hd`, `hf` of
`soundG` and `gapG`), at the section gate:
* `needOf_opt_le`: the needs of the poke with `optArm passesH` hold in those of the poke with no `+optimize`;
* `direCode_of_con`: `DireCode` of the poke with no `+optimize`, at `InvG` of the poke with `optArm passesH`, in
  BOTH modes.  The poke hands out the entry of the cache behind it (OPT's `step_entry`); at mode `|` the ghost table
  holds `nary.cache` (`GhostTab.sub`) and its entries satisfy the contract (`GhostCon.con`); at mode `&` the
  entries of `mono.cache` do (`GhostCon.conM`).  Generic in the arms (`StepArms A`);
* `fullCode_of_con`: `FullCode` likewise, at arms with no jetted root: the code of a `%full` poke is the entry of
  `mono.cache` of the root bell (`step_entry` behind the scan), the root bell has the formula of the ovum and its
  sock fits the subject (`scanArmX_root`), the entry takes the whole subject in one argument (`InvXW.one`).

**What `soundG` and `gapG` take, each with its owner.**  `gapG`: `hd0`, `hpm`, `hls`, `hlf`, `hmf` (the pill link);
`hhe`, `hrf` (facts of the instance's `env`); `hsoft`, `hW`, `hWN` (RN1); `hF` (the totality track); `hO` (track
OPT, its `optStepG`); and, in the place of the old `hd`, `hf`:
* `hC : NaryCode libT pk`, `hCM : MonoCode libT pk`: an entry BORN at a state (`NaryOK` / `MonoOK` at the code
  table and the needs of that state) satisfies `BellContractAt` at the needs the poke answers with at that state.
  NAMED, NOT PROVED; owners: this track forward, the backward track backward, over RN1's law.
(NEED-KEEPS) is no hypothesis: it is the totality track's `needKeepsI`.  The step of the ghost table is no
hypothesis either (since 2026-12-23, the old `hG`): `ghostKeepsG` here, from the totality track's `ghostKeepsI`
(`lemmas/Total/GhostKeepsI.lean`), whose clause (M) on `mono.cache` is from this track's `pokeRunM`
(`lemmas/Fin/FinMonoPoke.lean`) and `monoOK_of_unary_tabP` (`lemmas/Fin/FinMonoStart.lean`).  The `%fast` step of (k) is proved inside
`gapG` (the totality track's `fast_needOf`: the caches are emptied, or kept with the same answers).

**With one more state predicate.**  `soundGX`, `gapGX`: the same at the invariant `fun st => InvG libT pk st ∧ X st`,
for a predicate `X` that the two pokes and a `%fast` poke keep from `X` alone (`hX : PokeKeeps pk X`, `hXf`) and
that holds at the empty state (`hX0`); (OPT) is asked at that invariant.  Track OPT instantiates `X`
(`lemmas/Opt/NaryQ.lean`).  `soundG` / `gapG` are kept as they were (the case with no `X`).

**The gate.**  `soundG`, `gapG`, `soundGX`, `gapGX` stand at the default scry gate `A 0` BY INTENT (`lemmas/RunS/DEFAULT-GATE.txt`,
part A): `soundG` reads the totality track's `needKeepsI`, which is at `A 0`.  The rest of the file is at the
section gate.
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

/-- The needs of the poke with no `+optimize` hold those of the poke with `optArm passesH` (`optArm_need`). -/
theorem needOf_opt_le {A : Arms M TM (JX M Total.Regs) H (CRX M)} (st : StX M H) :
    needOf (pokeSF A (optArm passesH)) st ≤ needOf (pokeSF A some) st := by
  intro a m x hx
  obtain ⟨b', c1, new, st1, hp1, hc1⟩ := needOf_some hx
  simp only [pokeSF] at hp1
  cases hcs1 : compileStepF A (optArm passesH) st a m with
  | none => rw [hcs1] at hp1; cases hp1
  | some q1 =>
    obtain ⟨c2, st2⟩ := q1
    rw [hcs1] at hp1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp1
    obtain ⟨hpr, rfl⟩ := hp1
    cases hpr
    obtain ⟨c3, hc3, ho3⟩ := Opt.compileStepF_split hcs1
    have hps : pokeSF A some st (Ovum.dire a m) = some (Prod.ir a c3 (Noun.atom 0), st2) := by
      simp only [pokeSF, hc3, Option.map_some]
    rw [needOf_of_poke hps, ← hc1, (Opt.optArm_need ho3).1]

/-- **`dire_code` at the cache entry is the clause (k) of the ghost table**: the poke with no `+optimize` hands
out the entry of the cache behind it (track OPT's `step_entry`), the table holds `nary.cache` (`sub`), and the
needs of the poke with `optArm passesH` hold in those of the poke with none. -/
theorem direCode_of_con {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (ho : OptInvX M Total.Regs libT) (hMO : MemberOpt)
    (hs : PokeSteps (pokeSF A (optArm passesH)) (InvG (gul := gul) (M := M) (H := H) libT (pokeSF A (optArm passesH)))) :
    DireCode libT (pokeSF A some) (InvG (gul := gul) (M := M) (H := H) libT (pokeSF A (optArm passesH))) := by
  intro st b m p st' hI hp
  simp only [pokeSF] at hp
  cases hcs : compileStepF A some st b m with
  | none => rw [hcs] at hp; cases hp
  | some q =>
    obtain ⟨c, st0⟩ := q
    rw [hcs] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨c', hc'⟩ := Opt.QRetO.step_ret hA hsoft ho hMO hI.1.n hcs
    have hp' : pokeSF A (optArm passesH) st (Ovum.dire b m) = some (Prod.ir b c' (Noun.atom 0), st0) := by
      simp only [pokeSF, Opt.compileStepF_join hcs hc', Option.map_some]
    obtain ⟨hM', Q', hQ', hc0⟩ := (hs.dire st b m _ st0 hI hp').1
    have hE := Opt.QRetO.step_entry hA hI.1.n.inv hcs
    refine ⟨b, c, Noun.atom 0, rfl, SlackContract.needs_le (needOf_opt_le st0) ?_⟩
    cases m with
    | false => exact hc0.con b c (hQ'.sub b c hE)
    | true => exact hc0.conM b c hE

/-- **`full_code` at the cache entry is the clause (k)**, at a poke model with no jetted root: the code of a
`%full` poke is the entry of `mono.cache` of the root bell behind it; the root bell has the formula of the ovum
and its sock fits the subject (`hroot`: `scanArmX_root`, `lemmas/Fin/FinRoot.lean`); the entry takes the whole
subject in one argument (`InvXW.one`). -/
theorem fullCode_of_con {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A)
    (hj : ∀ j h b, A.jetRoot j h b = none)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (ho : OptInvX M Total.Regs libT) (hMO : MemberOpt)
    (hs : PokeSteps (pokeSF A (optArm passesH)) (InvG (gul := gul) (M := M) (H := H) libT (pokeSF A (optArm passesH))))
    (hscan : ∀ (st : StX M H) s f r, InvG (gul := gul) libT (pokeSF A (optArm passesH)) st →
      A.skaPoke s f st.long st.jets st.hot = some r →
      InvXN (M := M) (H := H) libT RGN ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H))
    (hroot : ∀ (st : StX M H) s f r, InvG (gul := gul) libT (pokeSF A (optArm passesH)) st →
      A.skaPoke s f st.long st.jets st.hot = some r → r.1.fol = f ∧ SkaModel.Fits r.1.less s) :
    FullCode libT (pokeSF A some) (InvG (gul := gul) (M := M) (H := H) libT (pokeSF A (optArm passesH))) := by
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
  obtain ⟨hM', Q', hQ', hc0⟩ := (hs.full st s f _ st0 hI hp').1
  have hm : Treap.get st0.cache.mono r.1 = some c := Opt.QRetO.step_entry hA hN1.inv hcs
  obtain ⟨hfol, hfit⟩ := hroot st s f r hI hk
  have hcon := SlackContract.needs_le (needOf_opt_le st0) (hc0.conM r.1 c hm) s hfit [s] rfl
  rw [hfol] at hcon
  exact ⟨r.1, c, r.2.2.2, rfl, (hM'.w.one r.1 c hm).2, (hM'.w.one r.1 c hm).1, hcon.1, hcon.2⟩

/-- **The step of the ghost table over the pokes of the instance**: `GhostKeeps`, whole (the clause (M) on
`mono.cache` included), from the totality track's `ghostKeepsI` (`lemmas/Total/GhostKeepsI.lean`); the clause
(SURE-READ) that it threads is the field `rd` of the ghost table.  At the default gate, as that file is. -/
theorem ghostKeepsG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) :
    GhostKeeps (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) where
  dire := fun st Q b m p st' hM hQ hp =>
    let ⟨Q', hT, h⟩ := (Total.ghostKeepsI A0 hrf hsoft hW hWN hF).dire st Q b m p st' hM hQ hQ.rd hp
    ⟨Q', hT.1, h⟩
  full := fun st Q s f p st' hM hQ hp =>
    let ⟨Q', hT, h⟩ := (Total.ghostKeepsI A0 hrf hsoft hW hWN hF).full st Q s f p st' hM hQ hQ.rd hp
    ⟨Q', hT.1, h⟩
  fast := fun st Q r q p st' hM hQ hp =>
    let ⟨Q', hT, h⟩ := (Total.ghostKeepsI A0 hrf hsoft hW hWN hF).fast st Q r q p st' hM hQ hQ.rd hp
    ⟨Q', hT.1, h⟩

/-- **`Sound` of the instance at `InvG`**: the two code clauses at the cache entry are `direCode_of_con` and
`fullCode_of_con`. -/
theorem soundG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) := by
  have hs := pokeStepsG A0 hrf hsoft hW hWN hF (ghostKeepsG A0 hrf hsoft hW hWN hF) hC hCM
    (Total.needKeepsI A0 hrf hsoft hW hWN hF).toFin
  have hd := direCode_of_con (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft)
    (memberOpt_of hWN hF) hs
  have hf := fullCode_of_con (stepArms_I A0 env fold frozen) (armsI_jetRoot A0 env fold frozen) hsoft
    (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF) hs
    (fun st s f r hI hk => ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N hI.1.n.inv hk, hI.1.n.nary⟩)
    (fun st s f r hI hk => scanArmX_root (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
      (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) hI.1.ps.invP.invK.invB hk)
  exact sound_of_parts hs (hO hd hf).1 (hO hd hf).2

/-- **`Assembly.Gap` over a bridge, every field from a named part.** -/
theorem gapG (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) where
  pokeModel := hpm
  contract := sound_bridge B (soundG A0 hrf hsoft hW hWN hF hC hCM hO)
  halting := halting_of B (fun st s f₁ f₂ hI => fullAnswersM (gul := A 0) A0 hhe hrf hsoft hW st s f₁ f₂ hI.1)
  invStart := invStart_of B hd0 ⟨invM_emptyN libT hot, _, ghostAt_emptyN A0 libT env fold frozen _ hot,
    ghostCon_emptyN A0 libT env fold frozen _ hot⟩
  invKept := invKept_of B (fun st r q p st' hI hp => by
    obtain ⟨hM, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hQ', hk⟩ := (ghostKeepsG A0 hrf hsoft hW hWN hF).fast st Q r q p st' hM hQ hp
    refine ⟨fastKeepsM A0 _ hM hp, Q', ghostAt_fast hQ hQ' hk, ghostCon_fast hc hk ?_⟩
    rcases Total.fast_needOf A0 env fold frozen _ hp with h1 | ⟨h1, h2⟩
    · left
      intro b
      rw [h1]
      simp [dropCache, Treap.get_empty]
    · exact Or.inr ⟨by rw [h1], h2⟩)
  libSlam := hls
  libFormat := hlf
  mookFormat := hmf

/-! ## The same with one more state predicate beside `InvG` -/

/-- A code clause holds at a stronger invariant. -/
theorem DireCode.imp {σ : Type} {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv Inv' : σ → Prop}
    (h : DireCode lib pk Inv) (hi : ∀ st, Inv' st → Inv st) : DireCode lib pk Inv' :=
  fun st b m p st' hI hp => h st b m p st' (hi st hI) hp

theorem FullCode.imp {σ : Type} {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv Inv' : σ → Prop}
    (h : FullCode lib pk Inv) (hi : ∀ st, Inv' st → Inv st) : FullCode lib pk Inv' :=
  fun st s f p st' hI hp => h st s f p st' (hi st hI) hp

/-- `PokeSteps` at an invariant, and a predicate that the two pokes keep by itself, give `PokeSteps` at both. -/
theorem pokeSteps_and {σ : Type} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv X : σ → Prop}
    (hs : PokeSteps pk Inv) (hX : PokeKeeps pk X) : PokeSteps pk (fun st => Inv st ∧ X st) where
  dire := fun st b m p st' hI hp =>
    ⟨⟨(hs.dire st b m p st' hI.1 hp).1, hX.dire st b m p st' hI.2 hp⟩, (hs.dire st b m p st' hI.1 hp).2⟩
  full := fun st s f p st' hI hp =>
    ⟨⟨(hs.full st s f p st' hI.1 hp).1, hX.full st s f p st' hI.2 hp⟩, (hs.full st s f p st' hI.1 hp).2⟩

/-- **`Sound` of the instance at `InvG` and one more state predicate `X`** that the two pokes keep by itself
(`hX`): `soundG` with (OPT) asked at the stronger invariant.  (Track OPT's instance: `X` is its invariant of the
straights of the caches, `lemmas/Opt/NaryQ.lean`.)  At the default gate, as `soundG`. -/
theorem soundGX (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hO : OptStep libT (armsI A0 env fold frozen)
      (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) := by
  have hs := pokeStepsG A0 hrf hsoft hW hWN hF (ghostKeepsG A0 hrf hsoft hW hWN hF) hC hCM
    (Total.needKeepsI A0 hrf hsoft hW hWN hF).toFin
  have hd := (direCode_of_con (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft)
    (memberOpt_of hWN hF) hs).imp
    (Inv' := fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) (fun st h => h.1)
  have hf := (fullCode_of_con (stepArms_I A0 env fold frozen) (armsI_jetRoot A0 env fold frozen) hsoft
    (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF) hs
    (fun st s f r hI hk => ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N hI.1.n.inv hk, hI.1.n.nary⟩)
    (fun st s f r hI hk => scanArmX_root (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
      (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) hI.1.ps.invP.invK.invB hk)).imp
    (Inv' := fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) (fun st h => h.1)
  exact sound_of_parts (pokeSteps_and hs hX) (hO hd hf).1 (hO hd hf).2

/-- **`Assembly.Gap` over a bridge at `InvG` and one more state predicate `X`**: `gapG` with `X` beside `InvG`.
`X` is kept by the two pokes (`hX`) and by a `%fast` poke (`hXf`) from `X` alone, and holds at the empty state
(`hX0`); (OPT) is asked at the stronger invariant (`hO`).  The other hypotheses are those of `gapG`. -/
theorem gapGX (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hXf : ∀ st r q p st', X st → (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st (Ovum.fast r q) = some (p, st') → X st')
    (hX0 : X (emptyN hot))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st)) where
  pokeModel := hpm
  contract := sound_bridge B (soundGX A0 hrf hsoft hW hWN hF hC hCM hX hO)
  halting := halting_of B (fun st s f₁ f₂ hI => fullAnswersM (gul := A 0) A0 hhe hrf hsoft hW st s f₁ f₂ hI.1.1)
  invStart := invStart_of B hd0 ⟨⟨invM_emptyN libT hot, _, ghostAt_emptyN A0 libT env fold frozen _ hot,
    ghostCon_emptyN A0 libT env fold frozen _ hot⟩, hX0⟩
  invKept := invKept_of B (fun st r q p st' hI hp => by
    obtain ⟨⟨hM, Q, hQ, hc⟩, hx⟩ := hI
    obtain ⟨Q', hQ', hk⟩ := (ghostKeepsG A0 hrf hsoft hW hWN hF).fast st Q r q p st' hM hQ hp
    refine ⟨⟨fastKeepsM A0 _ hM hp, Q', ghostAt_fast hQ hQ' hk, ghostCon_fast hc hk ?_⟩, hXf st r q p st' hx hp⟩
    rcases Total.fast_needOf A0 env fold frozen _ hp with h1 | ⟨h1, h2⟩
    · left
      intro b
      rw [h1]
      simp [dropCache, Treap.get_empty]
    · exact Or.inr ⟨by rw [h1], h2⟩)
  libSlam := hls
  libFormat := hlf
  mookFormat := hmf

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.needOf_opt_le
#print axioms Formalization.SkaModel.QRet.direCode_of_con
#print axioms Formalization.SkaModel.QRet.fullCode_of_con
#print axioms Formalization.SkaModel.QRet.ghostKeepsG
#print axioms Formalization.SkaModel.QRet.soundG
#print axioms Formalization.SkaModel.QRet.gapG
#print axioms Formalization.SkaModel.QRet.soundGX
#print axioms Formalization.SkaModel.QRet.gapGX
