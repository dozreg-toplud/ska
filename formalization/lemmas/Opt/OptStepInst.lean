import lemmas.Opt.OptStep
import lemmas.Opt.NeedCount
import lemmas.Total.NeedKeepsI

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The distance (OPT) on the instance: from the straights of the two caches (track OPT, run one)

`optStep_of_straight` (`OptStep.lean`) asks `StraightOK` of the straight that a compile step with no `+optimize`
hands out.  Here that straight is placed, and `OptStep` of the instance is reduced to a statement about THE ENTRIES
OF THE TWO CACHES of a state with the invariant:

* `step_entry`: the straight of a step is the entry of its bell in the cache the step leaves (`mono.cache` by
  subject, `nary.cache` by arguments), from the totality track's key lemmas;
* `step_ret`: `optArm passesH` returns on it (the totality track's `stepAnswersN`, read through
  `compileStepF_split`);
* **`CacheOpt lib st`**: what is left, of every entry `c` of the two caches of `st`:
  `keeps` (what `optArm passesH` returns `Keeps` it) and `entry` (`EntryOK` against every oracle on at least `nargs`
  values);
* `nary_fit`, `optAt_of_cache`'s `hOne`: the two fits of the number of arguments, which were fields of `CacheOpt`
  until 2026-12-23 and are theorems now: an entry by arguments has as many as the split of a subject by its need
  gives (`OptOK.count`, the totality track's fifth conjunct, and `fit_of_count`); an entry by subject has one (the
  totality track's `InvXW.one`, read at `InvG` in `optStepG`);
* **`optAt_of_cache`**: `OptAt` from `CacheOpt` at the states with the invariant;
* **`optStepG`**: FIN's `OptStep` of the instance at `InvG` (the hypothesis `hO` of `soundG` / `gapG`,
  `lemmas/Fin/FinGapC.lean`) from `CacheOpt` at the states with `InvG`, under the premises `pokeStepsG` has.

`CacheOpt` is NOT proved here.  `keeps` is `optOK_keeps` (`OptInOK.lean`) once the bracket of the trace hints holds
of the entry in the weak form (the plain one is false at the join of a deferred `%mean`); `entry` is static
(`DefFirst`, `ReadsIn`, a poison certificate, a cell annotation).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace QRetO

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The straight of a compile step with no `+optimize` is the entry of its bell** in the cache the step leaves:
of `mono.cache` by subject, of `nary.cache` by arguments. -/
theorem step_entry {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    {st st' : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {c : Straight TM} (h : compileStepF A some st b m = some (c, st')) :
    (if m then Treap.get st'.cache.mono b else Treap.get st'.cache.nary b) = some c := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', hs', h⟩ := Option.map_eq_some_iff.mp h
  cases hs'
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [if_true] at hp0
    show Treap.get p0.2.mono b = some p0.1
    unfold compiledMono at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact hs0
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      show Treap.get (Treap.put u.2.mono b u.1.1) b = some u.1.1
      rw [Treap.get_put]
      simp
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    show Treap.get p0.2.nary b = some p0.1
    unfold compiledNary at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact hs0
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      exact (sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).2 b s0 hs0

/-- **`optArm passesH` returns on the straight of a compile step**, from a state with `InvXN`. -/
theorem step_ret {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    {st st' : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {c : Straight TM} (h : compileStepF A some st b m = some (c, st')) :
    ∃ c', optArm passesH c = some c' := by
  obtain ⟨p, hp⟩ := stepAnswersN hA hsoft ho hN hI (step_code hA hI.inv h) m
  obtain ⟨c0, h0, ho'⟩ := compileStepF_split (st' := p.2) (c' := p.1) hp
  rw [h] at h0
  cases h0
  exact ⟨p.1, ho'⟩

/-- **What `+optimize` owes at the straights of the two caches of a state**: `keeps` and `entry` of every entry. -/
structure CacheOpt (lib : Lib) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  keeps : ∀ b c c', Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    optArm passesH c = some c' → Keeps c c'
  entry : ∀ b c args, Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    c.nargs ≤ args.length → EntryAll lib c args

/-- **An entry of `nary.cache` has as many arguments as the split of a subject by its need gives** (the former field
`fit` of `CacheOpt`): `n-args` is `+count-args` of the need, the fifth conjunct of the totality track's `OptOK`. -/
theorem nary_fit {lib : Lib} {RG : R → Prop} {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell} {c : Straight TM} {s : Noun} {args : List Noun}
    (hm : Treap.get st.cache.nary b = some c) (ha : split c.need s = some args) : c.nargs = args.length :=
  fit_of_count (hI.nary b c hm).count ha

/-- **`OptAt` from the entries of the caches.**  The straight of a step is an entry of the state the step leaves,
and that state has the invariant because the poke with `optArm passesH` returns there. -/
theorem optAt_of_cache {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (hsoft : SoftRetX M Total.Regs lib sccFuelX) (ho : OptInvX M Total.Regs lib) (hN : MemberOpt)
    {Inv : StX M H → Prop} (hInv : ∀ st, Inv st → InvXN (M := M) (H := H) lib RGN st)
    (hs : PokeSteps (pokeSF A (optArm passesH)) Inv)
    (hscan : ∀ st s f r, Inv st → A.skaPoke s f st.long st.jets st.hot = some r →
      InvXN (M := M) (H := H) lib RGN ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H))
    (hOne : ∀ st, Inv st → ∀ b c, Treap.get st.cache.mono b = some c → c.nargs = 1)
    (hC : ∀ st, Inv st → CacheOpt lib st) : OptAt lib A Inv where
  dire := fun st b m c st' hI h => by
    have hN' := hInv st hI
    obtain ⟨c', hc'⟩ := step_ret hA hsoft ho hN hN' h
    have hp : pokeSF A (optArm passesH) st (Ovum.dire b m) = some (Prod.ir b c' (Noun.atom 0), st') := by
      simp only [pokeSF, compileStepF_join h hc', Option.map_some]
    have hI' := (hs.dire st b m _ st' hI hp).1
    have hE := step_entry hA hN'.inv h
    have hC' := hC st' hI'
    cases m with
    | true =>
      have hm : Treap.get st'.cache.mono b = some c := hE
      refine ⟨⟨⟨c', hc'⟩, fun c1 h1 => hC'.keeps b c c1 (Or.inl hm) h1,
        fun args ha => hC'.entry b c args (Or.inl hm) ha⟩, fun s args _ ha => ?_⟩
      simp only [if_true, Option.some.injEq] at ha
      subst ha
      exact Nat.le_of_eq (hOne st' hI' b c hm)
    | false =>
      have hm : Treap.get st'.cache.nary b = some c := hE
      refine ⟨⟨⟨c', hc'⟩, fun c1 h1 => hC'.keeps b c c1 (Or.inr hm) h1,
        fun args ha => hC'.entry b c args (Or.inr hm) ha⟩, fun s args _ ha => ?_⟩
      simp only [Bool.false_eq_true, if_false] at ha
      exact Nat.le_of_eq (nary_fit (hInv st' hI') hm ha)
  full := fun st s f r c st' hI hk hj h => by
    have hN1 := hscan st s f r hI hk
    obtain ⟨c', hc'⟩ := step_ret hA hsoft ho hN hN1 h
    have hp : pokeSF A (optArm passesH) st (Ovum.full s f) = some (Prod.ir r.1 c' r.2.2.2, st') := by
      simp only [pokeSF, hk, Option.bind_some, hj, compileStepF_join h hc', Option.map_some]
    have hI' := (hs.full st s f _ st' hI hp).1
    have hm : Treap.get st'.cache.mono r.1 = some c := step_entry hA hN1.inv h
    have hC' := hC st' hI'
    exact ⟨⟨c', hc'⟩, fun c1 h1 => hC'.keeps _ c c1 (Or.inl hm) h1,
      fun args ha => hC'.entry _ c args (Or.inl hm) ha⟩

/-- **The distance (OPT) of the instance at `InvG`** (the hypothesis `hO` of FIN's `soundG` and `gapG`), from
`CacheOpt` at the states with `InvG`.  At the library of the section, as `pokeStepsG` is since 2026-12-23 (track
FIN, a minimal repair: the totality track's `NeedKeeps` reads `InvM libT st`).  (NEED-KEEPS) is no premise since
2026-12-23: it is the totality track's `needKeepsI` (`lemmas/Total/NeedKeepsI.lean`), from premises this statement
has, as in FIN's `gapG`. -/
theorem optStepG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hNC : NaryCode (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMC : MonoCode (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hC : ∀ st, InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st →
      CacheOpt libT st) :
    OptStep libT (armsI A0 env fold frozen)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :=
  optStep_of_straight (pokeStepsG A0 hrf hsoft hW hWN hF hG hNC hMC (Total.needKeepsI A0 hrf hsoft hW hWN hF).toFin)
    (optAt_of_cache (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF)
      (fun st hI => hI.1.n) (pokeStepsG A0 hrf hsoft hW hWN hF hG hNC hMC (Total.needKeepsI A0 hrf hsoft hW hWN hF).toFin)
      (fun st s f r hI hk => ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N hI.1.n.inv hk, hI.1.n.nary⟩)
      (fun st hI b c hm => (hI.1.w.one b c hm).2) hC)

/-- **The distance (OPT) of the instance at `InvG` and one more state predicate `X`** (the hypothesis `hO` of
FIN's `soundGX` and `gapGX`, `lemmas/Fin/FinGapTop.lean`): `optStepG` with `X` beside `InvG`.  `X` is kept by the
two pokes from `X` alone (`hX`); `CacheOpt` is asked only at the states with `InvG` AND `X`, so that `X` can carry
the static clauses of the entries of the two caches (`lemmas/Opt/GapOpt.lean`). -/
theorem optStepGX (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hNC : NaryCode (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMC : MonoCode (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    {X : StX M H → Prop} (hX : PokeKeeps (pokeSF (armsI A0 env fold frozen) (optArm passesH)) X)
    (hC : ∀ st, InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st →
      CacheOpt libT st) :
    OptStep libT (armsI A0 env fold frozen)
      (fun st => InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) := by
  have hs := pokeStepsG A0 hrf hsoft hW hWN hF hG hNC hMC (Total.needKeepsI A0 hrf hsoft hW hWN hF).toFin
  have hsX : PokeSteps (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ X st) :=
    { dire := fun st b m p st' hI hp =>
        ⟨⟨(hs.dire st b m p st' hI.1 hp).1, hX.dire st b m p st' hI.2 hp⟩, (hs.dire st b m p st' hI.1 hp).2⟩
      full := fun st s f p st' hI hp =>
        ⟨⟨(hs.full st s f p st' hI.1 hp).1, hX.full st s f p st' hI.2 hp⟩, (hs.full st s f p st' hI.1 hp).2⟩ }
  exact optStep_of_straight hsX
    (optAt_of_cache (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF)
      (fun st hI => hI.1.1.n) hsX
      (fun st s f r hI hk => ⟨scanKeepsD _ (fastOK_N hrf) regsOK_N hI.1.1.n.inv hk, hI.1.1.n.nary⟩)
      (fun st hI b c hm => (hI.1.1.w.one b c hm).2) hC)

end QRetO

#check @QRetO.step_entry
#check @QRetO.step_ret
#check @QRetO.CacheOpt
#check @QRetO.nary_fit
#check @QRetO.optAt_of_cache
#check @QRetO.optStepG
#check @QRetO.optStepGX
#print axioms QRetO.step_entry
#print axioms QRetO.step_ret
#print axioms QRetO.nary_fit
#print axioms QRetO.optAt_of_cache
#print axioms QRetO.optStepG
#print axioms QRetO.optStepGX

end Opt
end SkaModel
end Formalization
