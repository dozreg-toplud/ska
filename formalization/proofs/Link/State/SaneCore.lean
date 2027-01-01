import proofs.Link.State.CoreInvariant
import proofs.Link.Poke.Opt
import proofs.Link.Interpreter.SaneOf
import proofs.Sound.Optimizer.SwitchSane
import proofs.Total.ArgsIn
import proofs.Total.RetsBound
import proofs.Sound.Interpreter.ChecksParts
import proofs.Total.StrClosed
import proofs.Total.WalkGivesOptimizerInput

/-!
# The code that a poke answers with passes `+eval-sane`

The part `sane` of `ChecksPass`, which says that no assertion of the interpreter fires (`SaneCode`,
`proofs/Sound/Interpreter/ChecksParts.lean`), at the pill's model of the poke, from three theorems about the
compiler alone:

* `Opt.switchChains_sane` (`proofs/Sound/Optimizer/SwitchSane.lean`): `+switch-chains` takes blocks with `PreSw`
  to blocks with `SaneInv`, at shapes of eight registers at most;
* `Total.stepRetsB` and the pokes behind it (`proofs/Total/RetsBound.lean`): every straight of the two caches is
  well formed as to products in parts at shapes of eight registers at most (`RetsAnnB`);
* `ArgsFreeIn`: the straight that a compile hands to `+optimize`, by subject (`UnaryP`) and by arguments
  (`MemberQ`), defines no argument register at a block that block `0` reaches (`ArgsFreeS`).  It is the theorem
  `argsFreeIn` (`proofs/Total/ArgsIn.lean`).

The route:

* `step_cached`: the code of the compile step is `opt` of an entry, at the bell, of `mono.cache` (at `m = &`) or
  of `nary.cache` (at `m = |`) of the state that the step leaves.
* `ArgsX`: `ArgsFreeS` of every straight of the two caches (`InvQM`, `proofs/Sound/Optimizer/MonoQ.lean`), and
  `RetsAnnB` of every one (`Total.CacheRB`); the pokes keep both (`pokeKeepsQMI`, `fastKeepsQM`,
  `Total.direRetsB`, `Total.fullRetsB`, `Total.fastRetsB`).
* `CoreInvariantS`: `CoreInvariant`, and the core reads as a state with `ArgsX`.  `coreInvariantS_keep`,
  `coreInvariantS_fast`, `coreInvariantS_start`.
* **`saneCode_of`**: `SaneCode` at `CoreInvariantS`.  The entry has `OptOK` (the invariant `InvXN`), `ArgsFreeS`
  and `RetsAnnB`, so what `+optimize` returns on it has `SaneInv` (`Opt.optArm_sane`), which passes the check
  (`Compiler.evalSane_of_inv`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace Link
namespace Fast

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Total
open Formalization.Tarjan Formalization.Hoon

section
variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The code of the compile step is `opt` of an entry of the cache that the step leaves**: of `mono.cache` at
`m = &`, of `nary.cache` at `m = |`, at the bell. -/
theorem step_cached {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M R) H (CRX M)} {b : Bell} {m : Bool}
    (hI : m = false → InvXN (M := M) (H := H) lib st)
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    ∃ s, opt s = some p.1 ∧
      (if m then Treap.get p.2.cache.mono b = some s else Treap.get p.2.cache.nary b = some s) := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p0.1, hs', ?_⟩
  cases m with
  | true =>
    simp only [ite_true] at hp0 ⊢
    unfold compiledMono at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact hs0
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      show Treap.get (Treap.put u.2.mono b u.1.1) b = some u.1.1
      rw [Treap.get_put]; simp
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0 ⊢
    have hI := hI rfl
    have hJ := hI.inv.inv.inv
    rw [hA.sccOf] at hq
    have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
      cases hg : Treap.get st.cache.sccs b with
      | some s0 =>
        have e : q = (s0, st.cache.sccs) := by
          unfold sccArmF at hq
          simp only [hg, Option.some.injEq] at hq
          exact hq.symm
        subst e
        exact hJ.sccs.cls b s0 hg
      | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq).1
    have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
      sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
    have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
      hJ.inl
    unfold compiledNary at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact hs0
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.scc] at hu
      exact (sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).2
        b s0 hs0

end

end Fast
end Link

namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `DireClosed.lean`). -/
local instance libAtS : LibAt libP := ⟨⟩

/-- **No argument register is defined**: no block of the straight that block `0` reaches defines a register
below the argument count. -/
def ArgsFreeS (s : Straight TM) : Prop := Opt.ArgsFree s.nargs s.blocks

/-- **The straight that a compile hands to `+optimize` defines no argument register**, by arguments (`nary`) and
by subject (`mono`). -/
structure ArgsFreeIn : Prop where
  nary : MemberQ (fun _ => ArgsFreeS)
  mono : UnaryP ArgsFreeS

/-- **`ArgsFreeIn` is a theorem** (`proofs/Total/ArgsIn.lean`): by arguments from `MidN` of the state behind the
steps of the finish, by subject from the shape of what `+kerf` leaves. -/
theorem argsFreeIn : ArgsFreeIn :=
  have hW' := Total.walkPre_of_rest Total.walkGivesOptimizerInputMono
  have hWN' := Total.walkPreN_of_rest Total.walkGivesOptimizerInput
  ⟨Opt.memberQ_args hWN' (coerceMid_of_softPre RunSpec.softPre) (softMid_of_ned RunSpec.softPre) pesMid,
    unaryP_args hW'⟩

/-- `ArgsFreeS` of every straight of `nary.cache` and of `mono.cache`, and `RetsAnnB` of every one: it is well
formed as to products in parts at shapes of eight registers at most (`proofs/Total/RetsBound.lean`). -/
def ArgsX (st : SX) : Prop :=
  InvQM (M := FinMap) (H := Unit) (fun _ => ArgsFreeS) ArgsFreeS libP st ∧ Total.CacheRB st.cache

/-- **The invariant of the cores with `ArgsX`.** -/
def CoreInvariantS : Noun → Prop := fun cr => CoreInvariant cr ∧ InvFr bridge ArgsX cr

theorem CoreInvariantS.core {cr : Noun} (h : CoreInvariantS cr) : CoreInvariant cr := h.1

/-- **The pill's `cor` has `CoreInvariantS`.** -/
theorem coreInvariantS_start : CoreInvariantS cor :=
  ⟨coreInvariant_start, emptyN (), bridge_hd0, invQM_emptyN _ _ libP (),
    fun b s h => by simp [emptyN, Treap.get_empty] at h, fun b s h => by simp [emptyN, Treap.get_empty] at h⟩

/-- The pokes of the interpreter keep `ArgsX` on states. -/
theorem argsX_keeps : PokeKeeps pillPoke ArgsX :=
  have hW' := Total.walkPre_of_rest Total.walkGivesOptimizerInputMono
  have hWN' := Total.walkPreN_of_rest Total.walkGivesOptimizerInput
  have K : PokeKeeps pillPoke (InvQM (M := FinMap) (H := Unit) (fun _ => ArgsFreeS) ArgsFreeS libP) :=
    pokeKeepsQMI argsFreeIn.nary argsFreeIn.mono pillArms (softRetX_all hWN' sccFuelX libP) hW' hWN'
      (finishOpt_of_softPre RunSpec.softPre) _
  { dire := fun st b m p st' hX hp =>
      ⟨K.dire st b m p st' hX.1 hp,
        Total.direRetsB (stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) _ hX.1.q.n hX.2 hp⟩
    full := fun st s f p st' hX hp =>
      ⟨K.full st s f p st' hX.1 hp,
        Total.fullRetsB _ _ hX.1.q.n hX.2 hp (stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen)⟩ }

/-- **A `%dire` or a `%full` poke that returns keeps `CoreInvariantS`**, and both cores read as states. -/
theorem coreInvariantS_poke {cr cr' : Noun} {ov : Ovum} {p : Prod TM}
    (hI : CoreInvariantS cr) (hov : DireOrFull ov) (hp : pkFr bridge pillPoke cr ov = some (p, cr')) :
    CoreInvariantS cr' ∧ ∃ st st' : SX, pillPoke st ov = some (p, st') ∧ InvP st ∧ InvP st' ∧ ArgsX st' := by
  have hW := Total.walkGivesOptimizerInputMono
  have hWN := Total.walkGivesOptimizerInput
  obtain ⟨st, st', hd, hInv, hp1, hd', hInv'⟩ := poke_after hW hWN (KP.inv hI.1) hov hp
  obtain ⟨st0, hd0, hX⟩ := hI.2
  rw [hd] at hd0
  cases hd0
  have hX' : ArgsX st' := by
    rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
    · exact argsX_keeps.dire st b m p st' hX hp1
    · exact argsX_keeps.full st s f p st' hX hp1
  exact ⟨⟨kp_poke hW hWN returnedCallsReached hI.1 hov hp, st', hd', hX'⟩, st, st', hp1, hInv, hInv', hX'⟩

/-- **A `%fast` poke that returns keeps `CoreInvariantS`.** -/
theorem coreInvariantS_fast {cr cr' : Noun} {r : Bool} {q : Noun} {p : Prod TM} (hI : CoreInvariantS cr)
    (hp : pkFr bridge pillPoke cr (Ovum.fast r q) = some (p, cr')) : CoreInvariantS cr' := by
  have hW := Total.walkGivesOptimizerInputMono
  have hWN := Total.walkGivesOptimizerInput
  refine ⟨kp_fast hW hWN returnedCallsReached hI.1 hp, ?_⟩
  obtain ⟨st0, hd0, hI0, -⟩ := hI.1
  obtain ⟨st1, hd1, hX⟩ := hI.2
  rw [hd0] at hd1
  cases hd1
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨-, hok'⟩ := invP_fast hW hWN hI0 (bridge.dec_ok cr st0 hd0) hp1
  exact ⟨st', bridge.dec_enc cr _ p st0 st' hd0 hok',
    fastKeepsQM (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) rfl _ hX.1 hp1,
    Total.fastRetsB (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) rfl _ hX.2 hp1⟩

/-- **The pokes of the interpreter keep `CoreInvariantS`.** -/
theorem coreInvariantS_keep : PokeKeeps (pkFr bridge pillPoke) CoreInvariantS where
  dire := fun cr b m p cr' hI hp => (coreInvariantS_poke hI (Or.inl ⟨b, m, rfl⟩) hp).1
  full := fun cr s f p cr' hI hp => (coreInvariantS_poke hI (Or.inr ⟨s, f, rfl⟩) hp).1

/-- What `+optimize` returns on an entry of the caches of a state with the invariants passes `+eval-sane`. -/
theorem sane_entry {st : SX} (hI : InvP st) (hX : ArgsX st) {b : Bell} {s c : Straight TM}
    (hm : Treap.get st.cache.mono b = some s ∨ Treap.get st.cache.nary b = some s)
    (ho : optArm passesH s = some c) : Compiler.evalSane c = true := by
  have hN : InvXN (M := FinMap) (H := Unit) libP st := (hI.1.1.at (A 0)).n
  have hok : Total.OptOK s := by
    rcases hm with hm | hm
    · exact hN.inv.inv.mono b s hm
    · exact hN.nary b s hm
  have hA : Opt.ArgsFree s.nargs s.blocks := by
    rcases hm with hm | hm
    · exact hX.1.m b s hm
    · exact hX.1.q.q b s hm
  have hB : Total.RetsAnnB s := by
    rcases hm with hm | hm
    · exact hX.2.1 b s hm
    · exact hX.2.2 b s hm
  obtain ⟨R, r, hW, hR, hr⟩ := hB
  exact Compiler.evalSane_of_inv (Opt.optArm_sane hok.1 hW hR hr hA ho)

/-- **The code that a `%dire` or a `%full` poke answers with passes `+eval-sane`**, at the cores with
`CoreInvariantS`. -/
theorem saneCode_of :
    SaneCode (pkFr bridge pillPoke) Compiler.evalSane CoreInvariantS := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  refine ⟨fun cr a m b c n cr' hK e => ?_, fun cr s f b c n cr' hK e => ?_⟩
  · obtain ⟨-, st, st', hp1, hInv, hInv', hX'⟩ := coreInvariantS_poke hK (Or.inl ⟨a, m, rfl⟩) e
    have hN : InvXN (M := FinMap) (H := Unit) libP st := (hInv.1.1.at (A 0)).n
    simp only [pokeSF] at hp1
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
    simp only [Prod.mk.injEq, Prod.ir.injEq] at he
    obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
    obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun _ => hN) hp
    refine sane_entry hInv' hX' (b := a) ?_ ho
    cases m with
    | true => exact Or.inl (by simpa using hc)
    | false => exact Or.inr (by simpa using hc)
  · obtain ⟨-, st, st', hp1, hInv, hInv', hX'⟩ := coreInvariantS_poke hK (Or.inr ⟨s, f, rfl⟩) e
    simp only [pokeSF] at hp1
    obtain ⟨r, hr, hp1⟩ := Option.bind_eq_some_iff.mp hp1
    rw [armsI_jetRoot] at hp1
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
    simp only [Prod.mk.injEq, Prod.ir.injEq] at he
    obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
    obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun h => by cases h) hp
    exact sane_entry hInv' hX' (b := r.1) (Or.inl (by simpa using hc)) ho

end Top
end SkaModel
end Formalization
