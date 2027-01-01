import proofs.Link.State.ClueCore
import proofs.Sound.Optimizer.SafeDriver
import proofs.Total.PairIn

/-!
# The part `pair` of the checks, from the bracket of the code that a compile hands to `+optimize`

`pairPass_of_code` (`proofs/Sound/Interpreter/PairOf.lean`) takes `PairCode`: block `0` of the code that a poke
answers with may be entered with no open hint (`Safe c.blocks 0 []`).  That code is `+optimize` of an entry of a
cache of the state behind the poke (`Fast.step_cached`), and `+optimize` keeps the bracket (`Opt.optArm_safe`,
`proofs/Sound/Optimizer/SafeDriver.lean`).  What is left is a statement about one compile, with no poke, no state
and no pass of the optimizer in it:

* **`SafeIn`**: the straight that a compile hands to `+optimize`, by arguments (`MemberQ`) and by subject
  (`UnaryP`), has the bracket (`SafeS`).  It is a theorem, `safeIn`: the walk, the finish and `+to-straight` keep
  the bracket (`proofs/Sound/Run/Hin*.lean`), put under the statics of a compile in `proofs/Total/PairIn.lean`.

The route is that of `ArgsX` in `SaneCore.lean`:

* `SafeX`: `SafeS` of every straight of the two caches (`InvQM`); the pokes keep it given `SafeIn`
  (`pokeKeepsQMI`, `fastKeepsQM`).
* `CoreInvariantP`: `CoreInvariantA`, and the core reads as a state with `SafeX`.
* **`pairCode_of`**: `PairCode` at `CoreInvariantP`, from `SafeIn`.
* **`pairPass_pill`**: the part `pair`, from `SafeIn`; **`pairPass`** is the part without a hypothesis.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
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

/-- The library of the section is the pill's, in this file only (as in `SaneCore.lean`). -/
local instance libAtB : LibAt libP := ⟨⟩

/-- **The bracket of a straight**: its block `0` may be entered with no open hint. -/
def SafeS (s : Straight TM) : Prop := SkaModel.Safe s.blocks 0 []

/-- **The straight that a compile hands to `+optimize` has the bracket**, by arguments (`nary`) and by subject
(`mono`). -/
structure SafeIn : Prop where
  nary : MemberQ (fun _ => SafeS)
  mono : UnaryP SafeS

/-- **`SafeIn` is a theorem** (`proofs/Total/PairIn.lean`): by arguments from the walk at mono `|`, the finish
(`+collapse-shape`, `+coerce-lazy`, `+soft-done`, the load of the baked registers, `+coerce-soft`) and
`+to-straight`; by subject from the walk at mono `&`, `+kerf` and `+to-straight`. -/
theorem safeIn : SafeIn :=
  have hW' := Total.walkPre_of_rest Total.walkGivesOptimizerInputMono
  have hWN' := Total.walkPreN_of_rest Total.walkGivesOptimizerInput
  ⟨Total.memberQ_safe hWN' (coerceMid_of_softPre RunSpec.softPre) (softMid_of_ned RunSpec.softPre) pesMid
      RunSpec.softPre,
    Total.unaryP_safe hW'⟩

/-- `SafeS` of every straight of `nary.cache` and of `mono.cache`. -/
def SafeX (st : SX) : Prop := InvQM (M := FinMap) (H := Unit) (fun _ => SafeS) SafeS libP st

/-- **The invariant of the cores with `SafeX`.** -/
def CoreInvariantP : Noun → Prop := fun cr => CoreInvariantA cr ∧ InvFr bridge SafeX cr

/-- **The pill's `cor` has `CoreInvariantP`.** -/
theorem coreInvariantP_start : CoreInvariantP cor :=
  ⟨coreInvariantA_start, emptyN (), bridge_hd0, invQM_emptyN _ _ libP ()⟩

/-- The pokes of the interpreter keep `SafeX` on states, given `SafeIn`. -/
theorem safeX_keeps (h : SafeIn) : PokeKeeps pillPoke SafeX :=
  have hW' := Total.walkPre_of_rest Total.walkGivesOptimizerInputMono
  have hWN' := Total.walkPreN_of_rest Total.walkGivesOptimizerInput
  pokeKeepsQMI h.nary h.mono pillArms (softRetX_all hWN' sccFuelX libP) hW' hWN'
    (finishOpt_of_softPre RunSpec.softPre) _

/-- **A `%dire` or a `%full` poke that returns keeps `CoreInvariantP`**, and both cores read as states. -/
theorem coreInvariantP_poke (h : SafeIn) {cr cr' : Noun} {ov : Ovum} {p : Prod TM}
    (hI : CoreInvariantP cr) (hov : DireOrFull ov) (hp : pkFr bridge pillPoke cr ov = some (p, cr')) :
    CoreInvariantP cr' ∧ ∃ st st' : SX, pillPoke st ov = some (p, st') ∧ InvP st ∧ InvP st' ∧ ArgsX st' ∧
      SafeX st' := by
  obtain ⟨hA', st, st', hd, hd', hp1, hInv, hInv', -, -⟩ := coreInvariantA_poke hI.1 hov hp
  obtain ⟨st0, hd0, hX⟩ := hI.2
  rw [hd] at hd0
  cases hd0
  have hX' : SafeX st' := by
    rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
    · exact (safeX_keeps h).dire st b m p st' hX hp1
    · exact (safeX_keeps h).full st s f p st' hX hp1
  obtain ⟨st1, hd1, hAX⟩ := hA'.1.1.2
  rw [hd'] at hd1
  cases hd1
  exact ⟨⟨hA', st', hd', hX'⟩, st, st', hp1, hInv, hInv', hAX, hX'⟩

/-- **A `%fast` poke that returns keeps `CoreInvariantP`.** -/
theorem coreInvariantP_fast {cr cr' : Noun} {r : Bool} {q : Noun} {p : Prod TM} (hI : CoreInvariantP cr)
    (hp : pkFr bridge pillPoke cr (Ovum.fast r q) = some (p, cr')) : CoreInvariantP cr' := by
  have hW := Total.walkGivesOptimizerInputMono
  have hWN := Total.walkGivesOptimizerInput
  refine ⟨coreInvariantA_fast hI.1 hp, ?_⟩
  obtain ⟨st0, hd0, hI0, -⟩ := hI.1.1.1.1
  obtain ⟨st1, hd1, hX⟩ := hI.2
  rw [hd0] at hd1
  cases hd1
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨-, hok'⟩ := invP_fast hW hWN hI0 (bridge.dec_ok cr st0 hd0) hp1
  exact ⟨st', bridge.dec_enc cr _ p st0 st' hd0 hok',
    fastKeepsQM (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) rfl _ hX hp1⟩

/-- **The pokes of the interpreter keep `CoreInvariantP`**, given `SafeIn`. -/
theorem coreInvariantP_keep (h : SafeIn) : PokeKeeps (pkFr bridge pillPoke) CoreInvariantP where
  dire := fun cr b m p cr' hI hp => (coreInvariantP_poke h hI (Or.inl ⟨b, m, rfl⟩) hp).1
  full := fun cr s f p cr' hI hp => (coreInvariantP_poke h hI (Or.inr ⟨s, f, rfl⟩) hp).1

/-- What `+optimize` returns on an entry of the caches of a state with the invariants has the bracket. -/
theorem pair_entry {st : SX} (hI : InvP st) (hX : ArgsX st) (hS : SafeX st) {b : Bell} {s c : Straight TM}
    (hm : Treap.get st.cache.mono b = some s ∨ Treap.get st.cache.nary b = some s)
    (ho : optArm passesH s = some c) : SkaModel.Safe c.blocks 0 [] := by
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
  have hSs : SafeS s := by
    rcases hm with hm | hm
    · exact hS.m b s hm
    · exact hS.q.q b s hm
  obtain ⟨R, r, hW, -, -⟩ := hB
  exact Opt.optArm_safe hok.1 hW hA ho hSs

/-- **Block `0` of the code that a `%dire` or a `%full` poke answers with may be entered with no open hint**, at
the cores with `CoreInvariantP`, given `SafeIn`. -/
theorem pairCode_of (h : SafeIn) : PairCode (pkFr bridge pillPoke) CoreInvariantP := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  refine ⟨fun cr a m b c n cr' hK e => ?_, fun cr s f b c n cr' hK e => ?_⟩
  · obtain ⟨-, st, st', hp1, hInv, hInv', hX', hS'⟩ := coreInvariantP_poke h hK (Or.inl ⟨a, m, rfl⟩) e
    have hN : InvXN (M := FinMap) (H := Unit) libP st := (hInv.1.1.at (A 0)).n
    simp only [pokeSF] at hp1
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
    simp only [Prod.mk.injEq, Prod.ir.injEq] at he
    obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
    obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun _ => hN) hp
    refine pair_entry hInv' hX' hS' (b := a) ?_ ho
    cases m with
    | true => exact Or.inl (by simpa using hc)
    | false => exact Or.inr (by simpa using hc)
  · obtain ⟨-, st, st', hp1, hInv, hInv', hX', hS'⟩ := coreInvariantP_poke h hK (Or.inr ⟨s, f, rfl⟩) e
    simp only [pokeSF] at hp1
    obtain ⟨r, hr, hp1⟩ := Option.bind_eq_some_iff.mp hp1
    rw [armsI_jetRoot] at hp1
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
    simp only [Prod.mk.injEq, Prod.ir.injEq] at he
    obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
    obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun h => by cases h) hp
    exact pair_entry hInv' hX' hS' (b := r.1) (Or.inl (by simpa using hc)) ho

/-- **The part `pair`**, from `SafeIn`: on the path that runs, every hint op that closes finds its opener
innermost and no hint is open where an activation ends. -/
theorem pairPass_pill (h : SafeIn) :
    PairPass Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt)
      (ReachI Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) Pill.cor) :=
  pairPass_of_code Glue.libP (coreInvariantP_keep h)
    (reachI_keeps Glue.libP (coreInvariantP_keep h) (fun _ _ _ _ _ hI hp => coreInvariantP_fast hI hp)
      coreInvariantP_start)
    (pairCode_of h)

/-- **The part `pair`**: on the path that runs, every hint op that closes finds its opener innermost and no hint
is open where an activation ends. -/
theorem pairPass :
    PairPass Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt)
      (ReachI Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) Pill.cor) :=
  pairPass_pill safeIn

end Top
end SkaModel
end Formalization
