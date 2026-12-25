import proofs.Link.State.PokeCrash
import proofs.Total.StrClosedDefs
import proofs.Link.Interpreter.DireG

/-!
# The laws of a `%dire` that is linked one way, at the pill

One way means: where the model of the poke returns, the Nock returns the same, and nothing is said where the model
does not return.  So the interpreter's lemmas must know that the model returns at every bell a run asks for, and they
get this from an
invariant on the straight they run.  The laws are `SkaModel.DireG` (`proofs/Link/Interpreter/DireG.lean`); here they are
proved at the frame bridge (`Frame.bridge`, `pkFr`) and the data of the pill:

* `HasCode cr a`: the core `cr` reads as a state whose code table has the bell `a` (the good bells);
* **`KP`**: the invariant on cores: the core reads as a state with `InvP` (the invariant of the final theorem)
  AND `Total.CacheBells` (every straight of the two caches has its call bells reached in the call graph
  from its key).  The pill's `cor` has it (the first part of `coreInvariant_start`, `ColeRingPoke.lean`).  `kp_poke`, `kp_fast`:
  the three issued pokes keep it.
* **(G1) `dire_answered`**: at a core with the invariant, a `%dire` poke returns at a bell with code, in either
  mode;
* **(G3) `hasCode_kept`**: a `%dire` or a `%full` poke that returns keeps `HasCode` of every bell;
* **(G2) `good_of_poke`**: every bell of a call op, of a call end and of a `%hmp` op of the straight that a `%dire`
  or a `%full` poke returns from a core with `KP` has code at the core the poke leaves;

**`ReturnedCallsReached`** says that the bells called by a straight that a poke returns are reached in the call graph,
at the pill's instance.  `kp_poke`, `kp_fast`, `good_of_poke` and `direG_PR` (`ColeRingPoke.lean`) take it.  It is the theorem
`Top.returnedCallsReached` (`proofs/Total/StrClosed.lean`), which imports this file.  Without `CacheBells` it would be
false at a hit of a cache.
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

/-- The library of the section is the pill's, in this file only (as in `FromPokeModel.lean`). -/
local instance libAtP3 : LibAt libP := ⟨⟩

/-- **The bells that a returned straight calls are reached in the call graph**, at the pill's instance (the theorem
`Top.returnedCallsReached`, `proofs/Total/StrClosed.lean`). -/
structure ReturnedCallsReached : Prop where
  /-- (2) A `%dire` or a `%full` poke from a state with `InvXN` and `CacheBells`: every bell of a call op, of a call
  end and of a `%hmp` op of the straight it returns is reached, in the call graph of the code table behind the
  poke, from the bell of the `%ir`; and the state behind has `CacheBells`. -/
  strClosedB : ∀ (st : SX) (ov : Ovum) (b : Bell) (c : Straight TM) (new : Noun) (st' : SX),
    InvXN (M := FinMap) (H := Unit) libP RGN st → CacheBells st → DireOrFull ov →
    pillPoke st ov = some (Prod.ir b c new, st') →
    StrBells (fun a => CReach st'.long.code b a) c ∧ CacheBells st'
  /-- (3) A `%fast` poke keeps `CacheBells`. -/
  fastKeepsB : ∀ (st : SX) (r : Bool) (q : Noun) (p : Prod TM) (st' : SX),
    InvXN (M := FinMap) (H := Unit) libP RGN st → CacheBells st →
    pillPoke st (Ovum.fast r q) = some (p, st') → CacheBells st'

/-- The core reads as a state whose code table has the bell. -/
def HasCode (cr : Noun) (a : Bell) : Prop :=
  ∃ st : SX, bridge.dec cr = some st ∧ ∃ e, Treap.get st.long.code a = some e

/-- **The invariant of the route on cores**: the core reads as a state with the invariant of the top and
`CacheBells`. -/
def KP : Noun → Prop := InvFr bridge (fun st => InvP st ∧ CacheBells st)

theorem KP.inv {cr : Noun} (h : KP cr) : InvFr bridge InvP cr :=
  let ⟨st, hd, hI⟩ := h; ⟨st, hd, hI.1⟩

/-- **A `%dire` or a `%full` poke that returns keeps the invariant of the top and `OkX`.** -/
theorem invP_after (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) {st st' : SX} {ov : Ovum} {p : Prod TM}
    (hI : InvP st) (hok : OkX st) (hov : DireOrFull ov) (hp : pillPoke st ov = some (p, st')) :
    InvP st' ∧ OkX st' := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hS : Sound libP pillPoke InvP :=
    QRetO.soundOptC (libS := libP) pillArms (modelEnv_registerFast pillSoftSpot) hW' hWN'
  have hOk : OkKept pillPoke InvP OkX :=
    okKeptX pillArms (modelEnv pillSoftSpot) pillFold pillFrozen _ (fun st hI => (hI.1.1.at (A 0)).ps.invP.flags)
  rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · have h1 := (hS.dire st b m p st' hI hp).1
    exact ⟨h1, hOk.dire st b m p st' hok h1 hp⟩
  · have h1 := (hS.full st s f p st' hI hp).1
    exact ⟨h1, hOk.full st s f p st' hok h1 hp⟩

/-- A poke on cores that returns, read on states: both cores read as states with the invariant. -/
theorem poke_after (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) {cr cr' : Noun} {ov : Ovum} {p : Prod TM}
    (hI : InvFr bridge InvP cr) (hov : DireOrFull ov) (hp : pkFr bridge pillPoke cr ov = some (p, cr')) :
    ∃ st st' : SX, bridge.dec cr = some st ∧ InvP st ∧ pillPoke st ov = some (p, st') ∧
      bridge.dec cr' = some st' ∧ InvP st' := by
  obtain ⟨st0, hd0, hInv⟩ := hI
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨hI', hok'⟩ := invP_after hW hWN hInv (bridge.dec_ok cr st0 hd0) hov hp1
  exact ⟨st0, st', hd0, hInv, hp1, bridge.dec_enc cr ov p st0 st' hd0 hok', hI'⟩

/-- **A `%dire` or a `%full` poke that returns keeps every entry of the code table**, returns an `%ir`, and the
bell of the `%ir` has code behind the poke (`Total.dire_code`, `Total.full_code`). -/
theorem codeLe_poke {st st' : SX} {ov : Ovum} {p : Prod TM} (hI : InvP st) (hov : DireOrFull ov)
    (hp : pillPoke st ov = some (p, st')) :
    CodeLe st.long.code st'.long.code ∧
      ∃ b c new, p = Prod.ir b c new ∧ ∃ e, Treap.get st'.long.code b = some e := by
  have hN : InvXN (M := FinMap) (H := Unit) libP RGN st := (hI.1.1.at (A 0)).n
  rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · obtain ⟨hl, ⟨c, rfl⟩, hb⟩ := dire_code (stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) hN hp
    rw [hl]
    exact ⟨CodeLe.refl _, b, c, Noun.atom 0, rfl, hb⟩
  · exact full_code _ hN hp

/-- **(G1)** At a core with the invariant, a `%dire` poke returns at a bell with code, in either mode. -/
theorem dire_answered (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) {cr : Noun} {a : Bell}
    (hI : InvFr bridge InvP cr) (h : HasCode cr a) (m : Bool) :
    ∃ r, pkFr bridge pillPoke cr (Ovum.dire a m) = some r := by
  obtain ⟨st, hd, hInv⟩ := hI
  obtain ⟨st1, hd1, hc⟩ := h
  rw [hd] at hd1
  cases hd1
  obtain ⟨r, hr⟩ := pillPoke_dire_some hW hWN hInv hc m
  exact ⟨(r.1, bridge.enc cr (Ovum.dire a m) r.1 r.2), by simp [pkFr, hd, hr]⟩

/-- **(G3)** A `%dire` or a `%full` poke that returns keeps `HasCode` of every bell. -/
theorem hasCode_kept (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) {cr cr' : Noun} {ov : Ovum}
    {p : Prod TM} (hI : InvFr bridge InvP cr) (hov : DireOrFull ov)
    (hp : pkFr bridge pillPoke cr ov = some (p, cr')) {a : Bell} (h : HasCode cr a) : HasCode cr' a := by
  obtain ⟨st, st', hd, hInv, hp1, hd', -⟩ := poke_after hW hWN hI hov hp
  obtain ⟨st1, hd1, e, he⟩ := h
  rw [hd] at hd1
  cases hd1
  exact ⟨st', hd', e, (codeLe_poke hInv hov hp1).1 a e he⟩

/-- A `%fast` poke that returns keeps the invariant of the top and `OkX`. -/
theorem invP_fast (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) {st st' : SX} {r : Bool} {q : Noun}
    {p : Prod TM} (hI : InvP st) (hok : OkX st) (hp : pillPoke st (Ovum.fast r q) = some (p, st')) :
    InvP st' ∧ OkX st' := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hOk : OkKept pillPoke InvP OkX :=
    okKeptX pillArms (modelEnv pillSoftSpot) pillFold pillFrozen _ (fun st hI => (hI.1.1.at (A 0)).ps.invP.flags)
  have h1 : InvP st' :=
    ⟨fastKeepsGL pillArms (modelEnv_registerFast pillSoftSpot) (softRetX_all hWN' sccFuelX) hW' hWN'
        (finishOpt_of_softPre RunSpec.softPre) hI.1 hp,
      fastKeepsQM (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) rfl _ hI.2 hp⟩
  exact ⟨h1, hOk.fast st r q p st' hok h1 hp⟩

/-- **(G2)** Every bell of a call op, of a call end and of a `%hmp` op of the straight that a `%dire` or a `%full`
poke returns from a core with `KP` has code at the core the poke leaves (SC's `strClosedB`, `Total.creach_code`);
and that core has `KP`. -/
theorem good_of_poke (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) (hSC : ReturnedCallsReached) {cr cr' : Noun}
    {ov : Ovum} {b : Bell} {c : Straight TM} {new : Noun} (hI : KP cr) (hov : DireOrFull ov)
    (hp : pkFr bridge pillPoke cr ov = some (Prod.ir b c new, cr')) : StrBells (HasCode cr') c ∧ KP cr' := by
  obtain ⟨st0, hd0, hI0, hCB⟩ := hI
  obtain ⟨st, st', hd, hInv, hp1, hd', hInv'⟩ := poke_after hW hWN ⟨st0, hd0, hI0⟩ hov hp
  rw [hd0] at hd
  cases hd
  obtain ⟨hs, hCB'⟩ := hSC.strClosedB st0 ov b c new st' (hInv.1.1.at (A 0)).n hCB hov hp1
  obtain ⟨-, b', c', new', e, hb⟩ := codeLe_poke hInv hov hp1
  cases e
  have hin : CallsIn st'.long.code := (hInv'.1.1.at (A 0)).n.inv.inv.inv.callsIn
  refine ⟨fun k blk hk => ?_, st', hd', hInv', hCB'⟩
  obtain ⟨h1, h2⟩ := hs k blk hk
  exact ⟨fun q hq => ⟨fun x hx => ⟨st', hd', creach_code hin ((h1 q hq).1 x hx) hb⟩,
      fun a ha => ⟨st', hd', creach_code hin ((h1 q hq).2 a ha) hb⟩⟩,
    fun x hx => ⟨st', hd', creach_code hin (h2 x hx) hb⟩⟩

/-- **A `%dire` or a `%full` poke that returns keeps `KP`.** -/
theorem kp_poke (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) (hSC : ReturnedCallsReached) {cr cr' : Noun} {ov : Ovum}
    {p : Prod TM} (hI : KP cr) (hov : DireOrFull ov) (hp : pkFr bridge pillPoke cr ov = some (p, cr')) : KP cr' := by
  obtain ⟨st, st', hd, hInv, hp1, -, -⟩ := poke_after hW hWN hI.inv hov hp
  obtain ⟨-, b, c, new, e, -⟩ := codeLe_poke hInv hov hp1
  subst e
  exact (good_of_poke hW hWN hSC hI hov hp).2

/-- **A `%fast` poke that returns keeps `KP`.** -/
theorem kp_fast (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) (hSC : ReturnedCallsReached) {cr cr' : Noun} {r : Bool}
    {q : Noun} {p : Prod TM} (hI : KP cr) (hp : pkFr bridge pillPoke cr (Ovum.fast r q) = some (p, cr')) :
    KP cr' := by
  obtain ⟨st0, hd0, hI0, hCB⟩ := hI
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨hI', hok'⟩ := invP_fast hW hWN hI0 (bridge.dec_ok cr st0 hd0) hp1
  exact ⟨st', bridge.dec_enc cr _ p st0 st' hd0 hok', hI',
    hSC.fastKeepsB st0 r q p st' (hI0.1.1.at (A 0)).n hCB hp1⟩

/-- The totality track's `StrBells` is `StrG` of the interpreter's lemmas. -/
theorem strG_of_bells {Q : Bell → Prop} {s : Straight TM} (h : StrBells Q s) : StrG Q s := by
  intro k b hb
  obtain ⟨h1, h2⟩ := h k b hb
  refine ⟨fun p hp => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
  · cases p <;> simp only [poleBell, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;>
      exact (h1 _ hp).1 _ rfl
  · cases p <;> simp only [poleMeafBell, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;>
      exact (h1 _ hp).2 _ rfl
  · have h3 := h2
    generalize b.fin = fin at ha h3
    cases fin <;> simp only [finBell, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;>
      exact h3 _ rfl

end Top
end SkaModel
end Formalization
