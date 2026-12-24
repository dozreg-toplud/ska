import lemmas.Link.State.PokeCrash
import lemmas.Total.StrClosedDefs
import lemmas.Compiler.DireG

/-!
# (CODE-CLOSED) at the frame bridge: the laws of the one-way `%dire` at the pill (track ST, runs two and three)

Route (O) of the `%dire` half of the pill link (ruled by the coordinator, 2026-12-23): the pill's poke is asked at
a `%dire` only where the model returns, and the interpreter's lemmas get "the model returns at this bell" from an
invariant on the straight they run.  The laws are `SkaModel.DireG` (`lemmas/Compiler/DireG.lean`); here they are
proved at the frame bridge (`Frame.bridge`, `pkFr`) and the data of the pill:

* `HasCode cr a`: the core `cr` reads as a state whose code table has the bell `a` (the good bells);
* **`KP`**: the invariant of the route on cores: the core reads as a state with `InvP` (the invariant of the top)
  AND `Total.CacheBells` (track SC: every straight of the two caches has its call bells reached in the call graph
  from its key).  `kp_start`: the pill's `cor` has it (`bridge_hd0`, `cacheBells_empty`).  `kp_poke`, `kp_fast`:
  the three issued pokes keep it.
* **(G1) `dire_answered`**: at a core with the invariant, a `%dire` poke returns at a bell with code, in either
  mode;
* **(G3) `hasCode_kept`**: a `%dire` or a `%full` poke that returns keeps `HasCode` of every bell;
* **(G2) `good_of_poke`**: every bell of a call op, of a call end and of a `%hmp` op of the straight that a `%dire`
  or a `%full` poke returns from a core with `KP` has code at the core the poke leaves;
* **`direG_P`**: `DireG (pkFr bridge pokeP) KP HasCode`.

The top that reads `direG_P` is in `lemmas/Link/State/PokeTop.lean` (`hpm_of_poke`, `fullTopL`).

**`SCOwed`** is NOT A RESULT: it is the text of the two theorems that track SC is proving (`strClosedB`,
`fastKeepsB` of `lemmas/Total/StrClosed.lean`), at the pill's instance, taken as ONE hypothesis until SC's head is
in the line.  (`Total.StrClosed` as TOT worded it, without `CacheBells`, is false at a hit of a cache: SC's
finding.)  `kp_poke`, `kp_fast`, `good_of_poke` and `direG_P` take it; `dire_answered` and `hasCode_kept` do not.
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

/-- The library of the section is the pill's, in this file only (as in `GapTop.lean`). -/
local instance libAtP3 : LibAt libP := ⟨⟩

/-- **WHAT TRACK SC OWES** (not a result: the statements of SC's `strClosedB` and `fastKeepsB` at the pill's
instance; it leaves the top when SC's head is audited). -/
structure SCOwed : Prop where
  /-- (2) A `%dire` or a `%full` poke from a state with `InvXN` and `CacheBells`: every bell of a call op, of a call
  end and of a `%hmp` op of the straight it returns is reached, in the call graph of the code table behind the
  poke, from the bell of the `%ir`; and the state behind has `CacheBells`. -/
  strClosedB : ∀ (st : SX) (ov : Ovum) (b : Bell) (c : Straight TM) (new : Noun) (st' : SX),
    InvXN (M := FinMap) (H := Unit) libP RGN st → CacheBells st → DireOrFull ov →
    pokeP st ov = some (Prod.ir b c new, st') →
    StrBells (fun a => CReach st'.long.code b a) c ∧ CacheBells st'
  /-- (3) A `%fast` poke keeps `CacheBells`. -/
  fastKeepsB : ∀ (st : SX) (r : Bool) (q : Noun) (p : Prod TM) (st' : SX),
    InvXN (M := FinMap) (H := Unit) libP RGN st → CacheBells st →
    pokeP st (Ovum.fast r q) = some (p, st') → CacheBells st'

/-- The core reads as a state whose code table has the bell. -/
def HasCode (cr : Noun) (a : Bell) : Prop :=
  ∃ st : SX, bridge.dec cr = some st ∧ ∃ e, Treap.get st.long.code a = some e

/-- **The invariant of the route on cores**: the core reads as a state with the invariant of the top and
`CacheBells`. -/
def KP : Noun → Prop := InvFr bridge (fun st => InvP st ∧ CacheBells st)

theorem KP.inv {cr : Noun} (h : KP cr) : InvFr bridge InvP cr :=
  let ⟨st, hd, hI⟩ := h; ⟨st, hd, hI.1⟩

/-- **A `%dire` or a `%full` poke that returns keeps the invariant of the top and `OkX`.** -/
theorem invP_after (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {st st' : SX} {ov : Ovum} {p : Prod TM}
    (hI : InvP st) (hok : OkX st) (hov : DireOrFull ov) (hp : pokeP st ov = some (p, st')) :
    InvP st' ∧ OkX st' := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hS : Sound libP pokeP InvP :=
    QRetO.soundOptC (libS := libP) a0P (envTop_registerFast softSpotP) hW' hWN'
  have hOk : OkKept pokeP InvP OkX :=
    okKeptX a0P (envTop softSpotP) foldP frozenP _ (fun st hI => (hI.1.1.at (A 0)).ps.invP.flags)
  rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · have h1 := (hS.dire st b m p st' hI hp).1
    exact ⟨h1, hOk.dire st b m p st' hok h1 hp⟩
  · have h1 := (hS.full st s f p st' hI hp).1
    exact ⟨h1, hOk.full st s f p st' hok h1 hp⟩

/-- A poke on cores that returns, read on states: both cores read as states with the invariant. -/
theorem poke_after (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {cr cr' : Noun} {ov : Ovum} {p : Prod TM}
    (hI : InvFr bridge InvP cr) (hov : DireOrFull ov) (hp : pkFr bridge pokeP cr ov = some (p, cr')) :
    ∃ st st' : SX, bridge.dec cr = some st ∧ InvP st ∧ pokeP st ov = some (p, st') ∧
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
    (hp : pokeP st ov = some (p, st')) :
    CodeLe st.long.code st'.long.code ∧
      ∃ b c new, p = Prod.ir b c new ∧ ∃ e, Treap.get st'.long.code b = some e := by
  have hN : InvXN (M := FinMap) (H := Unit) libP RGN st := (hI.1.1.at (A 0)).n
  rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · obtain ⟨hl, ⟨c, rfl⟩, hb⟩ := dire_code (stepArms_I a0P (envTop softSpotP) foldP frozenP) hN hp
    rw [hl]
    exact ⟨CodeLe.refl _, b, c, Noun.atom 0, rfl, hb⟩
  · exact full_code _ hN hp

/-- **(G1)** At a core with the invariant, a `%dire` poke returns at a bell with code, in either mode. -/
theorem dire_answered (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {cr : Noun} {a : Bell}
    (hI : InvFr bridge InvP cr) (h : HasCode cr a) (m : Bool) :
    ∃ r, pkFr bridge pokeP cr (Ovum.dire a m) = some r := by
  obtain ⟨st, hd, hInv⟩ := hI
  obtain ⟨st1, hd1, hc⟩ := h
  rw [hd] at hd1
  cases hd1
  obtain ⟨r, hr⟩ := pokeP_dire_some hW hWN hInv hc m
  exact ⟨(r.1, bridge.enc cr (Ovum.dire a m) r.1 r.2), by simp [pkFr, hd, hr]⟩

/-- **(G3)** A `%dire` or a `%full` poke that returns keeps `HasCode` of every bell. -/
theorem hasCode_kept (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {cr cr' : Noun} {ov : Ovum}
    {p : Prod TM} (hI : InvFr bridge InvP cr) (hov : DireOrFull ov)
    (hp : pkFr bridge pokeP cr ov = some (p, cr')) {a : Bell} (h : HasCode cr a) : HasCode cr' a := by
  obtain ⟨st, st', hd, hInv, hp1, hd', -⟩ := poke_after hW hWN hI hov hp
  obtain ⟨st1, hd1, e, he⟩ := h
  rw [hd] at hd1
  cases hd1
  exact ⟨st', hd', e, (codeLe_poke hInv hov hp1).1 a e he⟩

/-- A `%fast` poke that returns keeps the invariant of the top and `OkX`. -/
theorem invP_fast (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {st st' : SX} {r : Bool} {q : Noun}
    {p : Prod TM} (hI : InvP st) (hok : OkX st) (hp : pokeP st (Ovum.fast r q) = some (p, st')) :
    InvP st' ∧ OkX st' := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hOk : OkKept pokeP InvP OkX :=
    okKeptX a0P (envTop softSpotP) foldP frozenP _ (fun st hI => (hI.1.1.at (A 0)).ps.invP.flags)
  have h1 : InvP st' :=
    ⟨fastKeepsGL a0P (envTop_registerFast softSpotP) (softRetX_all hWN' sccFuelX) hW' hWN'
        (finishOpt_of_softPre RunSpec.softPre) hI.1 hp,
      fastKeepsQM (armsI a0P (envTop softSpotP) foldP frozenP) rfl _ hI.2 hp⟩
  exact ⟨h1, hOk.fast st r q p st' hok h1 hp⟩

/-- **(G2)** Every bell of a call op, of a call end and of a `%hmp` op of the straight that a `%dire` or a `%full`
poke returns from a core with `KP` has code at the core the poke leaves (SC's `strClosedB`, `Total.creach_code`);
and that core has `KP`. -/
theorem good_of_poke (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) {cr cr' : Noun}
    {ov : Ovum} {b : Bell} {c : Straight TM} {new : Noun} (hI : KP cr) (hov : DireOrFull ov)
    (hp : pkFr bridge pokeP cr ov = some (Prod.ir b c new, cr')) : StrBells (HasCode cr') c ∧ KP cr' := by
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
theorem kp_poke (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) {cr cr' : Noun} {ov : Ovum}
    {p : Prod TM} (hI : KP cr) (hov : DireOrFull ov) (hp : pkFr bridge pokeP cr ov = some (p, cr')) : KP cr' := by
  obtain ⟨st, st', hd, hInv, hp1, -, -⟩ := poke_after hW hWN hI.inv hov hp
  obtain ⟨-, b, c, new, e, -⟩ := codeLe_poke hInv hov hp1
  subst e
  exact (good_of_poke hW hWN hSC hI hov hp).2

/-- **A `%fast` poke that returns keeps `KP`.** -/
theorem kp_fast (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) {cr cr' : Noun} {r : Bool}
    {q : Noun} {p : Prod TM} (hI : KP cr) (hp : pkFr bridge pokeP cr (Ovum.fast r q) = some (p, cr')) :
    KP cr' := by
  obtain ⟨st0, hd0, hI0, hCB⟩ := hI
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨hI', hok'⟩ := invP_fast hW hWN hI0 (bridge.dec_ok cr st0 hd0) hp1
  exact ⟨st', bridge.dec_enc cr _ p st0 st' hd0 hok', hI',
    hSC.fastKeepsB st0 r q p st' (hI0.1.1.at (A 0)).n hCB hp1⟩

/-- **The pill's `cor` has `KP`**: it reads as the empty state. -/
theorem kp_start : KP cor :=
  ⟨emptyN (), bridge_hd0,
    ⟨invGL_emptyN a0P libP (envTop softSpotP) foldP frozenP _ (), invQM_emptyN _ _ libP ()⟩,
    cacheBells_empty ()⟩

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

/-- **THE LAWS OF THE ONE-WAY `%dire` AT THE PILL**: `DireG` of the poke of the top on cores, the invariant `KP`
and the good bells `HasCode`, from what SC owes and the top's `hW`, `hWN`. -/
theorem direG_P (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) :
    DireG (pkFr bridge pokeP) KP HasCode where
  keep :=
    { dire := fun cr b m p cr' hI hp => kp_poke hW hWN hSC hI (Or.inl ⟨b, m, rfl⟩) hp
      full := fun cr s f p cr' hI hp => kp_poke hW hWN hSC hI (Or.inr ⟨s, f, rfl⟩) hp }
  fast := fun cr r q p cr' hI hp => kp_fast hW hWN hSC hI hp
  answered := fun cr a m hI h => dire_answered hW hWN hI.inv h m
  good := fun cr ov b c new cr' hI hov hp => strG_of_bells (good_of_poke hW hWN hSC hI hov hp).1
  kept := fun cr ov p cr' a hI hov hp h => hasCode_kept hW hWN hI.inv hov hp h

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.dire_answered
#print axioms Formalization.SkaModel.Top.hasCode_kept
#print axioms Formalization.SkaModel.Top.good_of_poke
#print axioms Formalization.SkaModel.Top.kp_start
#print axioms Formalization.SkaModel.Top.direG_P
#print axioms Formalization.SkaModel.Top.code_notVoid
