import lemmas.Link.State.PokeCrash
import lemmas.Total.CodeClosed

/-!
# (CODE-CLOSED) at the frame bridge (track ST, run two, 2026-12-23)

Route (O) of the `%dire` half of the pill link (ruled by the coordinator, 2026-12-23): the pill's poke is asked at
a `%dire` only where the model returns, and the interpreter's lemmas get "the model returns at this bell" from an
invariant on the straight they run.  The totality track has the facts on states (`lemmas/Total/CodeClosed.lean`:
`dire_code`, `full_code`, `creach_code`, `direAnswersN`) and over the old bridge (`StBridge`, `pkOf`: `direGapC`,
`direGapS`).  Here they are at the frame bridge (`Frame.bridge`, `pkFr`) and the data of the pill, in the form of
three laws about `pkFr bridge pokeP`:

* `HasCode cr a`: the core `cr` reads as a state whose code table has the bell `a`;
* **(G1) `dire_answered`**: at a core with the invariant, a `%dire` poke returns at a bell with code, in either
  mode;
* **(G3) `hasCode_kept`**: a `%dire` or a `%full` poke that returns keeps `HasCode` of every bell;
* **(G2) `good_of_poke`**: UNDER `StrClosedP`, every bell of a call op, of a call end and of a `%hmp` op of the
  straight that a `%dire` or a `%full` poke returns has code at the core the poke leaves.

**`StrClosedP`** is the totality track's `Total.StrClosed` (`lemmas/Total/CodeClosed.lean` 322, a NAMED PREMISE
there, not proved) at the pill's instance, word for word.

**`StrClosedP` IS FALSE AS STATED** (track SC, 2026-12-23): on a hit in `cache.mono` or `cache.nary` the poke
returns `optArm passesH` of the CACHED straight, and `InvXN` says of a cached straight only `OptOK` and that its key
has code; a hand-built state whose cache holds a straight that jumps to a bell with no code has `InvXN` and
refutes it.  So `good_of_poke` below has a hypothesis that does not hold.  THE REPAIR (ruled, not done here): the
invariant gets `CacheBells` (track SC's file: every straight of the two caches has its call bells reached in the
call graph from its key), and `good_of_poke` takes `CacheBells` of the state and SC's `strClosedB` in the place
of `StrClosedP`.  (G1) `dire_answered` and (G3) `hasCode_kept` do not read `StrClosedP`.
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

/-- **(CODE-CLOSED) (a) on the ops of the straight, at the pill**: `Total.StrClosed` at the instance.  Unfolded:
for every state `st` with `InvXN libP RGN st`, every `%dire` or `%full` ovum `ov`, if
`pokeP st ov = some (Prod.ir b c new, st')` then every bell of a call op, of a call end and of a `%hmp` op of `c`
is reached, in the call graph of `st'.long.code`, from `b` (`StrBells (fun a => CReach st'.long.code b a) c`).
FALSE AS STATED (a cached straight, see the header); to be replaced by track SC's `strClosedB` under `CacheBells`. -/
abbrev StrClosedP : Prop :=
  Total.StrClosed (M := FinMap) (H := Unit) a0P libP (envTop softSpotP) foldP frozenP

/-- The core reads as a state whose code table has the bell. -/
def HasCode (cr : Noun) (a : Bell) : Prop :=
  ∃ st : SX, bridge.dec cr = some st ∧ ∃ e, Treap.get st.long.code a = some e

/-- A `%dire` or a `%full` ovum. -/
def DireOrFull (ov : Ovum) : Prop := (∃ b m, ov = Ovum.dire b m) ∨ ∃ s f, ov = Ovum.full s f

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

/-- **(G2)** Under `StrClosedP`: every bell of a call op, of a call end and of a `%hmp` op of the straight that a
`%dire` or a `%full` poke returns has code at the core the poke leaves (`Total.creach_code`). -/
theorem good_of_poke (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hcl : StrClosedP) {cr cr' : Noun}
    {ov : Ovum} {b : Bell} {c : Straight TM} {new : Noun} (hI : InvFr bridge InvP cr) (hov : DireOrFull ov)
    (hp : pkFr bridge pokeP cr ov = some (Prod.ir b c new, cr')) : StrBells (HasCode cr') c := by
  obtain ⟨st, st', hd, hInv, hp1, hd', hInv'⟩ := poke_after hW hWN hI hov hp
  have hs := hcl st ov b c new st' (hInv.1.1.at (A 0)).n hov hp1
  obtain ⟨-, b', c', new', e, hb⟩ := codeLe_poke hInv hov hp1
  cases e
  have hin : CallsIn st'.long.code := (hInv'.1.1.at (A 0)).n.inv.inv.inv.callsIn
  intro k blk hk
  obtain ⟨h1, h2⟩ := hs k blk hk
  exact ⟨fun q hq => ⟨fun x hx => ⟨st', hd', creach_code hin ((h1 q hq).1 x hx) hb⟩,
      fun a ha => ⟨st', hd', creach_code hin ((h1 q hq).2 a ha) hb⟩⟩,
    fun x hx => ⟨st', hd', creach_code hin (h2 x hx) hb⟩⟩

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.dire_answered
#print axioms Formalization.SkaModel.Top.hasCode_kept
#print axioms Formalization.SkaModel.Top.good_of_poke
#print axioms Formalization.SkaModel.Top.code_notVoid
