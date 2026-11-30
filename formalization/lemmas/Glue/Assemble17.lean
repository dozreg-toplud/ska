import lemmas.Hoon.CueLink
import lemmas.Glue.Wire17
import lemmas.Glue.LeafStable
import lemmas.Ska.BakeTotal
import lemmas.Glue.LibPillFormat

/-!
# The assembly, seventeenth pass (track G): the leaves across the pokes derived

ONE theorem, `gap17`: all eight fields of `Assembly.Gap` (hence `Full`, `full17` with the
user's `CueLink`) for `lib := libP`, `pk := liftPoke (enc flagsOf) (pokeS Ar)`, the reference
`refR D` (K's ring model, as `gap16`), and
`InvC := liftInv (enc flagsOf) (InvSMIR Ar libP (refR D) I17)`.

It is `gap_of_leaves` (`Assemble16.lean`) at the reached states of P's `PGood9`: `I17`,
`Rd17`, `hz = true` (`Wire17.lean`), with

* the poke side `PokeLeaves17` (`model`; `good9`: every reached state is `PGood9`, so
  `jets-hot = ~`), and the `+compile-unary` leaves asked only where `jets-hot = ~`;
* the four leaves across the pokes (`PokeStateR`: `stable`, `jetRoot`, `jets`, `fast`) NO
  LONGER LEAVES: `pokeState17` derives them by track A's `stable16_of`, `jetRoot16_of`,
  `jets16_of`, `fast16_of` (`LeafStable.lean`) from the small leaves `StableLeaves`
  (`RingBlindD` (G, on `D`), `StableDR` (G, on `D`), `SndFrame` (Q)), the route
  (`Route14.jetRoot`, `Route14.jetsPoke`, and `Route14.fastPoke`, from which `fastSub_of` gives
  `FastSub`), `good9`, and the record's `optRing` (H), `ring` (K);
* the bake leaf NO LONGER A HYPOTHESIS: `PokeBakeOK` (two facts about each poke's datums,
  `BakeEnvOK`: `calls` and `tp`) is F's `pokeBakeOK` (`poke_calls`, `poke_bakeTP`; the
  variants' `VarsTidy` is Q's `InvB.varsTidy`), from which `bakeDrops_of_ok` (`BakeTotal.lean`)
  proves the strict measure `BakeDrops` (`bake16_of_drops`, no tie hypothesis) on the model's
  worklist `bakeLoop`, which has the pill's normal floor (`bakeOf`), as the route's `anaArmP` and
  P's `BakeLinkAt` run it (see LEDGER section 10);
* `HaltLeaves16` at `I17`: `CgHalts` derived (`cgHalts_of_rg`), from `kruskal`, `fast`
  (`RegFastRet RegsGood`: the gate returns; that it keeps `RegsGood` is `regFast_keeps`, from P's
  `idxSets`), and `root`; the registrations' `RegsGood (regOfP st.jets)` at `I17` is P's
  `PGood7.regsOK` (`regsGood_of_ok`), so no longer a leaf;
* the format leaves NO LONGER A HYPOTHESIS: track M's `formatLeaves13`
  (`Glue/LibPillFormat.lean`; its last leaf `SoftTankUnit` by `Hoon.soft_tank`).

`gap17_plainH` is the instance on `gap15`'s classes with J's hinted class `HintClsBX` (`hcX`,
the battery read from the bell's `less`; `FM15 CSet libP HintClsBX`, raw contract
`rawMonoH_hintClsX`, no premise) and C's `Frag0B` (`rawMonoH_frag0B`, no premise).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The small leaves of track A's four theorems** (`LeafStable.lean`), each with its owner. -/
structure StableLeaves (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop where
  /-- G (on `D`): at `jets-hot = ~` the ring-erased pieces of `D` do not depend on the jets noun. -/
  ringBlind : RingBlindD D
  /-- G (on `D`): `+ska-poke` keeps the ring-erased pieces of `D` at the old bells. -/
  stableD : StableDR Ar D
  /-- Q: `+sound` of the new table answers as the old one on the old hinted nomms. -/
  sndFrame : SndFrame Ar

/-- **The leaves across the pokes, derived** (track A's theorems at `I17`). -/
theorem pokeState17 {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hP : PokeLeaves17 Ar) (hS : StableLeaves Ar D) (hO : OptRing Ar)
    (hL : RingLeaves CSet libP D snP Tr14) : PokeStateR Ar D I17 where
  stable := fun st s f r b m x hi => stable16_of hR hS.stableD hS.sndFrame hO hL st s f r b m x hi.1
  jetRoot := fun st s f r out hi => jetRoot16_of (D := D) hR.jetRoot hP.good9 st s f r out hi.1
  jets := fun st p r hi => jets16_of hP.good9 hR.jetsPoke hS.ringBlind hO hL st p r hi.1
  fast := fun st rs p r hi => fast16_of hP.good9 (fastSub_of hR.fastPoke) hS.ringBlind hO hL st rs p r hi.1

/-- **`Gap` from the named leaves of the seventeenth pass** (`gap_of_leaves` at `I17`, `Rd17`,
`hz = true`; `PokeStateR` derived). -/
theorem gap17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeLeaves17 Ar)
    (hC : CompLeaves16 Ar D FM FN I17 (Rd17 Ar) true) (hS : StableLeaves Ar D) (hK : ClassLeavesH CSet libP FM FN)
    (hH : HaltLeaves16 Ar D I17) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refR D) I17)) :=
  gap_of_leaves Ar D hR hP.model (reachOn17 hR hP) invStart17 (fun _ _ h => ⟨h.1, fun _ => h.2⟩) hC
    (pokeState17 hR hP hS hC.optRing hC.ring) hK hH (fun _ h => regsGood_of_ok h.2.good8.good7.regsOK)
    (bake16_of_drops (bakeDrops_of_ok pokeBakeOK))
    formatLeaves13

/-- **`Full` from the named leaves** (`gap17`; `CueCorrect` by track U's `Assembly.cueLink`). -/
theorem full17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeLeaves17 Ar)
    (hC : CompLeaves16 Ar D FM FN I17 (Rd17 Ar) true) (hS : StableLeaves Ar D) (hK : ClassLeavesH CSet libP FM FN)
    (hH : HaltLeaves16 Ar D I17) : Ska.Full :=
  Assembly.full_of (gap17 Ar D hR hP hC hS hK hH) Assembly.cueLink

/-- **The assembly on `gap15`'s classes with J's hinted class** (`HintClsBX`, of `hcX`: its raw
contract is J's `rawMonoH_hintClsX`, no premise; the class leaves `ClassLeaves15` at it). -/
theorem gap17_plainH (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeLeaves17 Ar)
    (hC : CompLeaves16 Ar D (FM15 CSet libP HintClsBX) (FN15 CSet libP) I17 (Rd17 Ar) true)
    (hS : StableLeaves Ar D) (hL : ClassLeaves15 CSet libP HintClsBX) (hH : HaltLeaves16 Ar D I17) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refR D) I17)) :=
  gap17 Ar D hR hP hC hS (classLeaves15_of (fun snd => rawMonoH_hintClsX libP snd) hL) hH

end Glue
end SkaModel
end Formalization
