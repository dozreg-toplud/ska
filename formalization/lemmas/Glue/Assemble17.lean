import lemmas.Hoon.CueLink
import lemmas.Glue.Wire17
import lemmas.Glue.LeafStable
import lemmas.Ska.BakeTotal
import lemmas.Glue.LibPillFormat
import lemmas.Glue.RefSoft
import lemmas.Glue.UnaryGate8
import lemmas.Glue.PokeOtherFast
import lemmas.Glue.PokeDireReach

/-!
# The assembly, seventeenth pass (track G): the leaves across the pokes derived

ONE theorem, `gap17`: all eight fields of `Assembly.Gap` (hence `Full`, `full17` with the
user's `CueLink`) for `lib := libP`, `pk := liftPoke (enc flagsOf) (pokeS Ar)`, and, since
2026-12-01 (G2), the SOFT reference `refS D` (`Glue/RefSoft.lean`: K's ring model `refR D` where
it answers, I's soft model `finishLFCS2` at the members whose compile makes a soft call, where
the real `+compile-scc` emits the pessimistic `%csl` / `%jsp` and `refR` is `none`: track I's
finding, `tools/hoon/softopt.hoon`), and
`InvC := liftInv (enc flagsOf) (InvSMIR Ar libP (refS D) I17)`.

It is `gap_of_leaves` (`Assemble16.lean`) at `refS D` and the reached states of P's `PGood9`:
`I17`, `Rd17`, `hz = true` (`Wire17.lean`), with `CompHypOnR` by `compHypS`, from

* the poke side `PokeParts17`, on the issued pokes only (`%full`, `%fast`, the interpreter's
  `%dire`; `PokeReach` has no other step since 2026-12-01): `full` (the `%full` poke is the
  model's, K), `fullKeeps` (`%full` keeps `PGood9` at a reached state, K), `dire` (`DireParts`:
  the hypotheses of P's `direPokeAt` and the leaf `DireOnKeys`).  `PokeLeaves17` by
  `pokeModel_of_fast` (the `%fast` case proved, P), `reach9_of` (every reached core is a `PGood9`
  state's) and `pokeDire_of` (the `%dire` case);
* the `+compile-unary` leaf `UnaryAtR` derived (`unaryAtS_of`: `unaryAtR_of` with K's
  `unaryOutR_of_gate8` from `UnaryLeaves17`), and `DireGood6` derived (P's `direGood6_route`: the
  route's `+scc-of` and the theorem `direKey_of`);
* `CompLeaves16` at `refS D` (`scc`, `answers` at `refS`; the contract side at `ref0 D` with the
  needs of `refS`);
* the four leaves across the pokes (`PokeStateR` at `refS`) NO LONGER LEAVES: `pokeState17`
  derives them by track A's theorems (`LeafStable.lean`) where `refR` answers and the soft
  leaves where it does not, from `StableLeaves` (`RingBlindD`, `StableDR` (G, on `D`),
  `SndFrame` (Q)), the route, `good9`, the record's `optRing` (H) and `ring` (K);
* `SoftLeaves` (I; its `contract` also C, J): the soft code's contract and its moves across the
  pokes;
* the bake leaf NO LONGER A HYPOTHESIS (F's `pokeBakeOK`, Q's `BakeDrops`, see LEDGER 10);
* `HaltLeaves16` at `refS D`, `I17`: `CgHalts` derived (`cgHalts_of_rg`), from `fast`,
  W's theorem `kruskalBT` and P's theorem `idxSets`; the registrations' `RegsGood` is P's `PGood7.regsOK`;
* the format leaves NO LONGER A HYPOTHESIS: track M's `formatLeaves13`.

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

/-- **The poke leaves of `gap17`** (K, P), on the pokes that are issued: `%full` (K), the
interpreter's `%dire` (`DireParts`); `%fast` is proved (P), and no `%jets` poke and no
malformed ovum is a step of `PokeReach`. -/
structure PokeParts17 (Ar : ArmsP) : Prop where
  /-- K: the pill's `%full` poke is the model's on every `CorIn` core. -/
  full : ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
    (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2
  /-- K (P's chain): the pill's `%full` keeps `PGood9`, at a reached state.  (Until 2026-12-01
  the field was `reach`, every reached core is a `PGood9` state's, which also asked the keep
  across `%dire`, `%fast` and the `%jets` pokes: now `reach9_of`.) -/
  fullKeeps : ∀ (st : PSt) s f p c', PokeReach (enc flagsOf st) → PGood9 OptTotal st →
    pokeN (enc flagsOf st) (Ovum.full s f).toNoun = some (C p c') →
    ∃ st', PGood9 OptTotal st' ∧ enc flagsOf st' = c'
  /-- P, D, K, I, N: what the interpreter's `%dire` asks (the hypotheses of `direPokeAt` and the
  leaf `DireOnKeys`). -/
  dire : DireParts Ar

/-- **Every reached core is the core of a `PGood9` state** (`reach9_of`). -/
theorem PokeParts17.reach {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (h : PokeParts17 Ar) : ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr :=
  reach9_of hR hGR hFL h.dire h.fullKeeps

/-- **`PokeLeaves17` from `PokeParts17`** (P's `pokeModel_of_fast` with `pokeDire_of`; `good9`
from `reach`). -/
theorem PokeParts17.leaves {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (h : PokeParts17 Ar) : PokeLeaves17 Ar where
  model := pokeModel_of_fast hR h.full (h.reach hR hGR hFL) (pokeDire_of hR hGR hFL h.dire (h.reach hR hGR hFL))
  good9 := fun st hst => by
    obtain ⟨st', hg, he⟩ := h.reach hR hGR hFL _ hst
    rw [enc_inj flagsOf st' st he] at hg
    exact hg

/-- **The `+compile-unary` leaves of `gap17`** (K, P, I): what `unaryAtR_of` and K's
`unaryOutR_of_gate8` ask.  (The hinted keys are in `GateRest8All` since K's record over both
halves, 2026-12-01: `GateRestH`.) -/
structure UnaryLeaves17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop where
  /-- K: `+compile-unary` is the ring model at the hint-free keys (`GateRest8`) and the hinted
  reference at the hinted keys (`GateRestH`): `GateRest8All`. -/
  gate8 : GateRest8All flagsOf OptTotal
  /-- P: the flags of the code table are loobs at `PGood6` states. -/
  flags : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code
  /-- K, I: the `env` of K's record gives what `D.env` gives. -/
  env : UnaryEnvIsR D true
  /-- I, K: `+compile-unary` keeps the cache up to rings, at `refS`. -/
  cache : UnaryCacheOKR Ar (refS D) true

/-- **`UnaryAtR` at `refS`** from `UnaryLeaves17` (the one place K's gate enters `gap17`). -/
theorem unaryAtS_of {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hO : OptRing Ar) (hU : UnaryLeaves17 Ar D) :
    UnaryAtR Ar (refS D) true :=
  unaryAtR_of refS_true hO (unaryOutR_of_gate8 hR.compileUnary hU.gate8 hU.flags) hU.env hU.cache

/-- **The leaves across the pokes, derived** (track A's theorems at `I17` where `refR`
answers, the soft leaves where it does not). -/
theorem pokeState17 {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hP : PokeLeaves17 Ar) (hS : StableLeaves Ar D) (hO : OptRing Ar)
    (hL : RingLeaves CSet libP D snP Tr14) (hSo : SoftLeaves Ar D) : PokeStateR Ar (refS D) I17 :=
  pokeStateS hR hP.good9 hS.stableD hS.sndFrame hS.ringBlind hO hL hSo

/-- **`Gap` from the named leaves of the seventeenth pass** (`gap_of_leaves` at `refS D`,
`I17`, `Rd17`, `hz = true`; `PokeStateR`, `UnaryAtR`, `DireGood6` derived). -/
theorem gap17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeParts17 Ar) (hU : UnaryLeaves17 Ar D)
    (hC : CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar)) (hS : StableLeaves Ar D)
    (hSo : SoftLeaves Ar D) (hK : ClassLeavesH CSet libP FM FN) (hH : HaltLeaves16 Ar (refS D) I17) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refS D) I17)) :=
  have hP' := hP.leaves hR hU.gate8 hU.flags
  gap_of_leaves Ar (refS D) hR hP'.model (reachOn17 hR hP') invStart17
    (compHypS (hz := true) hR (unaryAtS_of hR hC.optRing hU) (direGood6_route hR) hC
      (pokeState17 hR hP' hS hC.optRing hC.ring hSo) (fun _ _ h => ⟨h.1, fun _ => h.2⟩) hK hSo)
    hH (fun _ h => regsGood_of_ok h.2.good8.good7.regsOK) (bake16_of_drops (bakeDrops_of_ok pokeBakeOK))
    formatLeaves13

/-- **`Full` from the named leaves** (`gap17`; `CueCorrect` by track U's `Assembly.cueLink`). -/
theorem full17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeParts17 Ar) (hU : UnaryLeaves17 Ar D)
    (hC : CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar)) (hS : StableLeaves Ar D)
    (hSo : SoftLeaves Ar D) (hK : ClassLeavesH CSet libP FM FN) (hH : HaltLeaves16 Ar (refS D) I17) : Ska.Full :=
  Assembly.full_of (gap17 Ar D hR hP hU hC hS hSo hK hH) Assembly.cueLink

/-- **The assembly on `gap15`'s classes with J's hinted class** (`HintClsBX`, of `hcX`: its raw
contract is J's `rawMonoH_hintClsX`, no premise; the class leaves `ClassLeaves15` at it). -/
theorem gap17_plainH (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeParts17 Ar) (hU : UnaryLeaves17 Ar D)
    (hC : CompLeaves16 Ar (refS D) D (FM15 CSet libP HintClsBX) (FN15 CSet libP) I17 (Rd17 Ar))
    (hS : StableLeaves Ar D) (hSo : SoftLeaves Ar D) (hL : ClassLeaves15 CSet libP HintClsBX)
    (hH : HaltLeaves16 Ar (refS D) I17) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refS D) I17)) :=
  gap17 Ar D hR hP hU hC hS hSo (classLeaves15_of (fun snd => rawMonoH_hintClsX libP snd) hL) hH

end Glue
end SkaModel
end Formalization
