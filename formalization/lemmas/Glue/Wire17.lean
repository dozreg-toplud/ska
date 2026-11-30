import lemmas.Glue.Assemble16
import lemmas.Compiler.PokeLinkHotTop
import lemmas.Ska.BakeHaltTie
import lemmas.Ska.CompHintWGlue
import lemmas.Glue.GlueConsFragC

/-!
# The wiring of the seventeenth pass (track G): what the other tracks proved, as `gap17` uses it

Each item is a small lemma; `Assemble17.lean` puts them together.

* **The invariant on P's `PGood9`** (track P, `PokeLinkHot*.lean`): `I17 := I14 ∧ PGood9 OptTotal`
  and `Rd17 := Rd14 ∧ jets-hot = ~`; `invStart17` (`good9_empty`); the poke record
  `PokeLeaves17` (`model`, `good9`: every reached state is `PGood9`, the second half of P's
  `pokeModel_fullReachP14`); `reachOn17`.  At every place the compile runs, `jets-hot = ~`
  (`Rd17`), and at every `PGood6` state the values of `call.cole` are ring nouns
  (`ringVals_of_good6`, the path of P's `reach_ringVals`).  So the `+compile-unary` leaves are
  asked only where `jets-hot = ~`: `UnaryAtR`, `UnaryOutR`, `UnaryEnvIsR`, `UnaryCacheOKR` of
  `Assemble16.lean` at `hz = true` (the copies `UnaryAtR9` and the rest are gone).
* `pokeLeaves17_of_P14`: the record from P's top as P states it.  NOT used by `gap17`: P's top
  takes the gate in the OLD record `UnaryGateAt`, whose fields `noRing : CodeNoRing` and
  `dir : DirOk` are false on the real compiler (ring code; hinted keys), and P's chain is over
  `MonoLinkGood6` (every `sc`) where K's is over `MonoLinkGood6K` (keys).  So `good9` stays K's
  leaf: P's proof of `pokeModel_fullReachP14` with K's `GateRest8` link forms.
* **The bake leaf with ties** (track Q, `BakeHaltTie.lean`): `bake17_of_dropsT` (Q's
  `bakeEnds_of_dropsT` at `bakeFuel`); `BakeDrops`'s "no tie" is FALSE on the real compiler, so
  the leaf is `BakeDropsT`.
* **J's wider hinted class** (`CompHintWGlue.lean`): `HintLeaves S lib HintClsBW` and
  `classLeavesH_hint (rawMonoH_hintClsW lib)` (RefSideH, parametrized by the hinted class; the
  copies `HintLeavesW`, `classLeavesH_hintW` are gone).
* **C's `ConsFragB`** (`GlueConsFragC.lean`): `consFragB_fragX`: it lies in `FragX`, so it adds
  nothing to the class (recorded only).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## The invariant on `PGood9` -/

/-- **The invariant of reached states, seventeenth pass**: `I14` and P's `PGood9` (so
`jets-hot = ~` and the ring values of `call.cole`). -/
def I17 (st : PSt) : Prop := I14 st ∧ PGood9 OptTotal st

/-- **Where the compile step runs**: `Rd14`, and `jets-hot = ~`. -/
def Rd17 (Ar : ArmsP) (st : PSt) (b : Bell) : Prop := Rd14 Ar st b ∧ st.hot = A 0

theorem invStart17 : I17 emptySt := ⟨invStart14, good9_empty OptTotal libP⟩

/-- **The leaves of the poke side, on `PGood9`** (K): `model` as `gap16`, and every reached
state is `PGood9` (the second half of P's `pokeModel_fullReachP14`, once K's gate record is in
the form P's chain takes). -/
structure PokeLeaves17 (Ar : ArmsP) : Prop where
  /-- K: `pokeModel_fullReachP9W` (from `GateRest8All`) with P's `PokeOther13`. -/
  model : Assembly.PokeModel (liftPoke (enc flagsOf) (pokeS Ar))
  /-- K (P's chain): every reached state is `PGood9`. -/
  good9 : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 OptTotal st

/-- `PokeLeaves17` gives `gap16`'s record. -/
theorem pokeLeaves16_of_17 {Ar : ArmsP} (h : PokeLeaves17 Ar) : PokeLeaves16 Ar :=
  ⟨h.model, fun st hst => (h.good9 st hst).good8.good7.good6⟩

/-- **`PokeLeaves17` from P's top as P states it** (NOT used by `gap17`: `hG` is the old record
`UnaryGateAt`, with `noRing : CodeNoRing` and `dir : DirOk`, false on the real compiler at ring
code and at hinted keys). -/
theorem pokeLeaves17_of_P14 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hL : SpLeavesGood9 OptTotal env jet fold frozen bf jetsOfP newOfP) (hRG : AnaRegsGood env)
    (hG : ∀ st b sc, PGood6 OptTotal st → ∃ (NM CA V COLE SC0 : Noun) (env : Comp.CallEnv) (inl : Noun → Option Nomm)
      (n : Nomm) (ht : Noun → Nat) (D : Bell → Prop), UnaryGateAt flagsOf st b sc NM CA V COLE SC0 env inl n ht D)
    (hU : UnaryKeeps Ar OptTotal) (hCK : UnaryCacheKeeps Ar OptTotal) (hUS : UnarySccsIs Ar)
    (hX : OtherKeeps9 flagsOf OptTotal) (hO : PokeOther13 Ar) : PokeLeaves17 Ar :=
  have H := pokeModel_fullReachP14 Ar env hR.he hR.threshold hR.softSpot hR.registerFast libP hR.skaPoke
    hR.jetRoot hR.optimize hR.sccOf hR.compileUnary hL hRG hG hU hCK hUS hX
  ⟨pokeModel_of_fullOther H.1 hO, H.2⟩

/-- **The reached states on `PGood9`**, as `ReachOn` asks. -/
theorem reachOn17 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hP : PokeLeaves17 Ar) : ReachOn Ar I17 (Rd17 Ar) where
  now := fun st b hi => ⟨(reachOn16 hR (pokeLeaves16_of_17 hP)).now st b hi.1, hi.2.hot⟩
  ana := fun st s f r hi hr => ⟨(reachOn16 hR (pokeLeaves16_of_17 hP)).ana st s f r hi.1 hr, hi.2.hot⟩
  kept := by
    intro st ov p st' hi hh h
    have h1 := (reachOn16 hR (pokeLeaves16_of_17 hP)).kept st ov p st' hi.1 hh h
    exact ⟨h1, hP.good9 st' h1.1⟩

/-- **The values of `call.cole` are ring nouns at every `PGood6` state** (the clause P's
`reach_ringVals` reads, available below `PGood9`). -/
theorem ringVals_of_good6 {st : PSt} (hg : PGood6 OptTotal st) :
    ∃ cm, slot? 126 st.jets = some cm ∧ IsMap mugF cm ∧ ∀ k v, Get cm k v → ∃ n : Ring, v = n.toNoun :=
  hg.good5.good4.good3.good2.good.jets.1

/-! ## The bake leaf with ties (Q) -/

/-- **The bake leaf from Q's tie-tolerant measure** (`bakeEnds_of_dropsT` at `bakeFuel`). -/
theorem bake17_of_dropsT {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} (h : BakeDropsT (M := FinMap) libP env jet fold frozen (anaFuel env regOfP) regOfP) :
    BakeEnds libP env jet fold frozen (anaFuel env regOfP) (bakeFuel (M := FinMap)) regOfP :=
  bakeEnds_of_dropsT h

/-! ## C's `ConsFragB`: inside `FragX` -/

variable {S : Type} [Comp.HoonSet S]

/-- **`ConsFragB` lies in `FragX`** (C's `consFragM_fragXM`): the class of C's new contract adds
no member to `gap17`'s class, which has `FragX` already. -/
theorem consFragB_fragX {env : Comp.CallEnv} {N : Needs} {bl : Bell} {nm : Nomm} (h : ConsFragB env N bl nm) :
    liftMC (FragXM S) env N bl nm :=
  consFragM_fragXM ⟨bl.fol, h⟩

end Glue
end SkaModel
end Formalization
