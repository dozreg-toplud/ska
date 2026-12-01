import lemmas.Glue.Assemble17
import lemmas.Compiler.PokeLinkFlags

/-!
# The top theorem at CONCRETE arms and data (track G3, 2026-12-01)

`full17 Ar D hR hP hU hC hS hSo hK hH : Ska.Full` (`Glue/Assemble17.lean`) is stated for any
arms `Ar` and any data `D`.  Here: the concrete arms `ArP` with `route17 : Route14 ArP ..` (every
field `rfl`), the concrete data `DOf T`, the leaves on `D` at it, and `full17_inst`.

## 1. The map: each field of `Route14`, the definition it names, and where the pill is linked

| field | right-hand side | kind | link to the pill |
|---|---|---|---|
| `env.he` | `heSock` (`Compiler/HeSock.lean`) | model | used by `pokeModel_fullReachP9W` (`PokeParts17.full`, open) |
| `env.threshold` | `32` (`he-threshold`) | constant | same |
| `env.softSpot` | `softSpotF` (`Compiler/SoftSpot.lean`) | model | same |
| `env.registerFast` | `registerFastP` (`Compiler/RegisterFast.lean`) | the pill's gate READ BACK (`Classical.choose` on `regFastRun`) | by definition where the gate returns `[flag regs]` (`RegisterFastShape`) |
| `skaPoke` | `anaArmP env jet fold frozen (anaFuel ..) bakeFuel regOfP jetsOfP newOfP` (`Compiler/PokeLink.lean`) | model (`skaPokeB`: analysis, bake, new code) | `PokeParts17.full` (K's `pokeModel_fullReachP9W` from P's `SpLeavesGood`: `BakeLinkAt`, `TailEndAt`), open |
| `jetRoot` | `jetRootP` (`Compiler/PokeLinkJet.lean`) | model | inside `PokeParts17.full`; dead at reached states (`jetRoot_none_reach`) |
| `optimize` | `optimizeP` (`Compiler/PokeLinkOpt.lean`) | READ BACK (`OptAnswers`) | `optLinkOn_optimizeP`, by definition |
| `sccOf` | `sccOfP` (`Compiler/PokeLinkScc.lean`) | READ BACK | `sccLink_of` with the theorem `sccImage` |
| `compileUnary` | `compileUnaryP flagsOf` (`Compiler/CompMonoLink.lean`) | READ BACK | by definition where the image exists (`GateRest8All`, K) |
| `compileScc` | `compileSccP flagsOf` (`Compiler/PokeLinkDire.lean`) | READ BACK | `naryLinkAt_of`; `NaryImageAt` open |
| `jetsPoke` | `jetsPokeP flagsOf` (`Compiler/PokeLinkOtherModel.lean`) | model | `PokeParts17.direJets` (P), open |
| `fastPoke` | `fastPokeP` (same file) | model | `pokeModel_of_fast` (proved, P) |

FINDING 1.  `Route14` has an equation for every field of `Arms` (8) and of `Env` (4), but NONE
for its parameters `jet`, `fold`, `frozen`: any three values satisfy the route, and no other
hypothesis of `full17` names them (they are implicit arguments read off `hR`).  They are fixed
only through `Ar.skaPoke`, by `PokeParts17.full` (the pill's `%full` IS `pokeS Ar`): P's
`BakeLinkAt` is the place (`Compiler/PokeLinkRest.lean`; its `JetLinkAt` says "the gate
`jetted` is `jet`").  No concrete `jet` existed.  Here: `fold := true`, `frozen := false` (the
Hoon: `=/ bake-mode bake=~`, `fold=? !@(off:bake-mode & |)` is `&` since `off:bake-mode` does
not exist, `frozen=? !@(bake:bake-mode & |)` is `|` since `bake:bake-mode` exists), and `jetP`
the model of the gate `jetted` of `+ska-poke` (lines 1863 to 1868).  That these are the pill's is
NOT proved (it is `PokeParts17.full`).

## 2. `D`: each component, and what the real compile reads

| component | here | the Hoon |
|---|---|---|
| `inl` | `inlP`: `inlinedM` (`Glue/Inline.lean`) on the table's nomms, `calls` of the entries, `hot` (`hotP`), `single` (`singleP`), at a fuel where it answers | `+inlined` (3310): `inl.cache`, else the walk |
| `env` | `envD T`: `codeOf` / `ringOf` of the state's nouns as `envOf` (`Compiler/CompUnaryDir.lean`), the needs of the table `T`, ALL MASKED to the bells `b` reaches | `call.cole`, `code.long-ska`, `nary.cache`, `sure.cache`, `map-local` |
| `ord` | `T.ord` | `+shape-collapse` of the final pass (3520 to 3558) |
| `bake` | `bakeNeed · b.less` (`Ska/BakeNeed.lean`) | `(bake-need ned-final less.b)` (3520, 3541) |
| `optP`, `sfuel`, `optFuel` | trivial | read by no hypothesis of `full17` (only `CompRest.optEq` / `optAlias`, the old route) |

`T : FinTab` is the final data of the SCC loop (`need`, `sure`, `sof`, `ord` per table, `jets-hot`
and bell).  NO MODEL of it exists (`envP` of `Compiler/CompSccOfAny.lean` is over a parameter
`cfg`, "not done here"), so `DOf T` is concrete in everything else and `full17_inst` is stated at
every `T`.  `T` does not take the jets noun: at `jets-hot = ~` (every reached state) the needs
do not depend on it.

FINDING 2.  **`UnaryEnvIsR D hz` (`UnaryLeaves17.env`) is unsatisfiable**: it quantifies over
EVERY `need`, `sure`, `sof` (the premise `GateRest6Sw ..` of `UnaryEnvIs14` that tied them to the
cache was dropped), so `D.env` would have to give the code of every environment at once:
`unaryEnvIsR_blind`.  A direct call compiles differently at two needs of the callee
(`Glue/Instance17Check.lean`), so the leaf is false for every `D` as soon as a reached state has
a hint-free key with a live direct call, and then `full17` is vacuous.  On the real compiler
(`tools/hoon/unaryenv.hoon`): 5 of 7 reached hint-free keys hold such a call, and the callees'
needs in `nary.cache` have three shapes.  The truthful leaf is
`UnaryOutD` (K's `UnaryOutR` at `D.env`); `unaryAtR_of_outD` derives `UnaryAtR` from it, and
`unaryOutD_of` shows it is implied by the old pair.

FINDING 3.  **`StableDR` needs a masked `env`**: `PiecesEq.env` compares the two environments
as FUNCTIONS of the callee, so a `D` whose `env` is the table's at every bell (`envOf CODE ..`)
fails it at the first poke that adds a bell (`cod` and `need` are `none` before and `some` after,
at the new bell).  `envD` therefore answers only at the bells `b` reaches (`Compiler.Reach`),
which an old bell keeps across `+ska-poke` (`reach_frame`, from P's `reach_old`).  What is left
of `StableDR` is the record `FrameAt` (the flags, the final data and the inlined nomm of an old
bell are kept), asked at every poke as `FramePoke`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## The concrete arms -/

/-- **The parameter arms of the analysis**: `+he-sock`, `+soft-spot`, `+register-fast` (the
pill's, read back), `he-threshold`. -/
noncomputable def envP : Env Noun := ⟨heSock, softSpotF, registerFastP, 32⟩

/-- **The gate `jetted` of `+ska-poke`** (lines 1863 to 1868): `c` is a key of
`call.cole.jets.lon`, or `+cole-match` of `c` at its `seek` (`&` when `dat` has no entry) on
`core.regs`, `arms.regs` and the hot jets gives a ring.  `hot` is `jets-hot`, `j` the old jets
noun, `reg` the registrations after the analysis.  Where the pill's `+cole-match` crashes the
model says `false`. -/
noncomputable def jetP (hot j : Noun) (dat : Bell → Option Datum) (reg : Noun) (b : Bell) : Bool :=
  match j, reg with
  | Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell ca _))))),
    Noun.cell _ (Noun.cell co (Noun.cell _ (Noun.cell ar _))) =>
    (match getF mugF b.toNoun ca with
      | some (Noun.cell _ _) => true
      | _ => false) ||
    (match coleMatchP b.toNoun (((dat b).map fun d => d.seek.toNoun).getD (A 0)) co ar hot with
      | some (Noun.cell _ _) => true
      | _ => false)
  | _, _ => false

/-- **The concrete arms**: each field is the right-hand side of its `Route14` equation, at
`envP`, `jetP`, `fold = &`, `frozen = |`. -/
noncomputable def ArP : ArmsP where
  skaPoke := anaArmP envP jetP true false (anaFuel envP regOfP) bakeFuel regOfP jetsOfP newOfP
  jetRoot := jetRootP
  sccOf := sccOfP
  compileUnary := compileUnaryP flagsOf
  compileScc := compileSccP flagsOf
  optimize := optimizeP
  jetsPoke := jetsPokeP flagsOf
  fastPoke := fastPokeP

/-- **The route holds at the concrete arms**, every field by definition. -/
theorem route17 : Route14 ArP envP jetP true false bakeFuel :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The concrete data -/

/-- **The final data of the SCC loop** (no model exists: the one parameter of `DOf`): per table,
`jets-hot` and bell, the callee's need and sure need as the compile reads them, the test `sof`
of the caller, and the shape of `+shape-collapse` in the final pass. -/
structure FinTab where
  need : LongB FinMap → Noun → Bell → Option NeedOrd
  sure : LongB FinMap → Noun → Bell → NeedOrd
  sof : LongB FinMap → Noun → Bell → Nomm → Nomm → Nomm → Bell → NeedOrd → Bool
  ord : LongB FinMap → Noun → Bell → NeedOrd
  /-- the pessimized need of the final pass, when it has one (`CompData.pes`) -/
  pes : LongB FinMap → Noun → Bell → Option NeedOrd

/-- `call.cole` of a jets noun (axis `126`; axis `190` of `[jets calls]`). -/
def coleP (j : Noun) : Noun := (slot? 126 j).getD (A 0)

/-- **`hot` of `+inlined`** (3322): the callee's ring in `call.cole` has a driver in `jets-hot`. -/
noncomputable def hotP (j h : Noun) (c : Bell) : Bool :=
  match ringOf (coleP j) c with
  | some r =>
    (match getF mugF r h with
      | some (Noun.cell _ _) => true
      | _ => false)
  | none => false

/-- At `jets-hot = ~` no callee is hot. -/
theorem hotP_empty (j : Noun) : hotP j (A 0) = fun _ => false := by
  funext c
  unfold hotP
  cases ringOf (coleP j) c with
  | none => rfl
  | some r => rfl

/-- `d ∈ calls.long-ska c`. -/
noncomputable def callsP (L : LongB FinMap) (c d : Bell) : Bool :=
  match FinMap.get L.code c with
  | some e => (FinMap.get e.calls d).isSome
  | none => false

open Classical in
/-- `+scc-of c` is `{c}`. -/
noncomputable def singleP (L : LongB FinMap) (c : Bell) : Bool := decide (∀ d, InScc L.code c d → d = c)

open Classical in
/-- **`+inlined` as the model `inlinedM`** on the table, at a fuel where it answers, for a given
test `hot`. -/
noncomputable def inlOf (L : LongB FinMap) (hot : Bell → Bool) (b : Bell) : Option Nomm :=
  if hx : ∃ fuel nm, inlinedM (realOf L.code) (callsP L) hot (singleP L) fuel b = some nm then
    inlinedM (realOf L.code) (callsP L) hot (singleP L) (Classical.choose hx) b
  else none

/-- **The inlined nomm of a bell.** -/
noncomputable def inlP (L : LongB FinMap) (j h : Noun) (b : Bell) : Option Nomm := inlOf L (hotP j h) b

open Classical in
/-- **The environment of the calls in the compile of `b`**: `envOf` of the state's code noun
and `call.cole` (`Compiler/CompUnaryDir.lean`) at the needs of `T`, answering only at the bells
`b` reaches through `calls` (FINDING 3). -/
noncomputable def envD (T : FinTab) (L : LongB FinMap) (j h : Noun) (b : Bell) : Comp.CallEnv where
  need := fun c => if Compiler.Reach L.code b c then T.need L h c else none
  sure := fun c => if Compiler.Reach L.code b c then T.sure L h c else NeedOrd.none
  pure := fun c => if Compiler.Reach L.code b c then (Compiler.codeOf (codeNoun flagsOf L.code) c).getD false else false
  ring := ringOf (coleP j)
  cod := fun c => if Compiler.Reach L.code b c then Compiler.codeOf (codeNoun flagsOf L.code) c else none
  sof := T.sof L h b

/-- **The concrete data**, over the final data `T` of the SCC loop. -/
noncomputable def DOf (T : FinTab) : CompData FinMap (TreapMap mugF) Noun Noun where
  inl := inlP
  env := fun L j h b _ => envD T L j h b
  ord := fun L _ h b => T.ord L h b
  bake := fun _ _ _ b nd => Comp.bakeNeed nd b.less
  pes := fun L _ h b => T.pes L h b
  optP := ⟨fun _ bl _ _ => some (false, bl), fun bl _ _ => some bl, fun bl => some bl⟩
  sfuel := 0
  optFuel := fun _ => 0

/-! ## The leaves on `D` at `DOf T` -/

/-- **`InlPill` at `DOf T`, by definition** (`CompLeaves16.inlPill`: the pill half is now inside
`CompLeaves16.scc`, which says what `+compile-scc` compiles). -/
theorem inlPill_DOf (T : FinTab) : InlPill libP (DOf T) := by
  intro long jets hot b nm _ h
  have h' : inlOf long (hotP jets hot) b = some nm := h
  unfold inlOf at h'
  split at h'
  · exact ⟨_, _, _, _, h'⟩
  · cases h'

/-- Two environments that agree outside `ring` are the same without rings. -/
theorem noRing_ext {e e' : Comp.CallEnv} (h1 : e.need = e'.need) (h2 : e.sure = e'.sure) (h3 : e.pure = e'.pure)
    (h4 : e.cod = e'.cod) (h5 : e.sof = e'.sof) : e.noRing = e'.noRing := by
  cases e
  cases e'
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- **`RingBlindD` at `DOf T`** (`StableLeaves.ringBlind`), for every `T`: the jets noun enters
`DOf T` through the rings (erased) and through `hot`, which is empty at `jets-hot = ~`. -/
theorem ringBlind_DOf (T : FinTab) : RingBlindD (DOf T) := by
  intro L j j' b nb _ _
  refine ⟨fun _ => noRing_ext rfl rfl rfl rfl rfl, ?_, rfl, rfl, rfl⟩
  show inlOf L (hotP j (A 0)) b = inlOf L (hotP j' (A 0)) b
  rw [hotP_empty, hotP_empty]

/-- **What `StableDR` asks of a poke at an old bell `b`**, piece by piece, beyond the bells `b`
reaches (proved: `reach_frame`): their flags (P: `flagsOf_poke`), their final data and `b`'s own
(I: the loop's frame), and `b`'s inlined nomm (the frame of `inlinedM`). -/
structure FrameAt (T : FinTab) (L : LongB FinMap) (j h : Noun) (L' : LongB FinMap) (j' : Noun) (b : Bell) : Prop where
  code : ∀ c, Compiler.Reach L.code b c →
    Compiler.codeOf (codeNoun flagsOf L'.code) c = Compiler.codeOf (codeNoun flagsOf L.code) c
  need : ∀ c, Compiler.Reach L.code b c → T.need L' h c = T.need L h c
  sure : ∀ c, Compiler.Reach L.code b c → T.sure L' h c = T.sure L h c
  sof : T.sof L' h b = T.sof L h b
  ord : T.ord L' h b = T.ord L h b
  pes : T.pes L' h b = T.pes L h b
  inl : inlP L' j' h b = inlP L j h b

open Classical in
/-- **The pieces of `DOf T` agree where `b` reaches the same bells and the frame holds.** -/
theorem piecesEq_of_frame {T : FinTab} {L L' : LongB FinMap} {j j' h : Noun} {b : Bell}
    (hR : ∀ c, Compiler.Reach L'.code b c ↔ Compiler.Reach L.code b c)
    (H : FrameAt T L j h L' j' b) : PiecesEq (DOf T) L j h L' j' h b where
  env := fun _ => by
    refine noRing_ext (funext fun c => ?_) (funext fun c => ?_) (funext fun c => ?_) (funext fun c => ?_) H.sof.symm
    all_goals
      show (if Compiler.Reach L.code b c then _ else _) = (if Compiler.Reach L'.code b c then _ else _)
      by_cases hr : Compiler.Reach L.code b c
      · rw [if_pos hr, if_pos ((hR c).2 hr)]
        first
          | rw [H.need c hr]
          | rw [H.sure c hr]
          | rw [H.code c hr]
      · rw [if_neg hr, if_neg fun h' => hr ((hR c).1 h')]
  inl := H.inl.symm
  ord := H.ord.symm
  bake := rfl
  pes := H.pes.symm

/-- **The frame of `+ska-poke`** (the smaller statement `StableDR` reduces to at `DOf T`). -/
def FramePoke (Ar : ArmsP) (T : FinTab) : Prop :=
  ∀ (st : PSt) s f r b nb, I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r → realOf st.long.code b = some nb →
    FrameAt T st.long st.jets st.hot r.2.1 r.2.2.1 b

/-- **An old bell reaches the same bells after the poke**: an old bell of a closed table reaches after `+ska-poke`
what it reached before (P's `reach_old`, `reach_mono_old` on `addCode`). -/
theorem reach_frame {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {s f j h : Noun} {L : LongB FinMap} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f L j h = some r) (hC : CodeClosed L.code)
    {b : Bell} (hb : FinMap.get L.code b ≠ none) (c : Bell) :
    Compiler.Reach r.2.1.code b c ↔ Compiler.Reach L.code b c := by
  cases f with
  | atom _ => simp [anaArmP] at e
  | cell f1 f2 =>
    simp only [anaArmP, Option.map_eq_some_iff] at e
    obtain ⟨⟨rb, L', reg'⟩, hk, rfl⟩ := e
    unfold skaPokeB at hk
    obtain ⟨q, -, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨bg, -, e⟩ := Option.map_eq_some_iff.1 hk
    cases e
    exact ⟨fun hr => (reach_old (addsTo_addCode _ _) hC hr hb).2, reach_mono_old (addsTo_addCode _ _)⟩

/-- **`StableDR` at `DOf T` from the frame** (`StableLeaves.stableD`), on a route whose reached
states are `PGood9` (the table is closed: `PGood2.closed`). -/
theorem stableDR_of_frame {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {T : FinTab} (hR : Route14 Ar env jet fold frozen bf)
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 OptTotal st) (H : FramePoke Ar T) :
    StableDR Ar (DOf T) := by
  intro st s f r b nb hi hp hb
  have hp' := hp
  rw [hR.skaPoke] at hp'
  have hC : CodeClosed st.long.code := (hG st hi.1).good8.good7.good6.good5.good4.good3.good2.closed
  have hb' : FinMap.get st.long.code b ≠ none := fun h0 => by
    have h0' : Treap.get st.long.code b = none := h0
    simp [realOf, h0'] at hb
  exact piecesEq_of_frame (reach_frame hp' hC hb') (H st s f r b nb hi hp hb)

/-! ## FINDING 2: `UnaryEnvIsR` and its truthful form -/

/-- **`UnaryEnvIsR` makes the whole-subject compile blind to the environment**: at a hint-free
key of a `PGood6` state, any two `need`, `sure`, `sof` at which `finishLUCMR` answers give the
same code.  False at a key with a live direct call (`Glue/Instance17Check.lean`: two needs of
the callee, two codes), so no `D` has `UnaryEnvIsR D hz` once such a key is reached. -/
theorem unaryEnvIsR_blind {D : CompData FinMap (TreapMap mugF) Noun Noun} {hz : Bool} (hE : UnaryEnvIsR D hz)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} {COLE : Noun} (need need' : Bell → Option NeedOrd)
    (sure sure' : Bell → NeedOrd) (sof sof' : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    {s s' : Straight (TreapMap mugF)} (hg : PGood6 OptTotal st) (hh : hz = true → st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (hc : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hn : e.nomm.noHint = true)
    (h1 : Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some s)
    (h2 : Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need' sure' sof') e.nomm = some s') :
    s = s' :=
  Option.some.inj (((hE st b e COLE need sure sof s hg hh he hc).1 hn h1).symm.trans
    ((hE st b e COLE need' sure' sof' s' hg hh he hc).1 hn h2))

/-- **The truthful leaf** (K, I; replaces the pair `UnaryOutR`, `UnaryEnvIsR`): the pill's
`+compile-unary` at a key of a `PGood6` state is the ring model under `D.env` at a hint-free
key, and the hinted model under `D.env` without rings, up to rings, at a hinted one. -/
def UnaryOutD (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) →
    FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (e.nomm.noHint = true →
      Comp.finishLUCMR (S := CSet) (D.env st.long st.jets st.hot b true) e.nomm = some r.1.1) ∧
    (e.nomm.noHint = false → ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
      Comp.finishLUCH (S := CSet) (D.env st.long st.jets st.hot b true).noRing (snP st.long) e.nomm = some s')

/-- The old pair gives the truthful leaf. -/
theorem unaryOutD_of {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {hz : Bool}
    (hK : UnaryOutR Ar hz) (hE : UnaryEnvIsR D hz) : UnaryOutD Ar D hz := by
  intro st b e r hg hz' he hu
  obtain ⟨COLE, need, sure, sof, hcole, h1, h2⟩ := hK st b e r hg hz' he hu
  refine ⟨fun hh => (hE st b e COLE need sure sof r.1.1 hg hz' he hcole).1 hh (h1 hh), fun hf => ?_⟩
  obtain ⟨s', hs, hu1, hu2, hl⟩ := h2 hf
  exact ⟨s', hs, hu1, hu2, (hE st b e COLE need sure sof s' hg hz' he hcole).2 hf hl⟩

/-- **`UnaryAtR` from the truthful leaf** (what `unaryAtR_of` proves from the old pair). -/
theorem unaryAtR_of_outD {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {hz : Bool}
    {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    (hm : ∀ long jets hot b, ref long jets hot b true = refDHR CSet D snP long jets hot b true) (hO : OptRing Ar)
    (hK : UnaryOutD Ar D hz) (hC : UnaryCacheOKR Ar ref hz) : UnaryAtR Ar ref hz := by
  intro st b e r hg hz' he hu
  refine ⟨?_, hC st b e r hg hz' he hu⟩
  obtain ⟨h1, h2⟩ := hK st b e r hg hz' he hu
  have he' : Treap.get st.long.code b = some e := he
  rw [hm]
  simp only [refDHR, if_true, realOf, he', Option.map_some, Option.bind_some]
  by_cases hh : e.nomm.noHint = true
  · rw [if_pos hh]
    exact ⟨r.1.1, h1 hh, sameO_refl Ar _⟩
  · rw [if_neg hh]
    obtain ⟨s', hs, hu1, hu2, hl⟩ := h2 (by simpa using hh)
    exact ⟨s', hl, hO _ _ hu1 hu2 hs⟩

/-! ## The top theorem at the concrete arms and data -/

/-- **`Full` at the concrete arms `ArP` and data `DOf T`**: `full17` with the route
(`route17`), `RingBlindD` (`ringBlind_DOf`) and `StableDR` (from the frame `FramePoke`)
discharged.  What it still asks: the poke side `hP`, the `+compile-unary` leaves `hU` (whose
field `env` is unsatisfiable as stated, FINDING 2), the compile leaves `hC` (whose `inlPill` is
`inlPill_DOf T`), the frame `hF`, Q's `hQ`, the soft leaves, the class leaves, the halting
leaves. -/
theorem full17_inst (T : FinTab) {FM : MonoClassH} {FN : NaryClass} (hP : PokeParts17 ArP)
    (hU : UnaryLeaves17 ArP (DOf T))
    (hC : CompLeaves16 ArP (refS (DOf T)) (DOf T) FM FN I17 (Rd17 ArP)) (hF : FramePoke ArP T)
    (hQ : SndFrame ArP) (hSo : SoftLeaves ArP (DOf T)) (hK : ClassLeavesH CSet libP FM FN)
    (hH : HaltLeaves16 ArP (refS (DOf T)) I17) : Ska.Full :=
  full17 ArP (DOf T) route17 hP hU hC
    ⟨ringBlind_DOf T, stableDR_of_frame route17 (hP.leaves route17 hU.gate8 hU.flags).good9 hF, hQ⟩ hSo hK hH

end Glue
end SkaModel
end Formalization
