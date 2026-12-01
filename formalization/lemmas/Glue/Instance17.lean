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
G4: this is NOT a defect of `full17`.  `jet`, `fold`, `frozen` are witnesses: only `hR` reads
them (`BakeDrops` is proved at every triple), and a triple at which `hR` and `PokeParts17.full`
both hold is, by `full`, one at which the model's poke is the pill's.  `jetP` read against the
Hoon once more: `(~(has by call.cole.jets.lon) c)` is the lookup at axis 126 of the OLD jets
noun (`jets` is `[root core batt arms pend [call back]]`, line 757); `core.regs`, `arms.regs` are
the second and fourth of `[root core batt arms new]` (line 712); the seek is `&` (`A 0`) when
`dat` has no entry; `?=(^ ..)` is "a cell".  It cannot be run against the pill as a test:
`coleMatchP` is the pill's `+cole-match` read back, so what is left to check is this layout.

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

FINDING 2 (G3), REPAIRED (G4).  **`UnaryEnvIsR D hz` (`UnaryLeaves17.env`) as stated until G4 was
unsatisfiable**: it quantified over EVERY `need`, `sure`, `sof` (the premise `GateRest6Sw ..` of
`UnaryEnvIs14` that tied them to the cache had been dropped), so `D.env` would have had to give
the code of every environment at once.  A direct call compiles differently at two needs of the
callee (`Glue/Instance17Check.lean`), so the leaf was false for every `D` as soon as a reached
state has a hint-free key with a live direct call, and `full17` was vacuous.  On the real
compiler (`tools/hoon/unaryenv.hoon`): 6 of 8 reached hint-free keys hold such a call, and the
callees' needs in `nary.cache` have three shapes.  The repair (`Assemble16.lean`,
`Assemble17.lean`): `UnaryAtR` is derived from `UnaryOutD` (K's `UnaryOutR` at `D.env`), and
`UnaryOutD` from K's gate record and the restated `UnaryEnvIsR Ar D`, whose premise is the
record itself (`unaryOutD_of_gate`).

FINDING 4 (G4).  **The same leaves were asked at every `PGood6` state, and that too is
unsatisfiable**: `+compile-unary` reads the callees' needs from `nary.cache`, `PGood6` says
nothing of the straights there, and the reference is a function of the table alone
(`unaryOutD_cacheBlind`; `unaryenv.hoon`, `%doc`).  They are now asked where the pokes run
`+compile-unary` (`UnaryRun`; `Rd14` says "reached").

FINDING 3.  **`StableDR` needs a masked `env`**: `PiecesEq.env` compares the two environments
as FUNCTIONS of the callee, so a `D` whose `env` is the table's at every bell (`envOf CODE ..`)
fails it at the first poke that adds a bell (`cod` and `need` are `none` before and `some` after,
at the new bell).  `envD` therefore answers only at the bells `b` reaches (`Compiler.Reach`),
which an old bell keeps across `+ska-poke` (`reach_frame`, from P's `reach_old`).  What is left
of `StableDR` is the record `FrameAt` (the flags, the final data and the inlined nomm of an old
bell are kept), asked at every poke as `FramePoke`.
G4: that the mask cuts nothing the compile reads is no longer a hidden assumption: it is inside
the leaves `FinTabOK.env` (the code under the gate's environment is the code under the masked
`envD`) and `FinTabOK.scc`.  Its proof is the congruence of the runs in the environment (they
read `env` at the `%2` info bells of the nomm they compile, which are among the callees
(`InfoCalls`) and, for the inlined nomm, among the bells `b` reaches); that lemma does not exist
yet, and it would also turn `UnaryEnvIsR` into a callee-wise equation.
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

/-! ## FINDING 2 (G3) and its repair (G4): the leaves of `+compile-unary` -/

/-- **`UnaryOutD` asked at every `PGood6` state is blind to the cache** (G4): if the pill's
`+compile-unary` at a hint-free key were the model at `D.env` at EVERY `PGood6` state (as
`UnaryOutD`, `UnaryAtR`, `UnaryCacheOKR` and `CompStateOnR.unary` at `Rd17` asked until G4),
two states with the same table, jets noun and `jets-hot` and two caches would give the same
code.  False on the real compiler: `+compile-unary` reads a callee's need from `nary.cache`, and
`PGood6` has no clause on the straights of `nary.cache` (`tools/hoon/unaryenv.hoon`, `%doc`: the
callee's entry replaced by another bell's, the caller's code differs).  So those leaves are now
asked where the pokes run `+compile-unary` (`UnaryRun`, `Assemble16.lean`). -/
theorem unaryOutD_cacheBlind {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}
    (hK : ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → FinMap.get st.long.code b = some e →
      Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r → e.nomm.noHint = true →
      Comp.finishLUCMR (S := CSet) (D.env st.long st.jets st.hot b true) e.nomm = some r.1.1)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} {c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    {r r' : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hg : PGood6 OptTotal st) (hg' : PGood6 OptTotal { st with cache := c' })
    (he : FinMap.get st.long.code b = some e) (hn : e.nomm.noHint = true)
    (h1 : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r)
    (h2 : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot c' = some r') : r.1.1 = r'.1.1 :=
  Option.some.inj ((hK st b e r hg he h1 hn).symm.trans (hK { st with cache := c' } b e r' hg' he h2 hn))

/-! ## What the final data `T` must satisfy, in ONE record -/

/-- **What `T` must satisfy** (G4): every hypothesis of `full17` at `ArP`, `DOf T` that reads
`T`, each a field.  `T` is the final data of the SCC loop (`need`, `sure`, `sof`, `ord` per
table, `jets-hot` and bell); a `T` DEFINED from a model of the loop (track I's `compileSccIn`,
`Ska/SccLoop.lean`, is over an abstract member compile `Cfg`; its instance at the real compile
does not exist yet) would make each field a statement about that model.
* `env`: the tie of K's gate to `DOf T` (`UnaryEnvIsR`): the needs the caches hold where the
  pokes run `+compile-unary` are `T`'s.
* `cache`, `scc`, `answers`, `root`: the pill's compiles against the reference at `DOf T`.
* `callee`: the needs `T` gives are those of the reference's n-ary forms (`T` IS a fixed point
  of the loop: the equation that pins `T.need`).
* `inFrag`, `optPill`, `ring`, `soft`: the model's forms at `DOf T` are in the classes, are
  optimized by the pill, erase their rings; the soft forms.
* `frame`: `T` at an old bell is kept by `+ska-poke` (`StableDR` by `stableDR_of_frame`). -/
structure FinTabOK (T : FinTab) (FM : MonoClassH) (FN : NaryClass) : Prop where
  env : UnaryEnvIsR ArP (DOf T)
  cache : UnaryCacheOKR ArP (refS (DOf T)) true
  scc : ∀ (st : PSt) b q m c', I17 st → ArP.sccOf b st.long st.cache.sccs = some q →
    ArP.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot st.cache →
    (∀ b' s, Treap.get m b' = some s → ∃ s', refS (DOf T) st.long st.jets st.hot b' false = some s' ∧ SameO ArP s s') ∧
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot c'
  answers : ∀ (st : PSt) b m s, Rd17 ArP st b → InvSR ArP libP (refS (DOf T)) st →
    refS (DOf T) st.long st.jets st.hot b m = some s → (compileStep ArP st b m).isSome
  inFrag : InFragOnH CSet ArP libP (noRingD (DOf T)) snP (refN ArP (refS (DOf T))) FM FN Tr14
  optPill : ∀ long jets hot b m s, InvB libP long → Tr14 long jets hot → ref0 (DOf T) long jets hot b m = some s →
    nock (C optBody (C s.toNoun optC)) optBody = some (ArP.optimize s).toNoun
  callee : ∀ long jets hot b m, InvB libP long → Tr14 long jets hot →
    Comp.CalleeNeeds ((DOf T).env long jets hot b m) (refN ArP (refS (DOf T)) long jets hot)
  frame : FramePoke ArP T
  soft : SoftLeaves ArP (DOf T)
  root : RootAnswersOnR ArP libP (refS (DOf T)) I17

/-! ## The top theorem at the concrete arms and data -/

/-- **`Full` at the concrete arms `ArP` and data `DOf T`**: `full17` with the route
(`route17`), `RingBlindD` (`ringBlind_DOf`), `InlPill` (`inlPill_DOf`) and `StableDR` (from the
frame) discharged.  What it still asks, in two groups: what does NOT read `T` (the poke side
`hP`, K's gate `hG` and P's flags `hFl`, H's `hO`, Q's `hQ`, the class leaves `hK`), and what
`T` must satisfy (`hT : FinTabOK T FM FN`). -/
theorem full17_inst (T : FinTab) {FM : MonoClassH} {FN : NaryClass} (hP : PokeParts17 ArP)
    (hG : GateRest8All flagsOf OptTotal) (hFl : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hO : OptRing ArP) (hQ : SndFrame ArP) (hK : ClassLeavesH CSet libP FM FN) (hT : FinTabOK T FM FN) : Ska.Full :=
  full17 ArP (DOf T) route17 hP ⟨hG, hFl, hT.env, hT.cache⟩
    ⟨hT.scc, hT.answers, hT.inFrag, hT.optPill, inlPill_DOf T, hT.callee, hO⟩
    ⟨ringBlind_DOf T, stableDR_of_frame route17 (hP.leaves route17 hG hFl).good9 hT.frame, hQ⟩ hT.soft hK ⟨hT.root⟩

end Glue
end SkaModel
end Formalization
