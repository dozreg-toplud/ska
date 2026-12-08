import lemmas.Glue.Assemble17
import lemmas.Compiler.PokeLinkFlags
import lemmas.Glue.SccLeaf
import lemmas.Glue.RingSoftR
import lemmas.Compiler.PokeLinkLoopTotal
import lemmas.Compiler.PokeLinkTop5
import lemmas.Glue.BakeLeaf

/-!
# The top theorem at CONCRETE arms and data (track G3, 2026-12-01)

`full17 Ar D hR hP hU hC hS hSo hK hRt : Ska.Full` (`Glue/Assemble17.lean`) is stated for any
arms `Ar` and any data `D`.  Here: the concrete arms `ArP` with `route17 : Route14 ArP ..` (every
field `rfl`), the concrete data `DOf T`, the leaves on `D` at it, and `full17_inst`.

## 1. The map: each field of `Route14`, the definition it names, and where the pill is linked

| field | right-hand side | kind | link to the pill |
|---|---|---|---|
| `env.he` | `heSock` (`Compiler/HeSock.lean`) | model | read by the analysis inside `+ska-poke`; the pill's `%full` is the model's by P's theorem `pokeFull_of`, from the leaf `SpLeavesReach` (`hSp`, open) |
| `env.threshold` | `32` (`he-threshold`) | constant | same |
| `env.softSpot` | `softSpotF` (`Compiler/SoftSpot.lean`) | model | same |
| `env.registerFast` | `registerFastP` (`Compiler/RegisterFast.lean`) | the pill's gate READ BACK (`Classical.choose` on `regFastRun`) | by definition where the gate returns `[flag regs]` (`RegisterFastShape`) |
| `skaPoke` | `anaArmP env jet fold frozen (anaFuel ..) bakeFuel regOfP jetsOfP newOfP` (`Compiler/PokeLink.lean`) | model (`skaPokeB`: analysis, bake, new code) | P's theorems `spRestReach_of_leaves`, `pokeFull_of` (`Glue/PokeDireReach.lean`) from the leaf `SpLeavesReach envP jetP true false bakeFuel` (`hSp`: `BakeLinkAt`, the pill's `+bake-graph` is `bakeGraph`; `SrEndAt`, the jets tail; `AnaRegsGood`), open |
| `jetRoot` | `jetRootP` (`Compiler/PokeLinkJet.lean`) | model | inside `pokeFull_of`; dead at reached states (`jetRoot_none_reach`) |
| `optimize` | `optimizeP` (`Compiler/PokeLinkOpt.lean`) | READ BACK (`OptAnswers`) | `optLinkOn_optimizeP`, by definition |
| `sccOf` | `sccOfP` (`Compiler/PokeLinkScc.lean`) | READ BACK | `sccLink_of` with the theorem `sccImage` |
| `compileUnary` | `compileUnaryP flagsOf` (`Compiler/CompMonoLink.lean`) | READ BACK | by definition where the image exists (`GateRest8All`, K) |
| `compileScc` | `compileSccP flagsOf` (`Compiler/PokeLinkDire.lean`) | READ BACK | `naryLinkAt_of`; `NaryImageAt` open |
| `jetsPoke` | `jetsPokeP flagsOf` (`Compiler/PokeLinkOtherModel.lean`) | model | no `%jets` poke is a step of `PokeReach` since 2026-12-01 (only `jets16_of` reads the model) |
| `fastPoke` | `fastPokeP` (same file) | model | `pokeModel_of_fast` (proved, P) |

FINDING 1.  `Route14` has an equation for every field of `Arms` (8) and of `Env` (4), but NONE
for its parameters `jet`, `fold`, `frozen`: any three values satisfy the route, and no other
hypothesis of `full17` names them (they are implicit arguments read off `hR`).  They are fixed
only through `Ar.skaPoke`, by the leaf `PokeParts17.spRest` (`SpLeavesReach` at a route of `Ar`;
until P12 the leaf `PokeParts17.full`, "the pill's `%full` IS `pokeS Ar`"): P's
`BakeLinkAt` is the place (`Compiler/PokeLinkRest.lean`; its `JetLinkAt` says "the gate
`jetted` is `jet`").  No concrete `jet` existed.  Here: `fold := true`, `frozen := false` (the
Hoon: `=/ bake-mode bake=~`, `fold=? !@(off:bake-mode & |)` is `&` since `off:bake-mode` does
not exist, `frozen=? !@(bake:bake-mode & |)` is `|` since `bake:bake-mode` exists), and `jetP`
the model of the gate `jetted` of `+ska-poke` (lines 1863 to 1868).  That these are the pill's is
NOT proved (it is the leaf `hSj : SpJetReach envP jetP` of `full17_inst`, asked AT `route17`;
until P16, 2026-12-01, the leaf was `hSp : SpLeavesReach envP jetP true false bakeFuel`, which
also asked the link of `+bake-graph`: that link is now a theorem, `bakeLinkAt_reach`, and
`spLeavesReach_of_jet` gives the old leaf from the link of the gate `jetted` and the jets tail).
G4: this is NOT a defect of `full17`.  `jet`, `fold`, `frozen` are witnesses: only `hR` and
`spRest` read them (`BakeDrops` is proved at every triple), and a triple at which `hR` and
`SpLeavesReach` both hold is, by `pokeFull_of`, one at which the model's poke is the pill's.  `jetP` read against the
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
G5 (2026-12-01): THE MASK CUTS NOTHING THE COMPILE READS, PROVED.  The runs read `env` at the
direct calls of the nomm they compile (`Ska/CompEnvCongr.lean`: `runLCMR_congr`,
`runLCHR_congr`, `runLCS2_congr`); those are bells `b` reaches (`reach_callee` for the key's
nomm, by P's `InfoCalls` and `CodeClosed`; `reach_inl` for the nomm of `+inlined`, by
`inlWalk_calls`), and there `envD T` is `envOf` of the state's nouns at `T` (`envAt_envD`).  The
one bell the hinted run reads that `InfoCalls` does not cover is the trap of a constant `%mean`
(`+mean-konst` reads its purity): the leaf `MeanCalls` (`FinTabOK.means`, P).

## 3. The record, and what is proved of it (G5, G6)

`FinTabOK T F FM FN X` is everything `full17` asks at `ArP`, `DOf T` that reads `T`, with track
I's `SccFinal` (the pill's loop at the final pass's data `F`) in it.  `T` is read callee-wise.
Theorems from the record: `unaryEnvIsR_DOf`, `dFix_DOf` (I's `DFix`), `scc_DOf` (the leaf
`CompLeaves16.scc`, restated with `CacheOKR` of the start in front: I's finding F2).
SATISFIABILITY: `finTabOK_noKeys` proves the whole record at the tables with no key (the pill's
start state), so the hypotheses on `T` do not contradict each other there.

G6 (2026-12-01): EVERY FIELD IS ASKED WHERE THE ASSEMBLY USES IT, and only at the tables in `X`.
* The contract side (`inFrag`, `optPill`, `callee`, `softContract`, `softPess`) at
  `TrOf (Rd17 ArP)`: the table, jets noun and `jets-hot` of a state where the compile step runs
  (until then: every `InvK` table, any jets noun, any `jets-hot`).
* `agree`, `softStable`, `softJets` from the reached states `I17` (until then: every table).
* G7 (2026-12-01): `answers` and `root` are GONE from the record (theorems of `Answers17.lean`
  from the returns leaf `hA : CalleeNeedsAlloc (UnaryRun ArP)`, which does not read `T`
  (`StraightReturns`, a hypothesis `hSt` until T5, is the theorem `straightReturns`), and the field `naryReturns`); `softStable` is asked at the pessimized
  forms only (`softR_poke_moves` where nothing pessimizes, from Q's `SndFrame.nary`), as
  `softJets`; the poke side is `hSj` at `route17` and `hD : DireParts ArP`.
* `full17_inst` takes the record at `X := TabReach ArP`, the tables the pokes pass through (of a
  reached state, or of `%full` after `+ska-poke` from one).
* THEOREMS NOW, out of the record: the flags and the inlined nomm of an old bell across
  `+ska-poke` (`code_frame`, `inl_frame`: `frame` asks only `FrameTab`, the final data); the soft
  move across the jets nouns where nothing pessimizes (`softR_jets_moves`: `softJets` is asked at
  the pessimized forms only).
* `env` asks that ONE record of K's gate agrees with `T`, not every record (`UnaryEnvIsR`,
  `Assemble17.lean`: the record pins the need of a callee the run drops only where the loop
  model returns).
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
reaches (proved: `reach_frame`): their flags (PROVED, G6: `code_frame`), their final data and
`b`'s own (I: the loop's frame; the open part, `FrameTab`), and `b`'s inlined nomm (PROVED, G6:
`inl_frame`). -/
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

/-- **What the frame of `+ska-poke` still asks, all of it on `T`** (G6, 2026-12-01), at an old
bell `b`: the final data of the bells `b` reaches and `b`'s own are kept (I: the loop's frame).
The other two fields of `FrameAt` are theorems now: the flags (`code_frame`, from P's
`flagsOf_loop` and `loopTotal_of`) and the inlined nomm (`inl_frame`). -/
structure FrameTab (T : FinTab) (L : LongB FinMap) (h : Noun) (L' : LongB FinMap) (b : Bell) : Prop where
  need : ∀ c, Compiler.Reach L.code b c → T.need L' h c = T.need L h c
  sure : ∀ c, Compiler.Reach L.code b c → T.sure L' h c = T.sure L h c
  sof : T.sof L' h b = T.sof L h b
  ord : T.ord L' h b = T.ord L h b
  pes : T.pes L' h b = T.pes L h b

/-- **The frame of `+ska-poke`** (the smaller statement `StableDR` reduces to at `DOf T`), at the
states whose table is in `X`: `FrameTab` at every old bell. -/
def FramePoke (Ar : ArmsP) (T : FinTab) (X : LongB FinMap → Prop) : Prop :=
  ∀ (st : PSt) s f r b nb, X st.long → I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r →
    realOf st.long.code b = some nb → FrameTab T st.long st.hot r.2.1 b

/-- **The table after `+ska-poke`**: the old one with the new code of a bake on its `vars`. -/
theorem anaArmP_code {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {s f j h : Noun} {L : LongB FinMap} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f L j h = some r) :
    ∃ (E : BEnv FinMap) (n : Nat) (bg : FinMap Bell (VarEntry FinMap) × FinMap Bell (FinMap Bell Unit)),
      bakeGraph E n = some bg ∧ E.vars = L.vars ∧ r.2.1.code = addCode L.code (newCode L.code bg.1) := by
  cases f with
  | atom _ => simp [anaArmP] at e
  | cell f1 f2 =>
    simp only [anaArmP, Option.map_eq_some_iff] at e
    obtain ⟨⟨rb, L', reg'⟩, hk, rfl⟩ := e
    unfold skaPokeB at hk
    obtain ⟨q, -, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨bg, hbg, e⟩ := Option.map_eq_some_iff.1 hk
    cases e
    exact ⟨_, _, bg, hbg, rfl, rfl⟩

/-- `+ska-poke` only adds to the code table. -/
theorem anaArmP_adds {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {s f j h : Noun} {L : LongB FinMap} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f L j h = some r) :
    ∃ nc, AddsTo L.code nc r.2.1.code := by
  obtain ⟨E, n, bg, -, -, hc⟩ := anaArmP_code e
  exact ⟨_, hc ▸ addsTo_addCode _ _⟩

/-- **An old bell reaches the same bells after the poke**: an old bell of a closed table reaches after `+ska-poke`
what it reached before (P's `reach_old`, `reach_mono_old` on `addCode`). -/
theorem reach_frame {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {s f j h : Noun} {L : LongB FinMap} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f L j h = some r) (hC : CodeClosed L.code)
    {b : Bell} (hb : FinMap.get L.code b ≠ none) (c : Bell) :
    Compiler.Reach r.2.1.code b c ↔ Compiler.Reach L.code b c := by
  obtain ⟨nc, hA⟩ := anaArmP_adds e
  exact ⟨fun hr => (reach_old hA hC hr hb).2, reach_mono_old hA⟩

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

/-! ## The mask of `envD` is harmless (G5): the runs read `env` at the bells `b` reaches -/

/-- The callees of the direct calls of a nomm are among its `%2` info bells. -/
theorem callInfos_sub_infos : ∀ (nm : Nomm) (c : Bell × Option Noun), c ∈ Comp.callInfos nm → c.1 ∈ nommInfos nm := by
  intro nm
  induction nm with
  | n0 _ => intro c h; simp [Comp.callInfos] at h
  | n1 _ => intro c h; simp [Comp.callInfos] at h
  | n3 p ihp => intro c h; exact ihp c h
  | n4 p ihp => intro c h; exact ihp c h
  | n11s _ q _ ihq => intro c h; exact ihq c h
  | cons p q ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | n5 p q ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | n7 p q ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | n10 _ p q ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | n11d _ p q _ ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | n12 p q ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | mean p _ q _ _ ihp ihq =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢; exact h.imp (ihp c) (ihq c)
  | n6 p q r ihp ihq ihr =>
    intro c h; simp only [Comp.callInfos, nommInfos, List.mem_append] at h ⊢
    exact h.imp (fun h => h.imp (ihp c) (ihq c)) (ihr c)
  | n2 p q info ihp ihq =>
    intro c h
    rcases info with _ | ⟨b, k⟩
    · simp only [Comp.callInfos, nommInfos, List.mem_append, List.nil_append, List.append_nil] at h ⊢
      exact h.imp (ihp c) (ihq c)
    · simp only [Comp.callInfos, nommInfos, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inr (by subst h; rfl)
      · exact Or.inl (Or.inl (ihp c h))
      · exact Or.inl (Or.inr (ihq c h))

/-- **The callee of a direct call of a key's nomm is reached from the key** (P's `InfoCalls` and
`CodeClosed`: the info bells are among the `calls`, which are keys). -/
theorem reach_callee {T : FinMap Bell (VarEntry FinMap)} (hC : CodeClosed T) (hI : InfoCalls T) {b : Bell}
    {c : Bell × Option Noun} {e : VarEntry FinMap} (he : FinMap.get T b = some e)
    (hc : c ∈ Comp.callInfos e.nomm) : Compiler.Reach T b c.1 :=
  have hi := callInfos_sub_infos _ _ hc
  Compiler.Reach.step ⟨e, he, hI b e he c.1 hi, (hC b e he).2 c.1 hi⟩ (Compiler.Reach.refl c.1)

/-- What `+inlined` can make a direct call of its product from the calls `l` of the nomm it
walks: one of `l`, or a direct call of the product of the recursion at the callee of one of `l`. -/
def InlFrom (go : Bell → Option Nomm) (l : List (Bell × Option Noun)) (c : Bell × Option Noun) : Prop :=
  c ∈ l ∨ ∃ c0 ∈ l, ∃ m0, go c0.1 = some m0 ∧ c ∈ Comp.callInfos m0

theorem InlFrom.mono {go : Bell → Option Nomm} {l l' : List (Bell × Option Noun)} {c : Bell × Option Noun}
    (h : ∀ x ∈ l, x ∈ l')
    (H : InlFrom go l c) : InlFrom go l' c :=
  H.elim (fun h1 => Or.inl (h c h1)) fun ⟨c0, h0, m0, hg, hm⟩ => Or.inr ⟨c0, h c0 h0, m0, hg, hm⟩

/-- A case of `inlWalk_calls` with two parts whose callees are appended. -/
local macro "inl_bin " ihp:ident ihq:ident : tactic => `(tactic| (
    intro m h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, hm⟩ := h
    subst hm
    simp only [Comp.callInfos, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ($ihp a ha c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
    · exact ($ihq d hd c hc).mono (fun x hx => by simp [Comp.callInfos, hx])))

/-- A case with one part. -/
local macro "inl_un " ihp:ident : tactic => `(tactic| (
    intro m h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, hm⟩ := h
    subst hm
    simp only [Comp.callInfos] at hc
    exact ($ihp a ha c hc).mono (fun x hx => by simp [Comp.callInfos, hx])))

/-- **The direct calls of what the walk of `+inlined` gives**: those of the nomm, and those
of the nomms it puts in place of a call. -/
theorem inlWalk_calls {calls : Bell → Bell → Bool} {hot single : Bell → Bool} {go : Bell → Option Nomm} :
    ∀ (nm m : Nomm), inlWalk calls hot single go nm = some m →
      ∀ c ∈ Comp.callInfos m, InlFrom go (Comp.callInfos nm) c := by
  intro nm
  induction nm with
  | n0 _ => intro m h c hc; simp only [inlWalk, Option.some.injEq] at h; subst h; simp [Comp.callInfos] at hc
  | n1 _ => intro m h c hc; simp only [inlWalk, Option.some.injEq] at h; subst h; simp [Comp.callInfos] at hc
  | n3 p ihp => inl_un ihp
  | n4 p ihp => inl_un ihp
  | n11s _ q _ ihq => inl_un ihq
  | cons p q ihp ihq => inl_bin ihp ihq
  | n5 p q ihp ihq => inl_bin ihp ihq
  | n7 p q ihp ihq => inl_bin ihp ihq
  | n10 _ p q ihp ihq => inl_bin ihp ihq
  | n11d _ p q _ ihp ihq => inl_bin ihp ihq
  | n12 p q ihp ihq => inl_bin ihp ihq
  | mean p _ q _ _ ihp ihq => inl_bin ihp ihq
  | n6 p q r ihp ihq ihr =>
    intro m h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    simp only [Comp.callInfos, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact (ihp a ha c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
    · exact (ihq d hd c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
    · exact (ihr e he c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
  | n2 p q info ihp ihq =>
    intro m h c hc
    rcases info with _ | ⟨c0, k⟩
    · simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, d, hd, rfl⟩ := h
      simp only [Comp.callInfos, List.mem_append, List.nil_append] at hc
      rcases hc with hc | hc
      · exact (ihp a ha c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
      · exact (ihq d hd c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
    · simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      have key : ∀ c, c ∈ Comp.callInfos (Nomm.n2 a d (some (c0, k))) →
          InlFrom go (Comp.callInfos (Nomm.n2 p q (some (c0, k)))) c := by
        intro c hc
        simp only [Comp.callInfos, List.mem_append, List.mem_singleton] at hc
        rcases hc with (hc | hc) | hc
        · exact Or.inl (by simp [Comp.callInfos, hc])
        · exact (ihp a ha c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
        · exact (ihq d hd c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
      split at h
      · obtain ⟨m0, hg, h⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl := Option.some.inj h
        split at hc
        · exact key c hc
        · simp only [Comp.callInfos, List.mem_append] at hc
          rcases hc with hc | hc
          · exact (ihp a ha c hc).mono (fun x hx => by simp [Comp.callInfos, hx])
          · exact Or.inr ⟨(c0, k), by simp [Comp.callInfos], m0, hg, hc⟩
      · obtain rfl := Option.some.inj h
        exact key c hc

/-- **The callee of every direct call of the nomm `+inlined` gives for `b` is reached from `b`.** -/
theorem reach_inlinedM {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) {hot single : Bell → Bool} :
    ∀ (fuel : Nat) (b : Bell) (m : Nomm), inlinedM (realOf L.code) (callsP L) hot single fuel b = some m →
      ∀ c ∈ Comp.callInfos m, Compiler.Reach L.code b c.1 := by
  intro fuel
  induction fuel with
  | zero => intro b m h; simp [inlinedM] at h
  | succ f ih =>
    intro b m h c hc
    simp only [inlinedM, Option.bind_eq_some_iff] at h
    obtain ⟨nb, hnb, hw⟩ := h
    have hnb' : (Treap.get L.code b).map (·.nomm) = some nb := hnb
    obtain ⟨e, he', rfl⟩ := Option.map_eq_some_iff.1 hnb'
    have he : FinMap.get L.code b = some e := he'
    rcases inlWalk_calls _ _ hw c hc with h1 | ⟨c0, h0, m0, hg, hm⟩
    · exact reach_callee hC hI he h1
    · exact (reach_callee hC hI he h0).trans (ih c0.1 m0 hg c hm)

/-- The same for `inlP`. -/
theorem reach_inl {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) {j h : Noun} {b : Bell}
    {nm : Nomm} (hn : inlP L j h b = some nm) : ∀ c ∈ Comp.callInfos nm, Compiler.Reach L.code b c.1 := by
  have h' : inlOf L (hotP j h) b = some nm := hn
  unfold inlOf at h'
  split at h'
  · exact reach_inlinedM hC hI _ b nm h'
  · cases h'

/-! ## The frame of `+ska-poke`: the flags and the inlined nomm of an old bell (G6) -/

/-- **`+ska-poke` keeps the code entry of an old bell as the compile reads it** (its `pure` flag in
`codeNoun flagsOf`): the entry stays (`addsTo_addCode`) and so do its flags (P's `flagsOf_loop`:
the SCC loop of the poke returns, `loopTotal_of`, and its solution extends the old one). -/
theorem code_frame {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {s f : Noun} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f st.long st.jets st.hot = some r)
    (hg : PGood5 Cls st) {c : Bell} (hc : FinMap.get st.long.code c ≠ none) :
    Compiler.codeOf (codeNoun flagsOf r.2.1.code) c = Compiler.codeOf (codeNoun flagsOf st.long.code) c := by
  have hN := noAx0_poke hg e
  have g4 := hg.good4
  obtain ⟨F, hF, hFt⟩ := g4.flags
  obtain ⟨E, n, bg, hbg, hEv, hcd⟩ := anaArmP_code e
  rw [hcd] at hN ⊢
  have hA := addsTo_addCode st.long.code bg.1
  have hcl := g4.good3.good2.closed
  obtain ⟨hC', -, -⟩ := addCode_closed hcl (hEv ▸ g4.good3.vars) hbg
  have hI' := infoCalls_addCode g4.info hbg
  obtain ⟨L, hL⟩ := tarjanExists (newCode st.long.code bg.1)
  obtain ⟨G, hG⟩ := loopTotal_of hA hC' hI' hN hFt L hL
  have hfl := (flagsOf_loop hA hcl g4.info hC' hI' hL hF hG c).2 hc
  cases h0 : FinMap.get st.long.code c with
  | none => exact absurd h0 hc
  | some e0 =>
    have h1 := hA.old c e0 h0
    have k1 := codeNoun_getF flagsOf (addCode st.long.code (newCode st.long.code bg.1)) c
    have k0 := codeNoun_getF flagsOf st.long.code c
    rw [show FinMap.get (addCode st.long.code (newCode st.long.code bg.1)) c = some e0 from h1] at k1
    rw [show FinMap.get st.long.code c = some e0 from h0] at k0
    rw [hfl] at k1
    have key : getF mugF c.toNoun (codeNoun flagsOf (addCode st.long.code (newCode st.long.code bg.1))) =
        getF mugF c.toNoun (codeNoun flagsOf st.long.code) := k1.trans k0.symm
    unfold Compiler.codeOf
    rw [key]


/-- What the walk of `+inlined` reads at a direct callee: the test `inlOK` and the recursion. -/
def InlLe (calls calls' : Bell → Bell → Bool) (hot hot' single single' : Bell → Bool) (go go' : Bell → Option Nomm)
    (c : Bell) : Prop :=
  hot c = hot' c ∧ single c = single' c ∧ calls c c = calls' c c ∧ ∀ m, go c = some m → go' c = some m

/-- A case of `inlWalk_le` with two parts. -/
local macro "inlle_bin " ihp:ident ihq:ident : tactic => `(tactic| (
    intro m H h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, d, hd, hm⟩ := h
    exact ⟨a, $ihp a (fun i hi => H i (by simp [Comp.callInfos, hi])) ha,
      d, $ihq d (fun i hi => H i (by simp [Comp.callInfos, hi])) hd, hm⟩))

/-- A case with one part. -/
local macro "inlle_un " ihp:ident : tactic => `(tactic| (
    intro m H h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, hm⟩ := h
    exact ⟨a, $ihp a (fun i hi => H i (by simp [Comp.callInfos, hi])) ha, hm⟩))

/-- **The walk of `+inlined` reads its parameters at the direct callees of the nomm only, and is
monotone in the recursion**: what it gives stays under parameters that agree there and a
recursion that answers more. -/
theorem inlWalk_le {calls calls' : Bell → Bell → Bool} {hot hot' single single' : Bell → Bool}
    {go go' : Bell → Option Nomm} :
    ∀ (nm m : Nomm), (∀ i ∈ Comp.callInfos nm, InlLe calls calls' hot hot' single single' go go' i.1) →
      inlWalk calls hot single go nm = some m → inlWalk calls' hot' single' go' nm = some m := by
  intro nm
  induction nm with
  | n0 _ => intro m _ h; simpa [inlWalk] using h
  | n1 _ => intro m _ h; simpa [inlWalk] using h
  | n3 p ihp => inlle_un ihp
  | n4 p ihp => inlle_un ihp
  | n11s _ q _ ihq => inlle_un ihq
  | cons p q ihp ihq => inlle_bin ihp ihq
  | n5 p q ihp ihq => inlle_bin ihp ihq
  | n7 p q ihp ihq => inlle_bin ihp ihq
  | n10 _ p q ihp ihq => inlle_bin ihp ihq
  | n11d _ p q _ ihp ihq => inlle_bin ihp ihq
  | n12 p q ihp ihq => inlle_bin ihp ihq
  | mean p _ q _ _ ihp ihq => inlle_bin ihp ihq
  | n6 p q r ihp ihq ihr =>
    intro m H h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, d, hd, e, he, hm⟩ := h
    exact ⟨a, ihp a (fun i hi => H i (by simp [Comp.callInfos, hi])) ha,
      d, ihq d (fun i hi => H i (by simp [Comp.callInfos, hi])) hd,
      e, ihr e (fun i hi => H i (by simp [Comp.callInfos, hi])) he, hm⟩
  | n2 p q info ihp ihq =>
    intro m H h
    rcases info with _ | ⟨c0, k⟩
    · simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
      obtain ⟨a, ha, d, hd, hm⟩ := h
      exact ⟨a, ihp a (fun i hi => H i (by simp [Comp.callInfos, hi])) ha,
        d, ihq d (fun i hi => H i (by simp [Comp.callInfos, hi])) hd, hm⟩
    · simp only [inlWalk, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, ha, d, hd, h⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := H (c0, k) (by simp [Comp.callInfos])
      refine ⟨a, ihp a (fun i hi => H i (by simp [Comp.callInfos, hi])) ha,
        d, ihq d (fun i hi => H i (by simp [Comp.callInfos, hi])) hd, ?_⟩
      have eok : inlOK calls' hot' single' c0 k q = inlOK calls hot single c0 k q := by
        simp only [inlOK, h1, h2, h3]
      rw [eok]
      by_cases hok : inlOK calls hot single c0 k q = true
      · rw [if_pos hok] at h ⊢
        obtain ⟨m0, hg, h⟩ := Option.bind_eq_some_iff.1 h
        exact Option.bind_eq_some_iff.2 ⟨m0, h4 m0 hg, h⟩
      · rw [if_neg hok] at h ⊢
        exact h

/-- **`+inlined` from a bell in `P` reads the table at the bells of `P`, and is monotone in the
fuel**, for a set `P` closed under the direct calls of its nomms. -/
theorem inlinedM_le {code code' : Bell → Option Nomm} {calls calls' : Bell → Bell → Bool}
    {hot hot' single single' : Bell → Bool} {P : Bell → Prop}
    (hP : ∀ b nb, P b → code b = some nb → code' b = some nb ∧ ∀ i ∈ Comp.callInfos nb,
      P i.1 ∧ hot i.1 = hot' i.1 ∧ single i.1 = single' i.1 ∧ calls i.1 i.1 = calls' i.1 i.1) :
    ∀ (f f' : Nat) (b : Bell) (m : Nomm), f ≤ f' → P b → inlinedM code calls hot single f b = some m →
      inlinedM code' calls' hot' single' f' b = some m := by
  intro f
  induction f with
  | zero => intro f' b m _ _ h; simp [inlinedM] at h
  | succ f ih =>
    intro f' b m hle hb h
    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
    simp only [inlinedM, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨nb, hnb, hw⟩ := h
    obtain ⟨hc', hI⟩ := hP b nb hb hnb
    exact ⟨nb, hc', inlWalk_le nb m (fun i hi => ⟨(hI i hi).2.1, (hI i hi).2.2.1, (hI i hi).2.2.2,
      fun m0 hg => ih f'' i.1 m0 (by omega) (hI i hi).1 hg⟩) hw⟩

/-- `inlOf` is what `inlinedM` gives at any fuel where it answers. -/
theorem inlOf_of {L : LongB FinMap} {hot : Bell → Bool} {b : Bell} {fuel : Nat} {nm : Nomm}
    (h : inlinedM (realOf L.code) (callsP L) hot (singleP L) fuel b = some nm) : inlOf L hot b = some nm := by
  have hx : ∃ fuel nm, inlinedM (realOf L.code) (callsP L) hot (singleP L) fuel b = some nm := ⟨fuel, nm, h⟩
  unfold inlOf
  rw [dif_pos hx]
  obtain ⟨nm0, h0⟩ := Classical.choose_spec hx
  have mono := inlinedM_le (code := realOf L.code) (calls := callsP L) (hot := hot) (single := singleP L)
    (P := fun _ => True) (fun b nb _ hb => ⟨hb, fun i _ => ⟨trivial, rfl, rfl, rfl⟩⟩)
  have a := mono _ (max fuel (Classical.choose hx)) b nm (Nat.le_max_left _ _) trivial h
  have c := mono _ (max fuel (Classical.choose hx)) b nm0 (Nat.le_max_right _ _) trivial h0
  rw [h0, Option.some.inj (c.symm.trans a)]

/-- `inlOf` carries to a table and a test that agree with the first on a set of bells closed under
the direct calls of its nomms. -/
theorem inlOf_le {L L' : LongB FinMap} {hot hot' : Bell → Bool} {P : Bell → Prop}
    (hP : ∀ b nb, P b → realOf L.code b = some nb → realOf L'.code b = some nb ∧ ∀ i ∈ Comp.callInfos nb,
      P i.1 ∧ hot i.1 = hot' i.1 ∧ singleP L i.1 = singleP L' i.1 ∧ callsP L i.1 i.1 = callsP L' i.1 i.1)
    {b : Bell} {nm : Nomm} (hb : P b) (h : inlOf L hot b = some nm) : inlOf L' hot' b = some nm := by
  unfold inlOf at h
  split at h
  · exact inlOf_of (inlinedM_le hP _ _ b nm (Nat.le_refl _) hb h)
  · cases h

/-- **`+inlined` of an old bell is kept when the table grows** (`AddsTo`; closed, with `InfoCalls`):
the walk reads the nomms, `calls` and SCCs of the bells the old bell reaches, all old (P's
`reach_old`, `inScc_old`). -/
theorem inlOf_adds {L L' : LongB FinMap} {nc : FinMap Bell (VarEntry FinMap)} (hA : AddsTo L.code nc L'.code)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hot : Bell → Bool) {b : Bell}
    (hb : FinMap.get L.code b ≠ none) : inlOf L' hot b = inlOf L hot b := by
  have hold : ∀ c, Compiler.Reach L.code b c →
      ∃ e, FinMap.get L.code c = some e ∧ FinMap.get L'.code c = some e := by
    intro c hr
    have hk := (reach_old hA hC (reach_mono_old hA hr) hb).1
    cases h0 : FinMap.get L.code c with
    | none => exact absurd h0 hk
    | some e => exact ⟨e, rfl, hA.old c e h0⟩
  have hdat : ∀ c, Compiler.Reach L.code b c → realOf L'.code c = realOf L.code c ∧
      singleP L' c = singleP L c ∧ callsP L' c c = callsP L c c := by
    intro c hr
    obtain ⟨e, h0, h1⟩ := hold c hr
    have h0' : Treap.get L.code c = some e := h0
    have h1' : Treap.get L'.code c = some e := h1
    refine ⟨by simp only [realOf, h0', h1'], ?_, by simp only [callsP, h0, h1]⟩
    have hk : FinMap.get L.code c ≠ none := by rw [h0]; simp
    have hs : (∀ d, InScc L'.code c d → d = c) ↔ (∀ d, InScc L.code c d → d = c) :=
      forall_congr' fun d => by rw [inScc_old hA hC hk d]
    exact decide_eq_decide.2 hs
  have hcal : ∀ c nb, Compiler.Reach L.code b c → realOf L.code c = some nb →
      ∀ i ∈ Comp.callInfos nb, Compiler.Reach L.code b i.1 := by
    intro c nb hr hn i hi
    obtain ⟨e, h0, -⟩ := hold c hr
    have h0' : Treap.get L.code c = some e := h0
    simp only [realOf, h0', Option.map_some, Option.some.injEq] at hn
    subst hn
    exact hr.trans (reach_callee hC hI h0 hi)
  have fwd : ∀ nm, inlOf L hot b = some nm → inlOf L' hot b = some nm := fun nm =>
    inlOf_le (P := Compiler.Reach L.code b) (fun c nb hr hn => ⟨(hdat c hr).1.trans hn, fun i hi =>
      have hri := hcal c nb hr hn i hi
      ⟨hri, rfl, (hdat i.1 hri).2.1.symm, (hdat i.1 hri).2.2.symm⟩⟩) (Compiler.Reach.refl b)
  have bwd : ∀ nm, inlOf L' hot b = some nm → inlOf L hot b = some nm := fun nm =>
    inlOf_le (P := Compiler.Reach L.code b) (fun c nb hr hn =>
      have hn' : realOf L.code c = some nb := (hdat c hr).1.symm.trans hn
      ⟨hn', fun i hi =>
        have hri := hcal c nb hr hn' i hi
        ⟨hri, rfl, (hdat i.1 hri).2.1, (hdat i.1 hri).2.2⟩⟩) (Compiler.Reach.refl b)
  cases h : inlOf L hot b with
  | some nm => exact fwd nm h
  | none =>
    cases h' : inlOf L' hot b with
    | none => rfl
    | some nm => rw [bwd nm h'] at h; cases h

/-- **`+ska-poke` keeps the inlined nomm of an old bell**, at `jets-hot = ~` (no callee is hot,
whatever the jets noun). -/
theorem inl_frame {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {s f j : Noun} {L : LongB FinMap} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f L j (A 0) = some r)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) {b : Bell} (hb : FinMap.get L.code b ≠ none) :
    inlP r.2.1 r.2.2.1 (A 0) b = inlP L j (A 0) b := by
  obtain ⟨nc, hA⟩ := anaArmP_adds e
  show inlOf r.2.1 (hotP r.2.2.1 (A 0)) b = inlOf L (hotP j (A 0)) b
  rw [hotP_empty, hotP_empty]
  exact inlOf_adds hA hC hI _ hb

/-- **`StableDR` at `DOf T` from the frame** (`StableLeaves.stableD`), on a route whose reached
states are `PGood9` (the table is closed: `PGood2.closed`; `jets-hot = ~`): `FrameAt` from the
frame of `T` (`FrameTab`), `code_frame` and `inl_frame`. -/
theorem stableDR_of_frame {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {T : FinTab} (hR : Route14 Ar env jet fold frozen bf)
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 OptTotal st) {X : LongB FinMap → Prop}
    (hX : ∀ st, I14 st → X st.long) (H : FramePoke Ar T X) : StableDR Ar (DOf T) := by
  intro st s f r b nb hi hp hb
  have hp' := hp
  rw [hR.skaPoke] at hp'
  have g9 := hG st hi.1
  have g5 := g9.good8.good7.good6.good5
  have hC : CodeClosed st.long.code := g5.good4.good3.good2.closed
  have hb' : FinMap.get st.long.code b ≠ none := fun h0 => by
    have h0' : Treap.get st.long.code b = none := h0
    simp [realOf, h0'] at hb
  have H' := H st s f r b nb (hX st hi) hi hp hb
  obtain ⟨nc, hA⟩ := anaArmP_adds hp'
  refine piecesEq_of_frame (reach_frame hp' hC hb')
    ⟨fun c hr => code_frame hp' g5 (reach_old hA hC (reach_mono_old hA hr) hb').1, H'.need, H'.sure, H'.sof, H'.ord,
      H'.pes, ?_⟩
  rw [g9.hot] at hp' ⊢
  exact inl_frame hp' hC g5.good4.info hb'

/-- `call.cole` of the jets noun of a `PGood6` state is the `COLE` the gates read. -/
theorem coleP_of_good {st : PSt} (hg : PGood6 OptTotal st) {COLE : Noun}
    (hc : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) : coleP st.jets = COLE := by
  obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, -, hca⟩ := gateCole_of_good hg
  rw [hca] at hc
  obtain rfl := Option.some.inj hc
  have e : slot? 126 (C r1 (C r2 (C r3 (C r4 (C pd (C ca bk)))))) = some ca := by simp [nock_exec]
  simp [coleP, hj, e]

open Classical in
/-- **THE MASK OF `envD` IS HARMLESS AT A BELL `b` REACHES**: there `envD T` is the environment
of the state's nouns (`envOf`) at any `need`, `sure`, `sof` that are `T`'s at that bell where the
call with the key `key` reads them (the need unless the key is a cell, `sure` and `sof` with no
key).  With
`reach_callee` (the key's nomm) and `reach_inl` (the nomm of `+inlined`) every bell a run reads
`env` at is such a bell (`Comp.runLCMR_congr` ..), so the mask cuts nothing the compile reads. -/
theorem envAt_envD (T : FinTab) {mono : Bool} {L : LongB FinMap} {j h : Noun} {b c : Bell} {key : Option Noun}
    {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hr : Compiler.Reach L.code b c) (hn : Comp.memoNeed key (need c) = Comp.memoNeed key (T.need L h c))
    (hs : mono = false → key = none →
      sure c = T.sure L h c ∧ ∀ x p q nd, sof x p q c nd = T.sof L h b x p q c nd) :
    Comp.EnvAt mono (envOf (codeNoun flagsOf L.code) (coleP j) need sure sof) (envD T L j h b) c key where
  need := by
    show Comp.memoNeed key (need c) = Comp.memoNeed key (if Compiler.Reach L.code b c then T.need L h c else none)
    rw [if_pos hr, hn]
  pure := by
    show (Compiler.codeOf (codeNoun flagsOf L.code) c).getD false =
      (if Compiler.Reach L.code b c then (Compiler.codeOf (codeNoun flagsOf L.code) c).getD false else false)
    rw [if_pos hr]
  ring := rfl
  cod := by
    show Compiler.codeOf (codeNoun flagsOf L.code) c =
      (if Compiler.Reach L.code b c then Compiler.codeOf (codeNoun flagsOf L.code) c else none)
    rw [if_pos hr]
  nary := fun hm hk => by
    refine ⟨?_, (hs hm hk).2⟩
    show sure c = (if Compiler.Reach L.code b c then T.sure L h c else NeedOrd.none)
    rw [if_pos hr, (hs hm hk).1]

/-! ## What the final data `T` must satisfy, in ONE record -/

/-- **Leaf (P, the analysis; a clause of the table like `InfoCalls`)**: the trap of a `%mean`
with a constant is among the `calls` of the entry (`+fol-loop` analyses the trap as a direct
call, `desk/lib/nock-compilation.hoon` 2714 to 2724, `defer &`).  The hinted `+compile-unary`
reads the purity of the trap (`+mean-konst`, 4631); this makes the trap a bell the key reaches.
Checked: `tools/hoon/meancalls.hoon`. -/
def MeanCalls (T : FinMap Bell (VarEntry FinMap)) : Prop :=
  ∀ b e, FinMap.get T b = some e → ∀ c ∈ Comp.meanBells e.nomm, FinMap.get e.calls c = some ()

/-- **What `T` must satisfy** (G4; ONE record with track I's `SccFinal` / `DFix` since G5; each
field where the assembly uses it since G6, 2026-12-01): every hypothesis of `full17` at `ArP`,
`DOf T` that reads `T`, each a field, asked at reached states (`UnaryRun`, `I17`, `Rd17`,
`TrOf (Rd17 ArP)`) whose table is in `X` (`full17_inst` takes `X := TabReach ArP`;
`finTabOK_noKeys` proves the whole record at the tables with no key).  `T` is the final data of
the SCC loop (`need`, `sure`, `sof`, `ord`, `pes` per table, `jets-hot` and bell) and `F` the
data of the pill's final pass (track I's `FinData`: environment, nomm of `+inlined`, shape of
`+collapse-shape`, the pessimized need or none).

Since the runs read an environment at the direct calls only (`Ska/CompEnvCongr.lean`), `T` is
read CALLEE-WISE, and these were fields or hidden assumptions and are THEOREMS now:
`UnaryEnvIsR` (`unaryEnvIsR_DOf`, from `env` and `means`), track I's `DFix` (`dFix_DOf`, from
`fix`), the leaf `CompLeaves16.scc` (`scc_DOf`, from `fin`, `fix`, `agree` by I's `sccAt17_of`),
that the mask of `envD` cuts nothing the compile reads (`envAt_envD`, `reach_callee`,
`reach_inl`), the flags and the inlined nomm of an old bell across `+ska-poke` (`code_frame`,
`inl_frame`), the soft move across the jets nouns where nothing pessimizes (`softR_jets_moves`),
and the ring leaves (track R2's `ringLeaves`).  What stays a leaf:
* `env` (K, I): where the pokes run `+compile-unary`, K's record holds at an environment whose
  needs at the direct calls of the key WHOSE MEMO KEY IS NOT A CELL are `T`'s (so they are a
  function of the table, not of the cache's history: `tools/hoon/unaryenv.hoon`, `%run`).  At a
  cell key the run does not read the callee's need (`b-ned` is `this`, `Comp.memoNeed`), the
  callee is not compiled and K's record does not pin its need (`GateRest8.callees` is on
  `keyBells`).  ONE record, not every record (G6): at a callee the run DROPS and never compiles,
  K's record pins the need only where the loop model returns (`UnaryEnvIsR`).
* `means` (P): `MeanCalls` of the table.
* `cache` (I, K): `+compile-unary` keeps `CacheOKR` (`UnaryCacheOKR`).
* `fin` (I, K, A, P): the pill's `+compile-scc` writes the soft model's straights at the final
  pass's data `F`, pessimized finish included (`SccFinal`).
* `fix` (I; G on `T`): the final pass's data is `T`'s: the nomm is `+inlined`'s model, the shape
  is `T.ord`, the pessimized need is `T.pes`, the environment is the table's at `T` at the direct
  calls of that nomm and, for the purity, at the traps of its constant `%mean`s (`EnvOn`; `EnvOnC`
  until track I8 gave the soft run the hint cases of `+run`), those traps are reached from the
  bell (as its callees are, `reach_inl`; so `envD`'s mask keeps their purity), and at a pessimized
  finish its ring of the bell itself is `call.cole`'s (`+coerce-soft` jumps to the bell's own
  subject version).
* `agree` (R): `SoftAgree` at the reached states, where nothing pessimizes.
* `naryReturns` (I): `+compile-scc` returns where the reference has an n-ary form (`NaryReturns`).
  (`answers` and `root`, fields until G7, are theorems from it and the leaf of
  `full17_inst` that does not read `T`, `CalleeNeedsAlloc` (`StraightReturns` is proved, T5).)
* `callee` (I, J): the needs `T` gives are those of the reference's n-ary forms (`T` IS a fixed
  point of the loop: the equation that pins `T.need`).
* `softHinted` (I, C, J; NEW, track I8): the contract of the n-ary code of a HINTED nomm (finding
  F3: no class has it); `softContract` and `softPess` are asked at hint-free nomms.
* `inFrag`, `optPill`, `softContract`, `softPess`: the model's forms at `DOf T` are in the
  classes and are optimized by the pill; the contracts of the soft forms.
* `softStable`, `softJets` (both at pessimized forms only: `softR_poke_moves`,
  `softR_jets_moves` where nothing pessimizes): the soft forms move across the pokes.  Since track
  V3 (2026-12-06) `full17_inst` no longer reads them: the two moves hold at the pessimized forms
  too, and `finTabOK_of_left` (`Glue/Linked17.lean`) builds them from the moves.
* `frame`: the final data `T` at an old bell is kept by `+ska-poke` (`FrameTab`; `StableDR` by
  `stableDR_of_frame`).

NO MODEL OF `T`: the loop model `compileSccIn` (`Ska/SccLoop.lean`) at the real member compile
`compRealS` (`Ska/SccLoopSoft.lean`) takes `RealCfg.laze`, the sweeps' compile (`+run-shape`,
`+laze-collapse`, `+laze-may`), as a PARAMETER: it has no model, so the loop's final needs
cannot be defined from the table yet.  What the record needs of `T` is exactly: `T.need` at the
direct calls with no cell key of the keys' nomms and of the nomms of `+inlined`, `T.sure` and
`T.sof` at the keyless calls of the latter, `T.ord` and `T.pes` at the bell. -/
structure FinTabOK (T : FinTab) (F : FinData) (FM : MonoClassH) (FN : NaryClass) (X : LongB FinMap → Prop) :
    Prop where
  env : ∀ (st : PSt) b (e : VarEntry FinMap) (COLE : Noun), X st.long →
    PGood6 OptTotal st → st.hot = A 0 → UnaryRun ArP st b → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint ∧
      ∀ c k, (c, k) ∈ Comp.callInfos e.nomm → (∀ x y, k ≠ some (Noun.cell x y)) → need c = T.need st.long st.hot c
  means : ∀ (st : PSt) b, X st.long → PGood6 OptTotal st → UnaryRun ArP st b → MeanCalls st.long.code
  cache : ∀ (st : PSt) b (e : VarEntry FinMap) r, X st.long → PGood6 OptTotal st → st.hot = A 0 →
    UnaryRun ArP st b → FinMap.get st.long.code b = some e →
    ArP.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot st.cache →
    CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot r.2
  /-- N10 (2026-12-04): asked at a key `b` of the code table with no `nary.cache` entry (the
  premises are in `SccFinal`): the pairs at which a `[%dire b |]` poke runs `+compile-scc`. -/
  fin : SccFinal ArP F fun st => I17 st ∧ X st.long
  /-- Track L3 (2026-12-07): the environment is compared with the table's where the final pass reads
  it (`Comp.FinOn`: the test `sof` only at the arguments the soft run passes, `SofOn` at `sofArgs ~ nm`;
  the rest as `EnvOn` asks; the ring at `b` when pessimized, the clause that stood beside).  It was
  `EnvOn` against `envOf .. (T.sof ..)`, `sof` at every argument: with `FinRest.sofIs` and
  `loop.fdata` unsatisfiable on the corpus (`checks/Glue/LeftModelSofCheck.lean`). -/
  fix : ∀ (st : PSt) b env nm ord pes, I17 st → X st.long → F st b env nm ord pes →
    inlP st.long st.jets st.hot b = some nm ∧ T.ord st.long st.hot b = ord ∧ T.pes st.long st.hot b = pes ∧
    Comp.FinOn env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (T.need st.long st.hot)
      (T.sure st.long st.hot) (T.sof st.long st.hot b)) nm b pes ∧
    ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c
  agree : ∀ (st : PSt) b x s, X st.long → I17 st → T.pes st.long st.hot b = none →
    refR (DOf T) st.long st.jets st.hot b false = some x →
    softR (DOf T) st.long st.jets st.hot b false = some s → SameO ArP s x
  naryReturns : NaryReturns ArP (refS (DOf T)) X
  inFrag : InFragOnH CSet ArP libP (noRingD (DOf T)) snP (refN ArP (refS (DOf T))) FM FN
    fun long jets hot => TrOf (Rd17 ArP) long jets hot ∧ X long
  optPill : ∀ long jets hot b m s, X long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    ref0 (DOf T) long jets hot b m = some s → nock (C optBody (C s.toNoun optC)) optBody = some (ArP.optimize s).toNoun
  callee : ∀ long jets hot b m, X long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    Comp.CalleeNeeds ((DOf T).env long jets hot b m) (refN ArP (refS (DOf T)) long jets hot)
  frame : FramePoke ArP T X
  softContract : ∀ long jets hot b nm s, X long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    refR (DOf T) long jets hot b false = none → T.pes long hot b = none →
    inlP long jets hot b = some nm → nm.noHint = true →
    softR (DOf T) long jets hot b false = some s →
    BellContract libP (refN ArP (refS (DOf T)) long jets hot) b false (ArP.optimize s)
  softPess : ∀ long jets hot b np nm s, X long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    T.pes long hot b = some np → inlP long jets hot b = some nm → nm.noHint = true →
    softR (DOf T) long jets hot b false = some s →
    BellContractAt libP (refN ArP (refS (DOf T)) long jets hot) b false (ArP.optimize s)
  softHinted : ∀ long jets hot b nm s, X long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    inlP long jets hot b = some nm → nm.noHint = false →
    softR (DOf T) long jets hot b false = some s →
    BellContractAt libP (refN ArP (refS (DOf T)) long jets hot) b false (ArP.optimize s)
  softStable : ∀ (st : PSt) s f r b np x, X st.long → I17 st → ArP.skaPoke s f st.long st.jets st.hot = some r →
    InvB libP st.long → T.pes st.long st.hot b = some np →
    softR (DOf T) st.long st.jets st.hot b false = some x →
    ∃ x', refS (DOf T) r.2.1 r.2.2.1 st.hot b false = some x' ∧ SameO ArP x x'
  /-- N10 (2026-12-04): asked at the jets noun `r.1` after a `%fast` poke of the state (until
  then at every noun `j'` as the jets: X5 2.4), as the consumer `fast16_of` has it. -/
  softJets : ∀ (st : PSt) rs p r b np x, X st.long → I17 st → ArP.fastPoke st rs p = some r →
    T.pes st.long (A 0) b = some np → softR (DOf T) st.long st.jets (A 0) b false = some x →
    ∃ x', refS (DOf T) st.long r.1 (A 0) b false = some x' ∧ SameO ArP x x'

variable {T : FinTab} {F : FinData} {FM : MonoClassH} {FN : NaryClass} {X : LongB FinMap → Prop}

open Classical in
/-- **`UnaryEnvIsR` at `DOf T`, a THEOREM** from the callee-wise field `env` (and `means` at the
hinted keys): the gate's environment agrees with the masked `envD T` at every bell the unary
run reads (`reach_callee`, `envAt_envD`). -/
theorem unaryEnvIsR_DOf (hX : ∀ st b, UnaryRun ArP st b → X st.long) (hT : FinTabOK T F FM FN X) :
    UnaryEnvIsR ArP (DOf T) := by
  intro st b e COLE hg hh hrun he hcole
  have g2 := hg.good5.good4.good3.good2
  obtain ⟨NM, CA, need, sure, sof, H, hN⟩ := hT.env st b e COLE (hX st b hrun) hg hh hrun he hcole
  refine ⟨NM, CA, need, sure, sof, H, ?_⟩
  obtain rfl := coleP_of_good hg hcole
  have hn : ∀ (c : Bell) (k : Option Noun), (c, k) ∈ Comp.callInfos e.nomm →
      Comp.memoNeed k (need c) = Comp.memoNeed k (T.need st.long st.hot c) := by
    intro c k hi
    rcases k with _ | (a | ⟨x, y⟩)
    · exact congrArg _ (hN c none hi (fun _ _ h => by cases h))
    · exact congrArg _ (hN c _ hi (fun _ _ h => by cases h))
    · rfl
  have hC : Comp.EnvOnC true (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) need sure sof)
      (envD T st.long st.jets st.hot b) e.nomm := fun c hc =>
    envAt_envD T (reach_callee g2.closed hg.good5.good4.info he hc) (hn c.1 c.2 hc) (fun h => absurd h (by simp))
  refine ⟨fun _ => hC, fun _ => ⟨hC.noRing, fun c hc => ?_, fun h => by cases h⟩⟩
  have hm := hT.means st b (hX st b hrun) hg hrun b e he c hc
  have hr : Compiler.Reach st.long.code b c :=
    Compiler.Reach.step ⟨e, he, hm, (g2.closed b e he).1 c hm⟩ (Compiler.Reach.refl c)
  show (Compiler.codeOf (codeNoun flagsOf st.long.code) c).getD false =
    (if Compiler.Reach st.long.code b c then (Compiler.codeOf (codeNoun flagsOf st.long.code) c).getD false else false)
  rw [if_pos hr]

/-- **`DFix (DOf T) F I` from the statement of the field `fix` at a state predicate `I` of `PGood6`
states** (track K60; moved here from `Glue/Linked17.lean` by track L3, so that `dFix_DOf` is its
instance): the soft model at `DOf T`'s pieces is the soft model at the final pass's data
(`Comp.FinOn.finish`, `reach_inl`, `envAt_envD`).  Track L3: `fix` compares the environment where the
final pass reads it (`Comp.FinOn`), so `envD` and `env` are compared so too. -/
theorem dFix_of_fix {T : FinTab} {F : FinData} {I : PSt → Prop} (hg : ∀ st, I st → PGood6 OptTotal st)
    (hfix : ∀ (st : PSt) b env nm ord pes, I st → F st b env nm ord pes →
      inlP st.long st.jets st.hot b = some nm ∧ T.ord st.long st.hot b = ord ∧ T.pes st.long st.hot b = pes ∧
      Comp.FinOn env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (T.need st.long st.hot)
        (T.sure st.long st.hot) (T.sof st.long st.hot b)) nm b pes ∧
      ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c) : DFix (DOf T) F I := by
  intro st b env nm ord pes cape data hi hf hl
  obtain ⟨hinl, hord, hpes, ⟨henv0, hsof, hring⟩, hmean⟩ := hfix st b env nm ord pes hi hf
  have g4 := (hg st hi).good5.good4
  have henv : Comp.EnvOn false { env with sof := T.sof st.long st.hot b } (envOf (codeNoun flagsOf st.long.code)
      (coleP st.jets) (T.need st.long st.hot) (T.sure st.long st.hot) (T.sof st.long st.hot b)) nm :=
    henv0.sofSelf (T.sof st.long st.hot b)
  have hC : Comp.EnvOn false (envD T st.long st.jets st.hot b) { env with sof := T.sof st.long st.hot b } nm :=
    ⟨fun c hc =>
    ((henv.1 c hc).trans (envAt_envD T (reach_inl g4.good3.good2.closed g4.info hinl c hc) rfl
      (fun _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩))).symm, fun c hc =>
    ((envAt_envD T (mono := true) (key := none) (hmean c (Comp.meanBells_sub_trap _ _ hc)) rfl
      (fun h => absurd h (by simp))).pure).symm.trans (henv.2.1 c hc).symm, fun _ c hc =>
    ((henv.2.2 rfl c hc).trans
      (envAt_envD T (mono := true) (key := none) (hmean c hc) rfl (fun h => absurd h (by simp))).need).symm⟩
  show ((inlP st.long st.jets st.hot b).bind fun nm' =>
    Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envD T st.long st.jets st.hot b) (snP st.long) TreapMap.tap nm'
      (T.ord st.long st.hot b) cape (fun nd => Comp.bakeNeed nd b.less)
      ((T.pes st.long st.hot b).map fun np => (b, np))) = _
  rw [hinl, Option.bind_some, hord, hpes, hl]
  exact Comp.FinOn.finish (env := envD T st.long st.jets st.hot b) (env' := env)
    ⟨hC, fun a ha nd => (hsof a ha nd).symm, fun h => (hring h).symm⟩ (snP st.long) TreapMap.tap ord cape _

/-- **Track I's `DFix` at `DOf T`, a THEOREM** from the callee-wise field `fix`: `dFix_of_fix` at
`I := fun st => I17 st ∧ X st.long`. -/
theorem dFix_DOf (hT : FinTabOK T F FM FN X) : DFix (DOf T) F fun st => I17 st ∧ X st.long :=
  dFix_of_fix (fun st hi => hi.1.2.good8.good7.good6) fun st b env nm ord pes hi hf =>
    hT.fix st b env nm ord pes hi.1 hi.2 hf

/-- **The pill's `+compile-scc` crashes at a bell that is no key** (P's `cscG_noKey` read
through `compileSccP`). -/
theorem compileScc_noKey {st : PSt} {b : Bell} {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hg : PGood6 OptTotal st) (hb : FinMap.get st.long.code b = none)
    (hq : ArP.sccOf b st.long st.cache.sccs = some q) :
    ArP.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = none := by
  have hG := cscG_noKey hg.good5.good4.good3.good2.cache hg.good5.sccsIs hb hq
  show compileSccP flagsOf q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = none
  unfold compileSccP
  split
  · rename_i hx
    obtain ⟨r, hr⟩ := hx
    rw [hG] at hr
    cases hr
  · rfl

/-- **The leaf `CompLeaves16.scc` at `refS (DOf T)`, a THEOREM** from the record (track I's
`sccAt17_of`: the pill's loop `fin`, `DFix` by `dFix_DOf`, `agree`).  At a key with no
`nary.cache` entry (N10; the consumer has the miss, and the key by `compileScc_noKey`). -/
theorem scc_DOf (hX : ∀ st, I17 st → X st.long) (hT : FinTabOK T F FM FN X) : SccAt ArP (refS (DOf T)) I17 :=
  fun st b e q m c' hi => sccAt17_of hT.fin (dFix_DOf hT)
    (fun st b x s hi => hT.agree st b x s hi.2 hi.1) st b e q m c' ⟨hi, hX st hi⟩

/-! ## The soft moves across the jets nouns and across `+ska-poke`, where nothing pessimizes (G6, G7) -/

/-- The soft model answers only at bells of the table. -/
theorem softR_realOf {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {m : Bool} {x : Straight (TreapMap mugF)} (hx : softR D L j h b m = some x) : ∃ nb, realOf L.code b = some nb := by
  cases e : realOf L.code b with
  | some nb => exact ⟨nb, rfl⟩
  | none =>
    exfalso
    unfold softR at hx
    split at hx
    · cases hx
    · split at hx
      · simp [e] at hx
      · cases hx

/-- **The soft code of a form moves to any state at which the ring-erased soft model is the same
and the form is the soft model's** (`SoftAt`: `refR` does not answer, or the final pass
pessimizes): the soft model erases its rings to the soft model at `noRingD D` with uniform rings
on both sides (track R2's `softR_rings`, `softR_uniform`, at every finish since track V3), and H's
`OptRing` carries `RingSameN` to `SameO`.  The one argument of the two moves below. -/
theorem softR_moves {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} (hO : OptRing Ar)
    {L L' : LongB FinMap} {j h j' h' : Noun} {b : Bell} {x : Straight (TreapMap mugF)}
    (e0 : softR (noRingD D) L j h b false = softR (noRingD D) L' j' h' b false)
    (hr' : SoftAt D L' j' h' b) (hs : softR D L j h b false = some x) :
    ∃ x', refS D L' j' h' b false = some x' ∧ SameO Ar x x' := by
  have r1 := softR_rings D L j h b false
  have r2 := softR_rings D L' j' h' b false
  obtain ⟨s0, hs0, hsame⟩ := ringRel_some r1.1 hs
  rw [e0] at hs0
  cases e1 : softR D L' j' h' b false with
  | none =>
    have h1 := r2.1
    rw [e1, hs0] at h1
    exact absurd h1 (by simp [Comp.RingRel])
  | some x' =>
    obtain ⟨s1, hs1, hsame'⟩ := ringRel_some r2.1 e1
    rw [hs0] at hs1
    cases hs1
    refine ⟨x', ?_, hO _ _ (softR_uniform D L j h b false x hs) (softR_uniform D L' j' h' b false x' e1)
      (ringSameN_trans hsame (ringSameN_symm hsame'))⟩
    rcases hr' with hr' | hp'
    · cases ep : D.pes L' j' h' b with
      | none =>
        unfold refS
        rw [if_neg (fun hc => hc.2 ep), hr']
        exact e1
      | some np => exact (refS_pes (by rw [ep]; exact Option.some_ne_none np)).trans e1
    · exact (refS_pes hp').trans e1

/-- **At `jets-hot = ~` the soft code of a form of the soft model moves to any jets noun, a
THEOREM** (G6; the leaf `SoftLeaves.jets` there; at a pessimized form too since track V3):
`softR_moves`, where the soft model at `noRingD D` does not depend on the jets noun
(`RingBlindD`), and the form stays the soft model's at the other jets noun (`refR` stays `none`,
`refR_jets_moves` backwards; `D.pes` is a piece). -/
theorem softR_jets_moves {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} (hB : RingBlindD D)
    (hO : OptRing Ar) {L : LongB FinMap} (hK : InvK libP L) (j j' : Noun) {b : Bell} {x : Straight (TreapMap mugF)}
    (hsa : SoftAt D L j (A 0) b) (hs : softR D L j (A 0) b false = some x) :
    ∃ x', refS D L j' (A 0) b false = some x' ∧ SameO Ar x x' := by
  obtain ⟨nb, hnb⟩ := softR_realOf hs
  have hP := hB L j j' b nb hK hnb
  refine softR_moves hO ?_ ?_ hs
  · simp only [softR, Bool.false_eq_true, if_false, noRingD, hP.env false, hP.inl, hP.ord, hP.bake, hP.pes]
  · rcases hsa with h0 | hp
    · left
      cases e : refR D L j' (A 0) b false with
      | none => rfl
      | some y =>
        obtain ⟨y', -, e', -⟩ := refR_some_of_ref0 hK.1 hK.1 (ref0_jets hB hK j' j b false y e) e
        rw [h0] at e'
        cases e'
    · exact Or.inr (hP.pes ▸ hp)

/-- **The soft code of a form of the soft model is kept by `+ska-poke`, a THEOREM** (G7,
2026-12-01; the leaf `SoftLeaves.stable` there; at a pessimized form too since track V3):
`softR_moves`, where the soft model at `noRingD D` is the same after the poke (the table's entry
by `anaArmP_realOf_old`, the pieces of `D` by `StableDR`, `+sound` on the nomm of `+inlined` by
Q's `SndFrame.nary`, at every finish) and the form stays the soft model's (`refR` stays `none`,
`refR_sameO_of_ref0` backwards, as `stable16_of` forwards; `D.pes` is a piece). -/
theorem softR_poke_moves {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hD : StableDR Ar D) (hS : SndFrame Ar D.inl) (hO : OptRing Ar)
    {st : PSt} {s f : Noun} {r : Bell × LongB FinMap × Noun × Noun} {b : Bell} {x : Straight (TreapMap mugF)}
    (hi : I14 st) (hk : Ar.skaPoke s f st.long st.jets st.hot = some r)
    (hsa : SoftAt D st.long st.jets st.hot b) (hs : softR D st.long st.jets st.hot b false = some x) :
    ∃ x', refS D r.2.1 r.2.2.1 st.hot b false = some x' ∧ SameO Ar x x' := by
  obtain ⟨nb, hnb⟩ := softR_realOf hs
  have hk' := hk
  rw [hR.skaPoke] at hk'
  have hr : realOf r.2.1.code b = realOf st.long.code b := by rw [anaArmP_realOf_old hk' hnb, hnb]
  have hP := hD st s f r b nb hi hk hnb
  refine softR_moves hO ?_ ?_ hs
  · simp only [softR, Bool.false_eq_true, if_false, noRingD, hr, ← hP.env false, ← hP.inl, ← hP.ord, ← hP.bake,
      ← hP.pes]
    obtain ⟨less, fol⟩ := b
    cases less with
    | mk cape data =>
      simp only [hnb, Option.bind_some]
      cases hin : D.inl st.long st.jets st.hot ⟨Sock.mk cape data, fol⟩ with
      | none => show (none : Option (Straight (TreapMap mugF))) = none; rfl
      | some nm =>
        simp only [Option.bind_some]
        exact (hS.nary st s f r _ nb nm _ _ cape _ _ hi hk hnb hin).symm
    | _ => show (none : Option (Straight (TreapMap mugF))) = none; rfl
  · rcases hsa with h0 | hp
    · left
      cases e : refR D r.2.1 r.2.2.1 st.hot b false with
      | none => rfl
      | some y =>
        have he := ref0_eq_of (j := st.jets) (h := st.hot) (j' := r.2.2.1) (h' := st.hot) hr hP
          (fun nm env e hh => hS.mono st s f r b nm env hi hk e hh) false
        obtain ⟨y', -, e', -⟩ := refR_some_of_ref0 (invK_ana14 hR.skaPoke s f _ _ _ r hi.2 hk).1 hi.2.1 he.symm e
        rw [h0] at e'
        cases e'
    · exact Or.inr (hP.pes ▸ hp)

/-! ## The top theorem at the concrete arms and data -/

/-- **`Full` at the concrete arms `ArP` and data `DOf T`**: `full17` with the route
(`route17`), `RingBlindD` (`ringBlind_DOf`), `InlPill` (`inlPill_DOf`), `StableDR` (from the
frame), `UnaryEnvIsR` (`unaryEnvIsR_DOf`) and the leaf `scc` (`scc_DOf`) discharged.  What it
still asks, in two groups: what does NOT read `T` (the poke side at `route17`: P's `hSj`, and
`hD`; K's gate `hG`; H's `hO`; Q's `hQ`; the class leaves `hK`; the
returns leaf `hA`), and what `T` and the final pass's data `F` must satisfy
(`hT : FinTabOK T F FM FN (TabReach ArP)`: each field at the reached states where the assembly
uses it, G6).  LEDGER section 10 is the table of all of them, one row per hypothesis and field.

G7 (2026-12-01): `root` and `answers` are no longer asked (`rootAnswers17`, `answers17_refS`
inside `gap17`); the poke side is asked at `route17` (`SpLeavesReach envP jetP true false
bakeFuel`, not at some route); `softStable` and `softJets` are asked at pessimized forms only
(`softR_poke_moves`, `softR_jets_moves` elsewhere); P's flags `hFl` are the theorem
`flagsLoob_good`.  V3 (2026-12-06): the two moves hold at every `SoftAt` form, so the fields
`softStable`, `softJets` of `hT` are not read here any more. -/
theorem full17_inst (T : FinTab) (F : FinData) {FM : MonoClassH} {FN : NaryClass}
    (hSj : SpJetReach envP jetP) (hD : DireParts ArP)
    (hG : GateRest8All flagsOf OptTotal (UnaryRun ArP))
    (hO : OptRing ArP) (hQ : SndFrame ArP inlP) (hK : ClassLeavesH CSet libP FM FN)
    (hA : CalleeNeedsAlloc (UnaryRun ArP))
    (hT : FinTabOK T F FM FN (TabReach ArP)) : Ska.Full :=
  have hXt : ∀ long jets hot, TrOf (Rd17 ArP) long jets hot → TabReach ArP long :=
    fun _ _ _ h => tabReach_of_trOf (fun _ _ h => h.1) h
  have hP : PokeParts17 ArP := ⟨⟨envP, jetP, true, false, bakeFuel, route17, spLeavesReach_of_jet hSj⟩, hD⟩
  have hSD : StableDR ArP (DOf T) :=
    stableDR_of_frame route17 (hP.leaves route17 hG flagsLoob_good).good9 (fun _ h => tabReach_of_i14 h) hT.frame
  full17 ArP (DOf T) route17 hP
    ⟨hG, unaryEnvIsR_DOf (fun _ _ h => tabReach_of_run h) hT,
      fun st b e r hg hz hrun => hT.cache st b e r (tabReach_of_run hrun) hg (hz rfl) hrun⟩
    ⟨fun st b q m c' hi hn hq hs => by
        cases he : FinMap.get st.long.code b with
        | none => rw [compileScc_noKey hi.2.good8.good7.good6 he hq] at hs; cases hs
        | some e => exact scc_DOf (fun _ h => tabReach_of_i14 h.1) hT st b e q m c' hi he hn hq hs,
      hT.inFrag.mono fun _ _ _ h => ⟨h, hXt _ _ _ h⟩,
      fun long jets hot b m s hI ht => hT.optPill long jets hot b m s (hXt _ _ _ ht) hI ht, inlPill_DOf T,
      fun long jets hot b m hI ht => hT.callee long jets hot b m (hXt _ _ _ ht) hI ht⟩
    ⟨ringBlind_DOf T, hSD, hQ⟩
    ⟨fun long jets hot b nm s hI ht => hT.softContract long jets hot b nm s (hXt _ _ _ ht) hI ht,
      fun long jets hot b np nm s hI ht => hT.softPess long jets hot b np nm s (hXt _ _ _ ht) hI ht,
      fun long jets hot b nm s hI ht => hT.softHinted long jets hot b nm s (hXt _ _ _ ht) hI ht,
      fun st s f r b x hi hk hI hsa hs => softR_poke_moves route17 hSD hQ hO hi.1 hk hsa hs,
      fun st rs p r b x hi _ hf hsa hs => softR_jets_moves (ringBlind_DOf T) hO hi.1.2 st.jets r.1 hsa hs⟩
    hK ⟨hA, fun st b s q _ hrd => hT.naryReturns st b s q (tabReach_of_rd hrd.1) hrd⟩

/-! ## SATISFIABILITY: the whole record holds at the tables with no key (G5) -/

/-- The tables with no key (the pill's start state `emptySt` has one). -/
def NoKeys (L : LongB FinMap) : Prop := ∀ b, FinMap.get L.code b = none

theorem noKeys_empty : NoKeys emptySt.long := fun b => by
  simp [emptySt, FinMap.get, Treap.empty, FinMap.empty]

theorem realOf_noKeys {L : LongB FinMap} (h : NoKeys L) (b : Bell) : realOf L.code b = none := by
  have h0 : Treap.get L.code b = none := h b
  simp [realOf, h0]

/-- The soft reference answers only at bells of the table. -/
theorem refS_realOf {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {m : Bool} {x : Straight (TreapMap mugF)} (hx : refS D L j h b m = some x) : ∃ nb, realOf L.code b = some nb := by
  rcases refS_cases hx with ⟨e, -⟩ | ⟨-, -, e⟩
  · exact refR_realOf e
  · exact softR_realOf e

/-- The no-ring reference answers only at bells of the table. -/
theorem ref0_realOf {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {m : Bool} {x : Straight (TreapMap mugF)} (hx : ref0 D L j h b m = some x) : ∃ nb, realOf L.code b = some nb := by
  cases e : realOf L.code b with
  | some nb => exact ⟨nb, rfl⟩
  | none =>
    exfalso
    cases m with
    | true => simp [ref0, refDH, e] at hx
    | false =>
      simp only [ref0, refDH, refD, Bool.false_eq_true, if_false] at hx
      split at hx
      · simp [e] at hx
      · cases hx

open Classical in
/-- **SATISFIABILITY, machine-checked at the tables with no key**: the WHOLE record `FinTabOK`
holds there, at the concrete arms `ArP` and data `DOf T`, for every `T` that gives no need on
such a table and every `F` that is empty there (e.g. `T` all `none`, `F` empty), and any classes.
So the hypotheses that read `T` do not contradict each other at the pill's start state
(`noKeys_empty`).  Every field is met for want of a key: the references answer only at bells of
the table (`refS_realOf`, `ref0_realOf`), the pill's `+compile-scc` crashes at a bell that is no
key (`compileScc_noKey`).  It says
nothing of a table with a key: there the record is the open problem. -/
theorem finTabOK_noKeys (T : FinTab) (F : FinData) (FM : MonoClassH) (FN : NaryClass)
    (hT : ∀ L h c, NoKeys L → T.need L h c = none) (hF : ∀ st b env nm ord pes, NoKeys st.long → ¬ F st b env nm ord pes) :
    FinTabOK T F FM FN NoKeys where
  env := fun st b e _ hX _ _ _ he => absurd he (by rw [hX b]; simp)
  means := fun st _ hX _ _ b e he => absurd he (by rw [hX b]; simp)
  cache := fun st b e _ hX _ _ _ he => absurd he (by rw [hX b]; simp)
  fin :=
    { mono := fun st b _ q m c' hi _ _ hq hs => by
        rw [compileScc_noKey hi.1.2.good8.good7.good6 (hi.2 b) hq] at hs; cases hs
      ret := fun st b _ q m c' hi _ _ hq hs => by
        rw [compileScc_noKey hi.1.2.good8.good7.good6 (hi.2 b) hq] at hs; cases hs
      nary := fun st b _ q m c' hi _ _ hq hs => by
        rw [compileScc_noKey hi.1.2.good8.good7.good6 (hi.2 b) hq] at hs; cases hs }
  fix := fun st b env nm ord pes _ hX hf => absurd hf (hF st b env nm ord pes hX)
  agree := fun st b x s hX _ _ hx _ => by
    obtain ⟨nb, hn⟩ := refR_realOf hx
    rw [realOf_noKeys hX] at hn; cases hn
  naryReturns := fun st b s q hX _ _ hs => by
    obtain ⟨nb, hn⟩ := refS_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn
  inFrag :=
    { inFragM := fun long jets hot b nm _ ht hn => by rw [realOf_noKeys ht.2] at hn; cases hn
      inFragN := fun long jets hot b nm cape data _ ht _ _ hs => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨nb, hn⟩ := ref0_realOf (D := DOf T) hx
        rw [realOf_noKeys ht.2] at hn; cases hn }
  optPill := fun long jets hot b m s hX _ _ hs => by
    obtain ⟨nb, hn⟩ := ref0_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn
  callee := fun long jets hot b m hX _ _ c nd hn => by
    have h1 : (envD T long jets hot b).need c = some nd := hn
    have h2 : (envD T long jets hot b).need c = none := by
      show (if Compiler.Reach long.code b c then T.need long hot c else none) = none
      split
      · exact hT long hot c hX
      · rfl
    rw [h2] at h1; cases h1
  frame := fun st s f r b nb hX _ _ hb => by rw [realOf_noKeys hX] at hb; cases hb
  softContract := fun long jets hot b nm s hX _ _ _ _ _ _ hs => by
    obtain ⟨nb, hn⟩ := softR_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn
  softPess := fun long jets hot b np nm s hX _ _ _ _ _ hs => by
    obtain ⟨nb, hn⟩ := softR_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn
  softHinted := fun long jets hot b nm s hX _ _ _ _ hs => by
    obtain ⟨nb, hn⟩ := softR_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn
  softStable := fun st s f r b np x hX _ _ _ _ hs => by
    obtain ⟨nb, hn⟩ := softR_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn
  softJets := fun st rs p r b np x hX _ _ _ hs => by
    obtain ⟨nb, hn⟩ := softR_realOf hs
    rw [realOf_noKeys hX] at hn; cases hn

/-- **The witness**: the record holds at the tables with no key for the table that gives no
need and the empty final data. -/
theorem finTabOK_witness (FM : MonoClassH) (FN : NaryClass) :
    FinTabOK ⟨fun _ _ _ => none, fun _ _ _ => NeedOrd.none, fun _ _ _ _ _ _ _ _ => false, fun _ _ _ => NeedOrd.none,
      fun _ _ _ => none⟩ (fun _ _ _ _ _ _ => False) FM FN NoKeys :=
  finTabOK_noKeys _ _ FM FN (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ h => h)

end Glue
end SkaModel
end Formalization

-- N10 (2026-12-04): the statements changed with `SccFinal` (a key with no `nary.cache` entry)
open Formalization SkaModel Glue in
#check @Glue.SccAt
open Formalization SkaModel Glue in
#check @Glue.SccWrites
open Formalization SkaModel Glue in
#check @Glue.SccFinal
open Formalization SkaModel Glue in
#check @Glue.sccAt_of
open Formalization SkaModel Glue in
#check @Glue.sccWrites_softR
open Formalization SkaModel Glue in
#check @Glue.sccAt17_of
open Formalization SkaModel Glue in
#check @Glue.CompStateOnR
open Formalization SkaModel Glue in
#check @Glue.compileStep_specOnR
open Formalization SkaModel Glue in
#check @Glue.CompLeaves16
open Formalization SkaModel Glue in
#check @Glue.compileScc_noKey
open Formalization SkaModel Glue in
#check @Glue.scc_DOf
open Formalization SkaModel Glue in
#check @Glue.FinTabOK
open Formalization SkaModel Glue in
#check @Glue.full17_inst
open Formalization SkaModel Glue in
#print axioms Glue.scc_DOf
open Formalization SkaModel Glue in
#print axioms Glue.compileStep_specOnR
open Formalization SkaModel Glue in
#print axioms Glue.full17_inst

-- N10 (2026-12-04): `softJets` at the jets noun after a `%fast` poke
open Formalization SkaModel Glue in
#check @Glue.SoftLeaves
open Formalization SkaModel Glue in
#check @Glue.refS_jets_moves
open Formalization SkaModel Glue in
#check @Glue.fast16_of
open Formalization SkaModel Glue in
#check @Glue.pokeStateS
open Formalization SkaModel Glue in
#print axioms Glue.pokeStateS
open Formalization SkaModel Glue in
#check @Glue.softR_moves
open Formalization SkaModel Glue in
#check @Glue.softR_jets_moves
open Formalization SkaModel Glue in
#check @Glue.softR_poke_moves
