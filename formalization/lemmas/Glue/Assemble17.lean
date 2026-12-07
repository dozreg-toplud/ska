import lemmas.Hoon.CueLink
import lemmas.Glue.Wire17
import lemmas.Glue.LeafStable
import lemmas.Ska.BakeTotal
import lemmas.Glue.LibPillFormat
import lemmas.Glue.RefSoft
import lemmas.Glue.UnaryGate8
import lemmas.Glue.PokeOtherFast
import lemmas.Glue.PokeDireReach
import lemmas.Ska.CompEnvCongr
import lemmas.Glue.Answers17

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
  `%dire`; `PokeReach` has no other step since 2026-12-01): `spRest` (the two open links of the baking
  half of `+ska-poke` at a reached state, `BakeLinkAt` and `SrEndAt`, P; the `%full` poke is the
  model's by P's theorems `spRestReach_of_leaves`, `pokeFull_of`), `dire` (`DireParts`: the hypotheses of P's `direPokeAt`, asked at the
  `UnaryRun` states; `%full` keeps `PGood9` by P's theorem `fullStep9`).  `PokeLeaves17` by
  `pokeModel_of_fast` (the `%fast` case proved, P), `reach9_of` (every reached core is a `PGood9`
  state's) and `pokeDire_of` (the `%dire` case);
* the `+compile-unary` leaf `UnaryAtR` derived (`unaryAtS_of`: `unaryAtR_of` with `UnaryOutD`,
  which is K's gate record at `D.env` by the tie `UnaryEnvIsR`, `unaryOutD_of_gate`, from
  `UnaryLeaves17`; asked where the pokes run `+compile-unary`, `UnaryRun`, since G4: `Rd14` says
  "reached"), and `DireGood6` derived (P's `direGood6_route`: the
  route's `+scc-of` and the theorem `direKey_of`);
* `CompLeaves16` at `refS D` (`scc` at `refS`; the contract side at `ref0 D` with the
  needs of `refS`, ASKED WHERE THE COMPILE STEP RUNS: `TrOf (Rd17 Ar)`, the table, jets noun and
  `jets-hot` of an `Rd17` state, since G6, 2026-12-01; until then at every `InvK` table);
* the two "it answers" statements NO LONGER HYPOTHESES (G7, 2026-12-01): "the compile returns
  where the reference answers" (`AnswersOn`; the field `CompLeaves16.answers` until then) is
  T's theorem `answers17_refS`, and "the root bell has a whole-subject form" (`RootAnswersOnR`;
  the record `HaltLeaves16` until then) is T's `rootAnswers17` (`Glue/Answers17.lean`), both from
  the two returns leaves `ReturnLeaves17` (`StraightReturns`, `+to-straight` returns on what the
  top run and `+kerf` leave, is T5's theorem `straightReturns` since 2026-12-01): `CalleeNeedsAlloc (UnaryRun Ar)` (the needs `+callee-need` hands
  out pass `+need-ord-alloc-regs`), `NaryReturns Ar (refS D)` (`+compile-scc` returns), through
  `unaryReturnsOn_run`;
* the four leaves across the pokes (`PokeStateR` at `refS`) NO LONGER LEAVES: `pokeState17`
  derives them by track A's theorems (`LeafStable.lean`) where `refR` answers and the soft
  leaves where it does not, from `StableLeaves` (`RingBlindD`, `StableDR` (G, on `D`),
  `SndFrame` (Q)), the route, `good9`, statement (R) at the `ref0` forms of the `I17` states (`hT0`,
  from `refTotal_on`; the record's `optRing` (H) until track O3) and the theorem `ringLeaves`
  (track R2, `RingLeavesR.lean`; the record's field `ring` until then);
* `SoftLeaves` (I; its `contract` also C, J): the soft code's contract (at `TrOf (Rd17 Ar)`) and
  its moves across the pokes (from the `I17` states);
* the bake leaf NO LONGER A HYPOTHESIS (F's `pokeBakeOK`, Q's `BakeDrops`, see LEDGER 10);
* `halting`: `CgHalts` derived (`cgHalts_of_rg`), from `fast`,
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
  /-- Q: `+sound` of the new table answers as the old one on the old hinted nomms and on the
  nomms `D.inl` gives for the old bells. -/
  sndFrame : SndFrame Ar D.inl

/-- **The poke leaves of `gap17`** (P, D, K), on the pokes that are issued: `%full` (its baking
half), the interpreter's `%dire` (`DireParts`); `%fast` is proved (P), and no `%jets` poke and no
malformed ovum is a step of `PokeReach`. -/
structure PokeParts17 (Ar : ArmsP) : Prop where
  /-- P: the two open links of the baking half of `+ska-poke` at the reached states, on a route's
  parameters (`SpLeavesReach`: `BakeLinkAt`, the pill's `+bake-graph` is `bakeGraph`; `SrEndAt`,
  the jets tail; `AnaRegsGood`).  Stated over SOME route of `Ar` (at the instance: `route17`),
  because `jet`, `fold`, `frozen`, `bf` are read by this leaf only.  Until P13 (2026-12-01) the
  field was `SpRestReach Ar` (now the theorem `spRestReach_of_leaves`: the new code and the SCC
  loop are linked); until P12 it was `full` (K), now the theorem `pokeFull_of`. -/
  spRest : ∃ (env : Env Noun) (jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool) (fold frozen : Bool)
    (bf : BEnv FinMap → Nat), Route14 Ar env jet fold frozen bf ∧ SpLeavesReach env jet fold frozen bf
  /-- D, K: what the interpreter's `%dire` and the `%full` chain ask of the two compile gates
  (the hypotheses of `direPokeAt`), at the `UnaryRun` states. -/
  dire : DireParts Ar

/-- **The baking half of `+ska-poke` at a reached state** (`SpRestReach`), from the field
`spRest` (`spRestReach_of_leaves` at its route). -/
theorem PokeParts17.spRestReach {Ar : ArmsP} (h : PokeParts17 Ar) : SpRestReach Ar := by
  obtain ⟨env, jet, fold, frozen, bf, hR, hL⟩ := h.spRest
  exact spRestReach_of_leaves hR hL

/-- **Every reached core is the core of a `PGood9` state** (`reach9_of`). -/
theorem PokeParts17.reach {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal (UnaryRun Ar)) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (h : PokeParts17 Ar) : ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr :=
  reach9_of hR hGR hFL h.dire h.spRestReach

/-- **`PokeLeaves17` from `PokeParts17`** (P's `pokeModel_of_fast` with `pokeDire_of`; `good9`
from `reach`). -/
theorem PokeParts17.leaves {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal (UnaryRun Ar)) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (h : PokeParts17 Ar) : PokeLeaves17 Ar where
  model := pokeModel_of_fast hR (pokeFull_of hR hGR hFL h.dire h.spRestReach) (h.reach hR hGR hFL)
    (pokeDire_of hR hGR hFL h.dire h.spRestReach)
  good9 := fun st hst => by
    obtain ⟨st', hg, he⟩ := h.reach hR hGR hFL _ hst
    rw [enc_inj flagsOf st' st he] at hg
    exact hg

/-- **K's gate at ONE record** (G4, 2026-12-01): the pill's `+compile-unary` at a key of a
`PGood6` state with `jets-hot = ~` is the model AT THE ENVIRONMENT OF THE RECORD `GateRestAt`
(`finishLUCMR` at a hint-free key; at a hinted one the hinted model without rings, up to rings).
K's `unaryOut_of_gate8` and `unaryOutH_of_gateH` (`UnaryGate8.lean`) are this at the record that
`GateRest8All` gives, with the environment left existential; the tie to `D` (`UnaryEnvIsR`)
needs the record and its environment together, so the two proofs are stated here over the
record (K's file is closed to this track now: its two lemmas should become corollaries). -/
theorem unaryOut_of_rest {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} {COLE NM CA : Noun} {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} (hg : PGood6 OptTotal st) (hh : st.hot = A 0)
    (hfl : FlagsLoob flagsOf st.long.code) (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (H : GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint)
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) :
    (e.nomm.noHint = true → Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some r.1.1) ∧
    (e.nomm.noHint = false → ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
      Comp.finishLUCH (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing (snP st.long) e.nomm = some s') := by
  obtain ⟨⟨s, n⟩, c'⟩ := r
  rw [hUA] at hr
  unfold compileUnaryP at hr
  split at hr
  · rename_i hx
    have hspec : nock (C cuGB (C (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
        (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) compK)) cuGB =
        some (cuResNoun (Classical.choose hx)) := Classical.choose_spec hx
    rw [Option.some.inj hr] at hspec
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [hd] at H
      obtain ⟨inl, D', H⟩ := H
      have H5 := gateRest5_of_Sw hg.good5 (gateRest5Sw_of_8 he hcole (codeRingAt_of_good hg hh hfl he hcole) H)
      obtain ⟨-, CA', hn⟩ := unaryFinish_of_rest5 hg.good5 H5
      rw [hn] at hspec
      obtain ⟨s', hs', e'⟩ := Option.map_eq_some_iff.1 hspec
      simp only [cuResNoun, Noun.cell.injEq] at e'
      show _ = some s
      rw [hs', straight_toNoun_inj e'.1.1]
    · rw [hd] at H
      obtain ⟨inl, D', H⟩ := H
      obtain ⟨hgot, hv⟩ := gateGot_of_key flagsOf st b e he
      obtain ⟨ht, hR, hS⟩ := heights_good5 hg.good5
      obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg.good5.good4.good3
      obtain ⟨CA', -, -, -, -, hn⟩ := cu_gate_hint_sccDS b.toNoun (FinMap.setNoun (sccSet st.long.code b))
        (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE
        (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
        (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) inl e.nomm ht D' hgot hv hcole H.csi H.agree H.rest
        H.dec H.hint (envOf_from _ _ need sure sof)
        (fun b' hb' => ⟨codeInfos_of_closed hg.good5.good4.good3.good2.closed hfl he b'
          (hintBells_sub_infos _ _ hb'), ringAtG_of_good hg hh hcole b', rfl⟩)
        H.means H.ana hsg hcj hS (fun b' hD => calleeHSDS_of_Sw hsg hS (H.table ht hR hS b' hD)) H.callees
      rw [hn] at hspec
      obtain ⟨s', hs', e'⟩ := Option.map_eq_some_iff.1 hspec
      simp only [cuResNoun, Noun.cell.injEq] at e'
      have hss : s' = s := straight_toNoun_inj e'.1.1
      subst hss
      have hRg := Comp.ringsH (S := CSet) keysCongr_treap (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
        (sfSnd (codeNoun flagsOf st.long.code)) e.nomm
      obtain ⟨s0, hs0, hsame⟩ := ringRel_some hRg.1 hs'
      exact ⟨s0, hsame, ringUniform_of_ok (hRg.2.1 s' hs'), ringUniform_of_ok (hRg.2.2 s0 hs0), hs0⟩
  · cases hr

/-- **THE ONE CONDITION THAT TIES K'S GATE TO `D`** (K, I; G picks `D`; restated G4, CALLEE-WISE
since G5, 2026-12-01).  At a state where the pill's pokes run `+compile-unary` (`UnaryRun`: the
cache is the compiler's own), an environment `envOf CODE COLE need sure sof` AT WHICH K'S RECORD
HOLDS (`GateRestAt`: its `agree` says that `need` and `sure` are those of `nary.cache` and
`sure.cache` after `+compile-scc-in`, its `callees` / `table` that the callees the run compiles
get them) AGREES WITH `D.env` AT THE DIRECT CALLS OF THE KEY'S NOMM (`Comp.EnvOnC` at `mono`
`&`: the need unless the memo key is a cell (the run does not read it there, and K's record does
not pin it), the purity, the code entry and, at a hint-free key, the ring of each callee; at a
hinted key also the purity of the traps of its constant `%mean`s, `Comp.EnvOn`).  The unary run
reads nothing else of an environment (`Comp.finishLUCMR_congr`, `Comp.finishLUCH_congr`), so the
two compile the nomm alike (`unaryOutD_of_gate`).  It says that the needs the caches hold at the
callees are a function of the table, `jets-hot` and the bell, not of the history of the cache.
On the real compiler: `tools/hoon/unaryenv.hoon` (the code, the needs of the callees and the
`nary` forms a `%dire` gives at a reached state are those of a cold cache at the same table, at
every key after every poke).

ONE RECORD, NOT EVERY RECORD (G6, 2026-12-01).  Until then the statement was "every environment
at which K's record holds agrees with `D.env`".  K's record pins the need of a callee through
`callees` (on `keyBells`: every direct call with no cell key, whether the run drops it or not)
and `table`; at a callee the run never compiles (a call it DROPS: pure callee, product unused,
`desk/lib/nock-compilation.hoon` 3940) the pin is `CalleeHSDSw`, which for an SCC that goes
through the loop reads `env.need b' = s.ml b'` only UNDER `compileSccIn .. = some s`
(`SccLoopDataSDSw` / `SccLoopDataDSSw`, `Compiler/CompSccOfSweep.lean`), and no hypothesis says
the loop model returns at a callee the pill does not compile.  There two records could differ
in the need, and the old form would have been unsatisfiable.  This form asks that SOME record
(K's, with its environment) holds and agrees with `D.env`: where the record pins the needs the
two forms say the same, and where it does not this one stays satisfiable.

HISTORY.  Until G4 it had no premise on `need`, `sure`, `sof` and was unsatisfiable
(`Assemble16.lean`, `UnaryOutD`).  G4's form asked the two finishers to be equal; G5's the
condition on the environments that implies it, bell by bell, for every record. -/
def UnaryEnvIsR (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) (COLE : Noun),
    PGood6 OptTotal st → st.hot = A 0 → UnaryRun Ar st b → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint ∧
      (e.nomm.noHint = true → Comp.EnvOnC true (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
        (D.env st.long st.jets st.hot b true) e.nomm) ∧
      (e.nomm.noHint = false → Comp.EnvOn true (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing
        (D.env st.long st.jets st.hot b true).noRing e.nomm)

/-- **`UnaryOutD` from K's gate record and the tie `UnaryEnvIsR`.** -/
theorem unaryOutD_of_gate {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}
    (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code) (hE : UnaryEnvIsR Ar D) :
    UnaryOutD Ar D true := by
  intro st b e r hg hz' hrun he hu
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H, t1, t2⟩ := hE st b e COLE hg (hz' rfl) hrun he hcole
  obtain ⟨h1, h2⟩ := unaryOut_of_rest hUA hg (hz' rfl) (hFL st hg) he hcole H hu
  refine ⟨fun hn => (Comp.finishLUCMR_congr (S := CSet) (Map := TreapMap mugF) (t1 hn)) ▸ h1 hn, fun hn => ?_⟩
  obtain ⟨s', a1, a2, a3, a4⟩ := h2 hn
  exact ⟨s', a1, a2, a3, (Comp.finishLUCH_congr (S := CSet) (Map := TreapMap mugF) (t2 hn) (Comp.SndOn.refl (snP st.long) _)) ▸ a4⟩

/-- **The `+compile-unary` leaves of `gap17`** (K, I).  (The hinted keys are in `GateRest8All`
since K's record over both halves, 2026-12-01: `GateRestH`.  The field `flags`, "the flags of the
code table are loobs at `PGood6` states", is the theorem `flagsLoob_good` since G7.) -/
structure UnaryLeaves17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop where
  /-- K: `+compile-unary` is the ring model at the hint-free keys (`GateRest8`) and the hinted
  reference at the hinted keys (`GateRestH`), at SOME environment: `GateRest8All`, at the pairs
  where the pokes run the gate (`UnaryRun`; N7, 2026-12-04). -/
  gate8 : GateRest8All flagsOf OptTotal (UnaryRun Ar)
  /-- K, I: where the pokes run `+compile-unary`, K's record holds at an environment that is
  `D.env` at the direct calls of the key's nomm. -/
  env : UnaryEnvIsR Ar D
  /-- I, K: `+compile-unary` keeps the cache up to rings, at `refS`, where the pokes run it. -/
  cache : UnaryCacheOKR Ar (refS D) true

/-- **`UnaryAtR` at `refS`** from `UnaryLeaves17` (the one place K's gate enters `gap17`). -/
theorem unaryAtS_of {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf)
    (hT : UnaryKeeps Ar OptTotal (fun st b => UnaryRun Ar st b ∧ st.hot = A 0) KeyScc)
    (hU : UnaryLeaves17 Ar D) : UnaryAtR Ar (refS D) true :=
  unaryAtR_of refS_true hR.optimize (fun st b sc r hw => hT st b sc r ⟨hw.1, hw.2 rfl⟩)
    (unaryOutD_of_gate hR.compileUnary flagsLoob_good hU.env) hU.cache

/-- **The returns leaves of `gap17`** (T, I; G7, 2026-12-01): what "the compile step returns
where the reference answers" and "the root bell has a whole-subject form" reduce to
(`Glue/Answers17.lean`: `unaryReturnsOn_run`, `rootAnswers17`, `answers17_refS`). -/
structure ReturnLeaves17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop where
  /-- T, I: where the pokes run `+compile-unary`, every need `+callee-need` hands out for a callee
  of the key's run is one `+need-ord-alloc-regs` accepts (N10, 2026-12-04: at the poke's own key,
  the pairs `UnaryRun Ar`, not at every key of such a state). -/
  alloc : CalleeNeedsAlloc (UnaryRun Ar)
  /-- I: `+compile-scc` returns, and its map holds the bell, where the reference has an n-ary
  form at a reached state and bell and `nary.cache` has none. -/
  nary : NaryReturns Ar (refS D)

/-- **The leaves across the pokes, derived** (track A's theorems at `I17` where `refR`
answers, the soft leaves where it does not). -/
theorem pokeState17 {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    {Tr : LongB FinMap → Noun → Noun → Prop}
    (hR : Route14 Ar env jet fold frozen bf) (hP : PokeLeaves17 Ar) (hS : StableLeaves Ar D)
    (hT0 : ∀ (st : PSt) b m s0, I17 st → ref0 D st.long st.jets st.hot b m = some s0 → NoLti s0.blocks ∧ OptTotal s0)
    (hSo : SoftLeaves Ar D I17 Tr) : PokeStateR Ar (refS D) I17 :=
  pokeStateS hR hP.good9 hS.stableD hS.sndFrame hS.ringBlind hT0 hSo

/-- **`Gap` from the named leaves of the seventeenth pass** (`gap_of_leaves` at `refS D`,
`I17`, `Rd17`, `hz = true`; `PokeStateR`, `UnaryAtR`, `DireGood6` derived). -/
theorem gap17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeParts17 Ar) (hU : UnaryLeaves17 Ar D)
    (hC : CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar) (TrOf (Rd17 Ar))) (hS : StableLeaves Ar D)
    (hSo : SoftLeaves Ar D I17 (TrOf (Rd17 Ar))) (hK : ClassLeavesH CSet libP FM FN)
    (hRt : ReturnLeaves17 Ar D) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refS D) I17)) :=
  have hP' := hP.leaves hR hU.gate8 flagsLoob_good
  have hUA := unaryAtS_of hR hP.dire.unaryKeeps hU
  have hT0 : ∀ (st : PSt) b m s0, I17 st → ref0 D st.long st.jets st.hot b m = some s0 →
      NoLti s0.blocks ∧ OptTotal s0 := fun st b m s0 hi e0 =>
    refTotal_on (refSideMOnH_refDH hC.inFrag) hK.totalMono hK.totalNary st.long st.jets st.hot b m s0 hi.1.2.1
      (trOf_of (b := b) ⟨⟨hi.1.2, Or.inl ⟨hi.1.1, hi.2.good8.good7.good6⟩⟩, hi.2.hot⟩) e0
  have hT := unaryReturnsOn_run hR.compileUnary hU.gate8 flagsLoob_good straightReturns hRt.alloc
  gap_of_leaves Ar (refS D) hR hP'.model (reachOn17 hR hP') invStart17
    (compHypS (hz := true) hR hUA (direGood6_route hR) hC (answers17_refS hR hT hRt.nary)
      (pokeState17 hR hP' hS hT0 hSo) (fun _ _ h => ⟨h.1, fun _ => h.2⟩)
      (fun _ _ _ ⟨_, _, h, e, _, _⟩ => e ▸ h.1.1) (fun _ _ h => trOf_of h) hK hSo)
    (rootAnswers17 hR hUA hT) (fun _ h => regsGood_of_ok h.2.good8.good7.regsOK) (bake16_of_drops (bakeDrops_of_ok pokeBakeOK))
    formatLeaves13

/-- **`Full` from the named leaves** (`gap17`; `CueCorrect` by track U's `Assembly.cueLink`). -/
theorem full17 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeParts17 Ar) (hU : UnaryLeaves17 Ar D)
    (hC : CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar) (TrOf (Rd17 Ar))) (hS : StableLeaves Ar D)
    (hSo : SoftLeaves Ar D I17 (TrOf (Rd17 Ar))) (hK : ClassLeavesH CSet libP FM FN)
    (hRt : ReturnLeaves17 Ar D) : Ska.Full :=
  Assembly.full_of (gap17 Ar D hR hP hU hC hS hSo hK hRt) Assembly.cueLink

/-- **The assembly on `gap15`'s classes with J's hinted class** (`HintClsBX`, of `hcX`: its raw
contract is J's `rawMonoH_hintClsX`, no premise; the class leaves `ClassLeaves15` at it). -/
theorem gap17_plainH (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeParts17 Ar) (hU : UnaryLeaves17 Ar D)
    (hC : CompLeaves16 Ar (refS D) D (FM15 CSet libP HintClsBX) (FN15 CSet libP) I17 (Rd17 Ar) (TrOf (Rd17 Ar)))
    (hS : StableLeaves Ar D) (hSo : SoftLeaves Ar D I17 (TrOf (Rd17 Ar))) (hL : ClassLeaves15 CSet libP HintClsBX)
    (hRt : ReturnLeaves17 Ar D) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refS D) I17)) :=
  gap17 Ar D hR hP hU hC hS hSo (classLeaves15_of (fun snd => rawMonoH_hintClsX libP snd) hL) hRt

end Glue
end SkaModel
end Formalization

/-! The statements that take (R) in place of `hO : OptRing Ar` since track O3 (2026-12-05). -/
#check @Formalization.SkaModel.Glue.unaryAtR_of
#check @Formalization.SkaModel.Glue.CompLeaves16
#check @Formalization.SkaModel.Glue.refN_refDHR
#check @Formalization.SkaModel.Glue.contractR_of
#check @Formalization.SkaModel.Glue.compHypOnR_of
#check @Formalization.SkaModel.Glue.refR_sameO_of_ref0
#check @Formalization.SkaModel.Glue.refR_jets_moves
#check @Formalization.SkaModel.Glue.stable16_of
#check @Formalization.SkaModel.Glue.refS_jets_moves
#check @Formalization.SkaModel.Glue.pokeStateS
#check @Formalization.SkaModel.Glue.compHypS
#check @Formalization.SkaModel.Glue.unaryAtS_of
#check @Formalization.SkaModel.Glue.pokeState17
#check @Formalization.SkaModel.Glue.gap17
#print axioms Formalization.SkaModel.Glue.unaryAtR_of
#print axioms Formalization.SkaModel.Glue.contractR_of
#print axioms Formalization.SkaModel.Glue.compHypOnR_of
#print axioms Formalization.SkaModel.Glue.stable16_of
#print axioms Formalization.SkaModel.Glue.compHypS
#print axioms Formalization.SkaModel.Glue.pokeStateS
#print axioms Formalization.SkaModel.Glue.gap17
