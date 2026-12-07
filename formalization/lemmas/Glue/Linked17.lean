import lemmas.Glue.Top17
import lemmas.Glue.AgreeReach
import lemmas.Glue.SndFrameOf
import lemmas.Glue.TabFrame
import lemmas.Glue.SoftAgree
import lemmas.Glue.NaryRest
import lemmas.Glue.OptRingUse
import lemmas.Glue.NeedsAllocOf

/-!
# The top with its links discharged (track K60, 2026-12-05)

`full17_top` (`Glue/Top17.lean`) takes `hT : FinTabOK T F FM FN (TabReach ArP)`, whose fields `env`,
`fin` and `cache` say what the pill's `+compile-unary` and `+compile-scc` return against a model
(kind LINK), and whose field `means` is a state fact of `PGood6`.  Tracks K57 to K59 made the three
links theorems at the table model `T := tabOf`, from a record of totality statements, model facts
and one choice (`RestAll`, `FinRest`), BESIDE the top.  This file ASSEMBLES them, and proves nothing
new about the compiler:

* `RunOr17`: the states where the field `fix` is asked here (a state of `I17`, or the
  state of a `UnaryRun` pair);
* `LinkedLeft F FM FN`: ONE record of what is left of `hT` at `T := tabOf`, every field with
  its kind (totality / model fact / contract / choice; kinds as in track K56's table);
* `dFix_of_fix`: `DFix (DOf T) F I` from the statement of the field `fix` at a state predicate `I`
  of `PGood6` states (the proof of `dFix_DOf`, `Glue/Instance17.lean`, which is its instance at
  `I17`; that file is not this track's to edit);
* `finTabOK_of_left`: `FinTabOK tabOf F FM FN (TabReach ArP)` from the record and `hD`;
* **`full17_linked`**: `Ska.Full` from four other hypotheses of the top and the record (the fifth,
  `hQ : SndFrame ArP inlP`, is the theorem `sndFrame17` since track V1, `Glue/SndFrameOf.lean`).

Track V2 (2026-12-06): the field `frame` of `LinkedLeft` (`FinTabOK.frame`) is gone: `hT.frame` is
`framePoke_of_good` at the theorem `frameGood17` (`Glue/TabFrame.lean`), built after the reach.

Track V3 (2026-12-06): the fields `softStable` and `softJets` of `LinkedLeft` are gone: `hT.softStable`
and `hT.softJets` are `softR_poke_moves` and `softR_jets_moves` (`Glue/Instance17.lean`, at every
form of the soft model since V3, the pessimized ones too: `Comp.finPes_rings`), from `StableDR` (V2's
frame, `stableDR_of_frame`), `sndFrame17` (V1), `ringBlind_DOf` and the hypothesis `hO` of the top.

Track V4 (2026-12-06): the field `agree` of `LinkedLeft` (`SoftAgree`) is gone: it holds at every
`D` and `I`, the two straights equal (`softAgree_all`, `Glue/SoftAgree.lean`: where the ring
reference's run answers, the soft run answers the same with an empty `soft.gen`).

Track W28 (2026-12-07): the field `naryReturns` of `LinkedLeft` is gone: `hT.naryReturns` is
`naryReturns_of_rest` (track T1b, `Glue/NaryRest.lean`) from `hD` and the field `rest`.
The field `ans` of `FinRest` (asked in `rest` and `finRest`) is gone: `leaves_of_rest` reads
`finRestAns` (track T1, `Glue/OneAnsTab.lean`), whose W26 item is `Compiler.doneItems_of_run`.
The field `run` of `LoopLeft` (`DoneRunTotal`, asked in `FinRest.loop`) is gone: `nestOwn_of_m2`
proves it by `doneRunTotal_of_items` (no item left) from its own facts.

`full17_top`, `FinTabOK`, `Glue/Top17.lean` are unchanged.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan SccLoop

/-- **The baking half of `+ska-poke` at a reached state, with no hypothesis** (the `hS` of the
reach theorems at the top): `spRestReach_of_leaves` at `route17` on `spLeavesReach17_of`
(`BakeLinkAt` is a theorem, `Glue/BakeLeaf.lean`) and P17's `anaRegsGood_of_fast`. -/
theorem spRestReach17 : SpRestReach ArP :=
  spRestReach_of_leaves route17 (spLeavesReach17_of (anaRegsGood_of_fast envP rfl regFast_keeps_ok))

/-- **Where `fix` is asked by `full17_linked`**: at a state of `I17` (where `FinTabOK`
asks it), or at the state of a `UnaryRun` pair that is `PGood6` with `jets-hot = ~` (where the
field `cache` needs them: the state after `+scc-of`, or the mid state of a `%full`, whose table no
state of `I17` has yet; track K58, section 3). -/
def RunOr17 (st : PSt) : Prop :=
  I17 st ∨ ∃ b, UnaryRun ArP st b ∧ PGood6 OptTotal st ∧ st.hot = A 0

theorem runOr17_good {st : PSt} (h : RunOr17 st) : PGood6 OptTotal st := by
  rcases h with h | ⟨_, _, h, _⟩
  · exact h.2.good8.good7.good6
  · exact h

/-- **WHAT IS LEFT OF `hT : FinTabOK T F FM FN (TabReach ArP)` AT `T := tabOf`** (track K60), in
one record.  The fields `env`, `fin`, `cache` (links) and `means` (a state fact) of `FinTabOK` are
NOT here: they are theorems from `rest`, `finRest`, `fix` and the hypothesis `hD` of the
top (`finTabOK_of_left`); nor is `frame`, a theorem since track V2 (`frameGood17`), nor `agree`, a
theorem since track V4 (`softAgree_all`).  The other eight fields of `FinTabOK` stand word for word at
`T := tabOf`, `X := TabReach ArP`, except `fix`, asked at `RunOr17` (more states);
nor are `softStable`, `softJets`, theorems since track V3 (`softR_poke_moves`, `softR_jets_moves`).
Kinds (track K56, section 1): TOTALITY (a model answers, or the pill returns at all), MODEL FACT (a
fact of the Lean models alone), CONTRACT (of the emitted code), CHOICE (of the prover).  No field
says that a function of the compiler returns a model's value. -/
structure LinkedLeft (F : FinData) (FM : MonoClassH) (FN : NaryClass) : Prop where
  /-- CHOICE (`sof`, `FinRest.sofIs`), TOTALITY (`FinRest.answers`, and `inl`, `may`,
  `must` of `loop`) and MODEL FACTS (`FinRest.oneF`, `envIs` and `fdata` of `loop`, the
  leaf `callees`) at every `UnaryRun` pair (`RestAll`, track K59): what the links `env` and `cache`
  and the reach of the two state facts `inl0`, `agree0` take. -/
  rest : RestAll F (UnaryRun ArP)
  /-- The same record `FinRest` (CHOICE, TOTALITY, MODEL FACTS; no `callees`) at the pairs of the
  field `fin`: a state of `I17`, a key with no `nary.cache` entry, the `sccs.cache` that `+scc-of`
  returned.  A second class of pairs beside `rest` (track K59, finding 3: `F` reads the state). -/
  finRest : ∀ (st : PSt) b (e : VarEntry FinMap) q, I17 st ∧ TabReach ArP st.long →
    FinMap.get st.long.code b = some e → Treap.get st.cache.nary b = none →
    ArP.sccOf b st.long st.cache.sccs = some q →
    ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE → ∃ sof, FinRest F st q.2 COLE sof
  /-- MODEL FACT (`FinTabOK.fix`, at `RunOr17` in the place of `I17`): the final pass's data `F` is
  the table's. -/
  fix : ∀ (st : PSt) b env nm ord pes, RunOr17 st → TabReach ArP st.long → F st b env nm ord pes →
    inlP st.long st.jets st.hot b = some nm ∧ tabOf.ord st.long st.hot b = ord ∧
    tabOf.pes st.long st.hot b = pes ∧
    (pes ≠ none → env.ring b = ringOf (coleP st.jets) b) ∧
    Comp.EnvOn false env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
      (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) nm ∧
    ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c
  /-- MODEL FACT (`FinTabOK.inFrag`, word for word; it serves the contracts): every nomm the no-ring
  reference compiles is in the classes `FM`, `FN`. -/
  inFrag : InFragOnH CSet ArP libP (noRingD (DOf tabOf)) snP (refN ArP (refS (DOf tabOf))) FM FN
    fun long jets hot => TrOf (Rd17 ArP) long jets hot ∧ TabReach ArP long
  /-- MODEL FACT (`FinTabOK.callee`, word for word): the needs the table gives are those of the
  reference's n-ary forms (the fixed-point equation). -/
  callee : ∀ long jets hot b m, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    Comp.CalleeNeeds ((DOf tabOf).env long jets hot b m) (refN ArP (refS (DOf tabOf)) long jets hot)
  /-- CONTRACT (`FinTabOK.softContract`, word for word): of the optimized soft form where no ring
  reference answers, at a hint-free nomm. -/
  softContract : ∀ long jets hot b nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    refR (DOf tabOf) long jets hot b false = none → tabOf.pes long hot b = none →
    inlP long jets hot b = some nm → nm.noHint = true →
    softR (DOf tabOf) long jets hot b false = some s →
    BellContract libP (refN ArP (refS (DOf tabOf)) long jets hot) b false (ArP.optimize s)
  /-- CONTRACT (`FinTabOK.softPess`, word for word): of the optimized soft form at a pessimized
  finish, at a hint-free nomm. -/
  softPess : ∀ long jets hot b np nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    tabOf.pes long hot b = some np → inlP long jets hot b = some nm → nm.noHint = true →
    softR (DOf tabOf) long jets hot b false = some s →
    BellContract libP (refN ArP (refS (DOf tabOf)) long jets hot) b false (ArP.optimize s)
  /-- CONTRACT (`FinTabOK.softHinted`, word for word): of the optimized soft form of a hinted nomm. -/
  softHinted : ∀ long jets hot b nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
    inlP long jets hot b = some nm → nm.noHint = false →
    softR (DOf tabOf) long jets hot b false = some s →
    BellContract libP (refN ArP (refS (DOf tabOf)) long jets hot) b false (ArP.optimize s)

/-- **`DFix (DOf T) F I` from the statement of the field `fix` at a state predicate `I` of `PGood6`
states** (track K60).  It is the proof of `dFix_DOf` (`Glue/Instance17.lean`), which is its instance
at `I := fun st => I17 st ∧ X st.long` and should become so (that file is read-only for this track;
the proof reads the field `fix` and `PGood4` of the state only). -/
theorem dFix_of_fix {T : FinTab} {F : FinData} {I : PSt → Prop} (hg : ∀ st, I st → PGood6 OptTotal st)
    (hfix : ∀ (st : PSt) b env nm ord pes, I st → F st b env nm ord pes →
      inlP st.long st.jets st.hot b = some nm ∧ T.ord st.long st.hot b = ord ∧ T.pes st.long st.hot b = pes ∧
      (pes ≠ none → env.ring b = ringOf (coleP st.jets) b) ∧
      Comp.EnvOn false env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (T.need st.long st.hot)
        (T.sure st.long st.hot) (T.sof st.long st.hot b)) nm ∧
      ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c) : DFix (DOf T) F I := by
  intro st b env nm ord pes cape data hi hf hl
  obtain ⟨hinl, hord, hpes, hring, henv, hmean⟩ := hfix st b env nm ord pes hi hf
  have g4 := (hg st hi).good5.good4
  have hC : Comp.EnvOn false (envD T st.long st.jets st.hot b) env nm := ⟨fun c hc =>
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
  refine Comp.finishLFCS2_congr TreapMap.tap hC (Comp.SndOn.refl (snP st.long) _) ord cape _ _ fun x hx => ?_
  cases pes with
  | none => cases hx
  | some np =>
    obtain rfl : (b, np) = x := Option.some.inj hx
    exact (hring (Option.some_ne_none np)).symm

/-- **`FinTabOK.optPill` is a THEOREM from the field `inFrag` and `hK`'s totality fields** (track T7;
the field `optPill` of `LinkedLeft` is gone since 2026-12-07): on every form of the no-ring reference at a reached table the pill's
`+optimize` returns the noun of `ArP.optimize` of it. -/
theorem optPill_of_inFrag {FM : MonoClassH} {FN : NaryClass} (hK : ClassLeavesH CSet libP FM FN)
    (hF : InFragOnH CSet ArP libP (noRingD (DOf tabOf)) snP (refN ArP (refS (DOf tabOf))) FM FN
      fun long jets hot => TrOf (Rd17 ArP) long jets hot ∧ TabReach ArP long) :
    ∀ long jets hot b m s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      ref0 (DOf tabOf) long jets hot b m = some s →
      nock (C optBody (C s.toNoun optC)) optBody = some (ArP.optimize s).toNoun := by
  intro long jets hot b m s hX hI ht hs
  have hT := (refTotal_on (refSideMOnH_refDH hF) hK.totalMono hK.totalNary) long jets hot b m s hI ⟨ht, hX⟩ hs
  rw [← optP_eq]
  exact optP_optimizeP (optAnswers_of_total hT.2)

/-- **`FinTabOK` AT THE TABLE MODEL, FROM WHAT IS LEFT** (track K60): the hypothesis `hT` of
`full17_top` at `T := tabOf`, from `LinkedLeft` and the hypothesis `hD` of the top.
* `env`: `gateLeavesAll_of_rest` (the leaves, `agree0` discharged) and `gateRestAt_of_leaves` at the
  table's `env`, with `inl0` by `agree0_of_run`; the record's `need` IS `tabOf.need st.long ~`,
  so its second conjunct is `jets-hot = ~`.
* `means`: `meanCalls_of_good` (a state fact of `PGood6`).
* `cache`: `cache_of_rest` at `J := fun st => RunOr17 st ∧ TabReach ArP st.long`, with `DFix` by
  `dFix_of_fix` on the field `fix` and `SoftAgree` the theorem `softAgree_all` (track V4); a `UnaryRun` pair is in `J` by
  the right disjunct of `RunOr17`.
* `fin`: `fin_of_rest`.
* `fix`: the field at the left disjunct of `RunOr17`; `agree`: `softAgree_all` at `I17` (track V4).
* `frame` (track V2): `framePoke_of_good` at the theorem `frameGood17`, LAST (the reach of the
  clause reads the frame at good states only, `FrameGood`, so there is no cycle).
* `softStable`, `softJets` (track V3): `softR_poke_moves` and `softR_jets_moves` at the right
  disjunct of `SoftAt` (the form pessimizes), with `StableDR` by `stableDR_of_frame` at that frame
  (`PGood9` at the reached states by `agree0_of_reach`), `SndFrame` the theorem `sndFrame17`,
  `RingBlindD` the theorem `ringBlind_DOf`, and `hO` (the top's).
The other seven: the fields.  `hS` is `spRestReach17`. -/
theorem finTabOK_of_left {F : FinData} {FM : MonoClassH} {FN : NaryClass} (hD : DireParts ArP)
    (hO : OptRing ArP) (hK : ClassLeavesH CSet libP FM FN) (hL : LinkedLeft F FM FN) :
    FinTabOK tabOf F FM FN (TabReach ArP) :=
  have hFG : FrameGood ArP tabOf := frameGood17
  have hFr : FramePoke ArP tabOf (TabReach ArP) := framePoke_of_good hD spRestReach17 hFG hL.rest
  have hSD : StableDR ArP (DOf tabOf) := stableDR_of_frame route17
    (fun _ h => (agree0_of_reach hD spRestReach17 hFG hL.rest h).1) (fun _ h => tabReach_of_i14 h) hFr
  { env := fun st b e COLE _ hg hh hw he hcole => by
      obtain ⟨sof, lv⟩ := gateLeavesAll_of_rest hD spRestReach17 hFG hL.rest st b e COLE hw hg hh he hcole
      obtain ⟨NM, CA, H⟩ := gateRestAt_of_leaves sof hg hh (flagsLoob_good st hg) he hcole (inSc_of_run hw)
        (agree0_of_run hD spRestReach17 hFG hL.rest hw).1 lv
      exact ⟨NM, CA, tabOf.need st.long (A 0), tabOf.sure st.long (A 0), sof, H, fun c k _ _ => by rw [hh]⟩
    means := fun st b _ hg _ => meanCalls_of_good hg
    cache := cache_of_rest (J := fun st => RunOr17 st ∧ TabReach ArP st.long)
      (dFix_of_fix (fun st hi => runOr17_good hi.1) fun st b env nm ord pes hi hf =>
        hL.fix st b env nm ord pes hi.1 hi.2 hf)
      (softAgree_all ArP _ _)
      (fun st b hX hg hh hw => ⟨Or.inr ⟨b, hw, hg, hh⟩, hX⟩) hD spRestReach17 hFG hL.rest
    fin := fin_of_rest hD spRestReach17 hFG hL.rest hL.finRest
    fix := fun st b env nm ord pes hi hX hf => hL.fix st b env nm ord pes (Or.inl hi) hX hf
    agree := fun st b x s hX hi => softAgree_all ArP (DOf tabOf) I17 st b x s hi
    naryReturns := naryReturns_of_rest hD spRestReach17 hFG hL.rest
    inFrag := hL.inFrag
    optPill := optPill_of_inFrag hK hL.inFrag
    callee := hL.callee
    frame := hFr
    softContract := hL.softContract
    softPess := hL.softPess
    softHinted := hL.softHinted
    softStable := fun st s f r b np x _ hi hk _ hpe hs => softR_poke_moves route17 hSD sndFrame17 hO hi.1 hk
      (Or.inr (show tabOf.pes st.long st.hot b ≠ none by rw [hpe]; exact Option.some_ne_none np)) hs
    softJets := fun st rs p r b np x _ hi _ hpe hs => softR_jets_moves (ringBlind_DOf tabOf) hO hi.1.2 st.jets r.1
      (Or.inr (show tabOf.pes st.long (A 0) b ≠ none by rw [hpe]; exact Option.some_ne_none np)) hs }

/-- **`Ska.Full` WITH THE LINKS OF `hT` DISCHARGED** (track K60; BESIDE the top, which is
unchanged): `full17_top` at the table model `T := tabOf`, its hypothesis `hT` built by
`finTabOK_of_left`, its hypothesis `hQ : SndFrame ArP inlP` the theorem `sndFrame17` (track V1:
`+sound` of the grown table is the old one at every nomm whose calls are old bells, and the
finishers read it at parts of their nomm only).  The four other hypotheses of the top pass through
unchanged (kinds by track K56, section 1): `hD` TOTALITY (`unaryKeeps`, `leaves.naryCls`: the model's optimizer answers on
the straights the gates return; its link part is the theorem `optTotal_of_inv`; its two STATE
FACT fields `restKeys`, `leaves.naryKeys` are theorems since track D1 step B, merged 2026-12-05);
`hO` MODEL FACT on `OptTotal` inputs (outside them a
statement about two returns of the pill's `+optimize`, kind not decided, K56 1.2);
`hK` CONTRACT (`rawMono`, `rawNary`, `entryMono`, `entryNary`), MODEL FACT (`optInMono`,
`optInNary`), TOTALITY (`totalMono`, `totalNary`).  The former `hA : CalleeNeedsAlloc` (STATE FACT) is the
theorem `calleeNeedsAlloc_of hD spRestReach17 hL.rest` since 2026-12-07 (track T7b).  `hL`: the record `LinkedLeft`, every field with its kind. -/
theorem full17_linked (F : FinData) {FM : MonoClassH} {FN : NaryClass}
    (hD : DireParts ArP)
    (hO : OptRing ArP) (hK : ClassLeavesH CSet libP FM FN)
    (hL : LinkedLeft F FM FN) : Ska.Full :=
  full17_top tabOf F hD hO sndFrame17 hK (calleeNeedsAlloc_of hD spRestReach17 hL.rest)
    (finTabOK_of_left hD hO hK hL)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.spRestReach17
open Formalization SkaModel Glue in
#check @Glue.RunOr17
open Formalization SkaModel Glue in
#check @Glue.LinkedLeft
open Formalization SkaModel Glue in
#check @Glue.dFix_of_fix
open Formalization SkaModel Glue in
#check @Glue.finTabOK_of_left
open Formalization SkaModel Glue in
#check @Glue.full17_linked
open Formalization SkaModel Glue in
#print axioms Glue.dFix_of_fix
open Formalization SkaModel Glue in
#print axioms Glue.finTabOK_of_left
open Formalization SkaModel Glue in
#print axioms Glue.full17_linked
open Formalization SkaModel Glue in
#print axioms Glue.full17_top
open Formalization SkaModel Glue in
#check @Glue.full17_top
open Formalization SkaModel Glue in
#print axioms Glue.optPill_of_inFrag
