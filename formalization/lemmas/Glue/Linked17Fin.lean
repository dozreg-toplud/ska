import lemmas.Glue.LeftModel

/-!
# The top `full17_linked` at the final pass's data `F := finT` (track T8, 2026-12-07)

`full17_linked` was stated at any `F : FinData` (track K60, `Glue/Linked17.lean`).  Here it is stated
at `F := finT` (`Glue/TabOf.lean`), the intended final-pass data, where three MODEL FACTS of its record
are theorems of `Glue/LeftModel.lean` (which imports `Glue/Linked17.lean`, so the top lives here):
* `FinRest.oneF`: `oneFData_finT` (track L1);
* `FinRest.loop`'s `envIs`: `loopEnvIs_pill` (L2);
* `FinRest.loop`'s `fdata`: `fdata_finT_pill` (L4).
Each asks `PGood6 OptTotal st`, `st.hot = ~` and `slot 190` at the pair: `RestAll` has them as
premises (the `UnaryRun` pairs of the field `rest`), and `I17` has them as its `good6` and `hot` (the
pairs of the field `finRest`).  So `rest` and `finRest` ask the CHOICE of `sof` alone (`SofChoice`, the
type of `FinRest.sofIs`), and `rest` the leaf `callees` beside it.

* `SofChoice`: the choice;
* `finRest_finT`: `FinRest finT` from the choice, at a `PGood6` pair with `jets-hot = ~`;
* `restAll_finT`: `RestAll (FinRest finT) W` from `RestAll` at the choice;
* `LinkedLeft FM FN`, `finTabOK_of_left`, **`full17_linked`** (moved from `Glue/Linked17.lean`, at `finT`).

The general records stay: `RestAll R W` (its record `R` a parameter since this track) and `FinRest F`,
which the lemmas of `Glue/AgreeReach.lean`, `Glue/NaryRest.lean`, `Glue/NeedsAllocOf.lean` and
`Glue/SccFinalTab.lean` take at `R := FinRest F` and any `F`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan SccLoop

/-- **THE CHOICE of the gate's `sof`** (CHOICE; the type of the field `FinRest.sofIs`): at the state's
table and the noun `COLE` of `call.cole`, the test `sof` is the gate's (`sofIsTest_envOf`; `rfl` at
`sofTest`). -/
def SofChoice (st : PSt) (COLE : Noun) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop :=
  ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb

/-- **THE RECORD `FinRest` AT `F := finT` FROM THE CHOICE** (track T8): at a `PGood6` state with
`jets-hot = ~` and the `COLE` of its `call.cole`, at any `sccs.cache` `sc`, the model facts `oneF`
(`oneFData_finT`, with `coleP_of_good`), `loop.envIs` (`loopEnvIs_pill`) and `loop.fdata`
(`fdata_finT_pill`) are theorems. -/
theorem finRest_finT {st : PSt} {sc : FinMap Bell (FinMap Bell Unit)} {COLE : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} (hg6 : PGood6 OptTotal st) (hh : st.hot = A 0)
    (h190 : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (hsof : SofChoice st COLE sof) :
    FinRest finT st sc COLE sof :=
  have hC := hg6.good5.good4.good3.good2.closed
  { sofIs := hsof
    oneF := fun _ _ hd => oneFData_finT (coleP_of_good hg6 h190) hh hC hd
    loop := fun b _ hd NR CR =>
      ⟨loopEnvIs_pill hC hg6.good5.good4.info (trapCalls_of_sites hg6.good5.good4.sites) hd hsof,
        fdata_finT_pill hg6 hh h190 hsof b hd NR CR⟩ }

/-- **`RestAll` AT `FinRest finT` FROM `RestAll` AT THE CHOICE** (track T8): `finRest_finT` at the
premises `RestAll` gives (`PGood6`, `jets-hot = ~`, `slot 190`). -/
theorem restAll_finT {W : PSt → Bell → Prop} (h : RestAll (fun st _ => SofChoice st) W) :
    RestAll (FinRest finT) W := fun st b e hw hg hh he COLE h190 => by
  obtain ⟨sof, hs, hc⟩ := h st b e hw hg hh he COLE h190
  exact ⟨sof, finRest_finT hg hh h190 hs, hc⟩

/-- **WHAT IS LEFT OF `hT : FinTabOK T F FM FN (TabReach ArP)` AT `T := tabOf`, `F := finT`** (track
K60; track T8: at `F := finT`), in one record.  The fields `env`, `fin`, `cache` (links) and `means`
(a state fact) of `FinTabOK` are NOT here: they are theorems from `rest`, `finRest`, `fix` and the
hypothesis `hD` of the top (`finTabOK_of_left`); nor is `frame`, a theorem since track V2
(`frameGood17`), nor `agree`, a theorem since track V4 (`softAgree_all`).  The other eight fields of
`FinTabOK` stand word for word at `T := tabOf`, `X := TabReach ArP`, except `fix`, asked at `RunOr17`
(more states); nor are `softStable`, `softJets`, theorems since track V3 (`softR_poke_moves`,
`softR_jets_moves`).  Track T8: nor are the model facts `oneF`, `loop.envIs`, `loop.fdata` of
`FinRest` (`finRest_finT`).
Kinds (track K56, section 1): TOTALITY (a model answers, or the pill returns at all), MODEL FACT (a
fact of the Lean models alone), CONTRACT (of the emitted code), CHOICE (of the prover).  No field
says that a function of the compiler returns a model's value. -/
structure LinkedLeft (FM : MonoClassH) (FN : NaryClass) : Prop where
  /-- CHOICE (`sof`, `SofChoice`) and MODEL FACT (the leaf `callees`) at every `UnaryRun` pair
  (`RestAll`, track K59): what the links `env` and `cache` and the reach of the two state facts
  `inl0`, `agree0` take, with `FinRest finT` by `restAll_finT` (track T8: the record was
  `FinRest F`, whose `oneF`, `loop.envIs`, `loop.fdata` are theorems at `finT`). -/
  rest : RestAll (fun st _ => SofChoice st) (UnaryRun ArP)
  /-- The same CHOICE (no `callees`) at the pairs of the field `fin`: a state of `I17`, a key with
  no `nary.cache` entry, the `sccs.cache` that `+scc-of` returned.  A second class of pairs beside
  `rest` (track K59, finding 3: `F` reads the state); `FinRest finT` by `finRest_finT` (track T8: it
  asked `FinRest F st q.2 COLE sof`). -/
  finRest : ∀ (st : PSt) b (e : VarEntry FinMap) q, I17 st ∧ TabReach ArP st.long →
    FinMap.get st.long.code b = some e → Treap.get st.cache.nary b = none →
    ArP.sccOf b st.long st.cache.sccs = some q →
    ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE → ∃ sof, SofChoice st COLE sof
  /-- MODEL FACT (`FinTabOK.fix`, at `RunOr17` in the place of `I17`): the final pass's data `finT`
  is the table's, where the final pass reads it.  Track L3 (2026-12-07, a NARROWING): `Comp.FinOn`,
  so the test `sof` is compared with the table's only at the arguments the soft run passes (`SofOn`
  at `sofArgs ~ nm`), the rest of the environment as `EnvOn` asks, the ring at `b` when pessimized
  (the clause that stood beside).  It compared `sof` at every argument (`EnvOn` against
  `envOf .. (tabOf.sof ..)`), which with `FinRest.sofIs` and `loop.fdata` fails on the corpus
  (`fix_gate_sof`; witness `checks/Glue/LeftModelSofCheck.lean`). -/
  fix : ∀ (st : PSt) b env nm ord pes, RunOr17 st → TabReach ArP st.long → finT st b env nm ord pes →
    inlP st.long st.jets st.hot b = some nm ∧ tabOf.ord st.long st.hot b = ord ∧
    tabOf.pes st.long st.hot b = pes ∧
    Comp.FinOn env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
      (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) nm b pes ∧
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

/-- **`FinTabOK` AT THE TABLE MODEL, FROM WHAT IS LEFT** (track K60; track T8: at `F := finT`): the
hypothesis `hT` of `full17_top` at `T := tabOf`, `F := finT`, from `LinkedLeft` and the hypothesis
`hD` of the top.  The record `RestAll (FinRest finT)` is `restAll_finT` of the field `rest`, and the
`FinRest finT` of the field `fin`'s pairs is `finRest_finT` at `I17`'s `good6` and `hot` (track T8).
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
theorem finTabOK_of_left {FM : MonoClassH} {FN : NaryClass} (hD : DireParts ArP)
    (hO : OptRing ArP) (hK : ClassLeavesH CSet libP FM FN) (hL : LinkedLeft FM FN) :
    FinTabOK tabOf finT FM FN (TabReach ArP) :=
  have hR : RestAll (FinRest finT) (UnaryRun ArP) := restAll_finT hL.rest
  have hFG : FrameGood ArP tabOf := frameGood17
  have hFr : FramePoke ArP tabOf (TabReach ArP) := framePoke_of_good hD spRestReach17 hFG hR
  have hSD : StableDR ArP (DOf tabOf) := stableDR_of_frame route17
    (fun _ h => (agree0_of_reach hD spRestReach17 hFG hR h).1) (fun _ h => tabReach_of_i14 h) hFr
  { env := fun st b e COLE _ hg hh hw he hcole => by
      obtain ⟨sof, lv⟩ := gateLeavesAll_of_rest hD spRestReach17 hFG hR st b e COLE hw hg hh he hcole
      obtain ⟨NM, CA, H⟩ := gateRestAt_of_leaves sof hg hh (flagsLoob_good st hg) he hcole (inSc_of_run hw)
        (agree0_of_run hD spRestReach17 hFG hR hw).1 lv
      exact ⟨NM, CA, tabOf.need st.long (A 0), tabOf.sure st.long (A 0), sof, H, fun c k _ _ => by rw [hh]⟩
    means := fun st b _ hg _ => meanCalls_of_good hg
    cache := cache_of_rest (J := fun st => RunOr17 st ∧ TabReach ArP st.long)
      (dFix_of_fix (fun st hi => runOr17_good hi.1) fun st b env nm ord pes hi hf =>
        hL.fix st b env nm ord pes hi.1 hi.2 hf)
      (softAgree_all ArP _ _)
      (fun st b hX hg hh hw => ⟨Or.inr ⟨b, hw, hg, hh⟩, hX⟩) hD spRestReach17 hFG hR
    fin := fin_of_rest hD spRestReach17 hFG hR fun st b e q hi he hn hq COLE h190 => by
      obtain ⟨sof, hs⟩ := hL.finRest st b e q hi he hn hq COLE h190
      exact ⟨sof, finRest_finT hi.1.2.good8.good7.good6 hi.1.2.hot h190 hs⟩
    fix := fun st b env nm ord pes hi hX hf => hL.fix st b env nm ord pes (Or.inl hi) hX hf
    agree := fun st b x s hX hi => softAgree_all ArP (DOf tabOf) I17 st b x s hi
    naryReturns := naryReturns_of_rest hD spRestReach17 hFG hR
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
unchanged; track T8: at the final pass's data `F := finT`, with no `F` parameter): `full17_top` at the
table model `T := tabOf` and `F := finT`, its hypothesis `hT` built by `finTabOK_of_left`, its
hypothesis `hQ : SndFrame ArP inlP` the theorem `sndFrame17` (track V1: `+sound` of the grown table
is the old one at every nomm whose calls are old bells, and the finishers read it at parts of their
nomm only).  The four other hypotheses of the top pass through unchanged (kinds by track K56,
section 1): `hD` TOTALITY (`unaryKeeps`, `leaves.naryCls`: the model's optimizer answers on the
straights the gates return; its link part is the theorem `optTotal_of_inv`; its two STATE FACT fields
`restKeys`, `leaves.naryKeys` are theorems since track D1 step B, merged 2026-12-05); `hO` MODEL FACT
on `OptTotal` inputs (outside them a statement about two returns of the pill's `+optimize`, kind not
decided, K56 1.2); `hK` CONTRACT (`rawMono`, `rawNary`, `entryMono`, `entryNary`), MODEL FACT
(`optInMono`, `optInNary`), TOTALITY (`totalMono`, `totalNary`).  The former `hA : CalleeNeedsAlloc`
(STATE FACT) is the theorem `calleeNeedsAlloc_of hD spRestReach17 (restAll_finT hL.rest)` since
2026-12-07 (track T7b).  `hL`: the record `LinkedLeft`, every field with its kind. -/
theorem full17_linked {FM : MonoClassH} {FN : NaryClass}
    (hD : DireParts ArP)
    (hO : OptRing ArP) (hK : ClassLeavesH CSet libP FM FN)
    (hL : LinkedLeft FM FN) : Ska.Full :=
  full17_top tabOf finT hD hO sndFrame17 hK (calleeNeedsAlloc_of hD spRestReach17 (restAll_finT hL.rest))
    (finTabOK_of_left hD hO hK hL)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.SofChoice
open Formalization SkaModel Glue in
#check @Glue.finRest_finT
open Formalization SkaModel Glue in
#check @Glue.restAll_finT
open Formalization SkaModel Glue in
#check @Glue.LinkedLeft
open Formalization SkaModel Glue in
#check @Glue.finTabOK_of_left
open Formalization SkaModel Glue in
#check @Glue.full17_linked
open Formalization SkaModel Glue in
#print axioms Glue.finRest_finT
open Formalization SkaModel Glue in
#print axioms Glue.finTabOK_of_left
open Formalization SkaModel Glue in
#print axioms Glue.full17_linked
