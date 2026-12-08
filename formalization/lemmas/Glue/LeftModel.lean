import lemmas.Glue.Linked17
import lemmas.Compiler.CompSccLoopKids
import lemmas.Compiler.CompSccLoopClose
import lemmas.Compiler.CompSccOfMissEnc
import lemmas.Ska.TotInvFinish
import lemmas.Ska.SoftCntStOf
import lemmas.Glue.DireMap

/-!
# `LinkedLeft`'s model facts at `F := finT` (track L1, 2026-12-07)

The top `full17_linked` asks `hL : LinkedLeft F FM FN`; its MODEL FACTS at the intended `F := finT`
(`Glue/TabOf.lean`) are `fix`, `callee`, and, inside `rest` / `finRest` (`FinRest`), `oneF`,
`loop.envIs`, `loop.fdata`.  This file proves what of them holds with no new leaf, and reduces the
others to their named leaves (report `reports-2026-12-07/track-L1.md`, section 3):

* **L3 for the loop** (`compRealS2_noRing`, `cfgRealSS2_noRing`): the configuration of the loop is
  the same with every ring dropped: the sweeps read `need`, `sure` and `cod` only (`shapeEnvOf`), and
  the `%done` compile is ring-blind (`ringBlindDone`, track T1).
* **`oneF` at `finT`** (`oneFData_finT`): a THEOREM at a state with `jets-hot = ~` and a closed code
  table, for the `COLE` of `call.cole`.  The run of the record with the rings returns the `NextL` of
  the table's run with none (`runLCS2_noRing_nex`, from track R2's `runLCS2_ssim`), so its shape is
  `ordT`; a `doneT` bell's final pass starts from the empty state, so the table's `pes` is `~`.
* **`fix` at `finT` from L1 alone** (`fix_finT`): track M's `tabOf_fix` with `tabSt_some`
  (track W2), the key of `b` from `inlP` (`inlOf_key`), and `CodeClosed`, `InfoCalls`, `TrapCalls`
  from `PGood4` of the `RunOr17` state.  What is left is exactly L1 (`FinalStillT`) at the keys of
  the reached tables whose SCC goes through the loop.
* **KIDS** (`kidsL_kidsOf`): the `kids` the pill's `+compile-scc-in` computes are the table's `kidsT`
  at every member, as lists (`csi_kids`, `tapList_set_ext`); executed first by
  `checks/Glue/LeftModelKidsCheck.lean`.
* **`loop.envIs` at `finT` a THEOREM** (`loopEnvIs_of`, `loopEnvIs_pill` at the pill's `kids`; track
  L2): the gate's loop at `rTab` has the table's configuration (`cfgAgree_rTab`: `kids`, order, rings,
  the sweeps, the calls of the members being members or below `b`, `below_of_member`, and the `%done`
  compile), so `tabOf_agree` gives the field, from the gate's choice of `sof` (`FinRest.sofIs`) and the
  invariants of the code table alone.
* **DONEAGREE** (`doneAgree`, track L2): the `%done` compile at `envTab` with no ring and the gate's
  `sof` is the one at `envSofT`: the soft run compares `sof` only at the arguments it reads
  (`runLCS2_congr_sof`, `Ska/CompEnvCongr.lean`), and there the gate's unmasked test is the table's
  masked one (`tabOf_sof`, `sofT_eq`: the member's calls are reached from `b`).
* **FINDINGS on `loop.fdata`** (track L2): at `F := finT` the field asked the gate's environment EQUAL
  to the table's `envFinT`, whose need outside the SCC is the table below `b` only (`finT_gate_need`);
  and at ANY `F`, `fix` (which compared `sof` at every argument) with `sofIs` at the environment
  `FDataOK` handed `F` pins the masked test to the unmasked one at every made-form (`fix_gate_sof`),
  which fails where a made-form calls a bell `b` does not reach.  WITNESS (track L3):
  `checks/Glue/LeftModelSofCheck.lean`, at 106 of the 113 loop members with a no-key call on the 73
  tables of `TabModelCheck` (first: case `dec`).  So track L3 restated both fields with
  `Comp.FinOn` (`Ska/CompEnvCongr.lean`: the environments compared where the final pass reads them;
  `fix` against the table's environment, `loop.fdata` at an `env'` that `F` admits against the
  gate's), each weaker than before; `fix_finT` is the new `fix` at `finT`.
* **`loop.fdata` at `finT` a THEOREM** (`fdata_finT_pill`, track L4) at every state where `FinRest` is
  asked: VIEWS (`envFinT_gate`: the table's state at a member is the gate's final pass, `tabSt_gate`;
  `member` records the views at the member and later members leave the record, `foldl_member_frame`),
  PES (`tabPes_gate`: the table's `finPes` is `pesOf` of the same step, `finPes_member`), and the
  totality that `+sure-of` of the `%done` run's root answers (`doneRun_sureOf`: no look at `0`, from
  the run's `Post`).
* **`callee` at `T := tabOf` from three named leaves** (`callee_of`, track L4): REFANS (T: the
  reference answers at a reached bell with a table need), OPTTOT (the optimizer's class `OptTotal` at
  the reference's straight; there `+optimize` keeps the need, `optimizeP_need`), NEEDNEW (M: where the
  final pass does not pessimize, the reference's need is the table's).  The pessimized case is proved
  (`tabNeed_of_pes`: the table's need at a pessimized bell is the pessimized need, `EvNeed`).
* **NEEDNEW a theorem** (`needNew_tab`, track L5) at a code table with the invariants of a reached
  state: the reference's need at a non-pessimized bell is `+bake-need-ord` of the table's shape `ordT`
  (`refS_need`), the table's need there is `need-new` of its own `%done` compile at `envFinT`
  (`tabNeed_nn`), and the two agree where `+sure-of` of that run answers (`needNew_of`), which it does
  (`tabDone_sureOf`).  REFANS is SOFTANS (`refS_some_of_softR`); OPTTOT is `optTotal_refS` from the
  named premise `RefOptFacts`; `callee_tab` is the field from SOFTANS and `RefOptFacts`.
* **SOFTANS a theorem under L1 at the bell** (`softAns_tab`, track L6): RUNAGREE (`runAgree_tab`: the
  reference's `%done` run at `envD` and the table's at `envFinT` return the same `NextL`, by
  `envOn_envD`), so the reference's collapse is `ordT` (`refCol_ordT`) and `finishLFCS2_of` applies
  at the reference's own run (`refRun_pre`, `doneRun_col`); the pessimized case by `tabPes_kept` and
  `tabNn_ord`.  `RefOptFacts` from `hD`'s `NaryFacts finT W` at a state of `W` (`refOptFacts_of`).
  `callee_tab` now asks L1 at the keys `b` reaches and `RefOptFacts` only, at `jets-hot = ~`.
* **L1 a theorem** (`finalStillT_tab`, track L8) at every SCC that goes through the loop of a code
  table with the invariants of a reached state: `hans` (`tabAns`, TOTALITY: both member compiles
  answer at the views the sweeps leave) and `hso` (`tabSof`: the two soft tests agree at every direct
  call; `run1_sure`: the first run of `cfgSof` leaves the sweeps' sure needs).  So `FixOK finT` is the
  theorem `fixOK_finT` (the field `fix` of `LinkedLeft` is gone, the top `full17_linked` is at
  `F := finT` in `Glue/Linked17Fin.lean`), and `callee_tab` asks `RefOptFacts` only.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## L3 for the loop: the configuration does not read the rings -/

open Comp in
/-- **The member compile of the loop does not read the rings** (L3): with `laze := lazeReal xs`
the sweeps read `need`, `sure`, `cod` of the environment only (`shapeEnvOf`), and the `%done`
compile `memDoneMS2` is ring-blind (`ringBlindDone`). -/
theorem compRealS2_noRing (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) :
    compRealS2 { r with env := r.env.noRing, laze := lazeReal xs } snd = compRealS2 { r with laze := lazeReal xs } snd := by
  funext b mode vn vs
  cases mode with
  | done =>
    show (memDoneMS2 (envView r.env r.scc vn vs).noRing snd (r.info b)).getD _ =
      (memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b)).getD _
    rw [← ringBlindDone]
  | may => rfl
  | must => rfl

/-- **L3: the loop's configuration is the same with every ring dropped** (so the loop's states,
`sweepsOf` and `compileSccIn`, are). -/
theorem cfgRealSS2_noRing (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) :
    cfgRealSS2 { r with env := r.env.noRing } xs snd order kids = cfgRealSS2 r xs snd order kids := by
  show cfgRealS2 { r with env := r.env.noRing, laze := lazeReal xs } snd order kids =
    cfgRealS2 { r with laze := lazeReal xs } snd order kids
  unfold cfgRealS2
  rw [compRealS2_noRing]

open Comp in
/-- **The `%done` run with rings returns the `NextL` of the run without** (track R2's
`runLCS2_ssim`, as in `ringBlindDone`). -/
theorem runLCS2_noRing_nex (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL CSet}
    {g1 : GenSf (TreapMap mugF)}
    (h : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) =
      some (nex, g1)) :
    ∃ g0, runLCS2 (S := CSet) (Map := TreapMap mugF) env.noRing snd Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) = some (nex, g0) := by
  have hc := callRel_rings env
  have h0 : GenSfRel (Map := TreapMap mugF) (BRing env.rings fun _ => Option.none) env.ring
      (GenSf.ofGen gen0) (GenSf.ofGen gen0) :=
    ⟨genRel_gen0, (fun k => by
      show HoonMap.get (HoonMap.empty : TreapMap mugF SoftCall) k =
        (HoonMap.get (HoonMap.empty : TreapMap mugF SoftCall) k).map stripS
      rw [HoonMap.get_empty]; rfl), (fun k c h => by
      have h' : HoonMap.get (HoonMap.empty : TreapMap mugF SoftCall) k = some c := h
      rw [HoonMap.get_empty] at h'; cases h')⟩
  have h1 := runLCS2_ssim (S := CSet) env hc snd nm Option.none CGoalL.done [] _ _ h0
  rw [h] at h1
  generalize runLCS2 env.noRing snd Option.none nm (CGoalL.done : CGoalL CSet) []
    (GenSf.ofGen (gen0 : Comp.Gen (TreapMap mugF))) = r0 at h1 ⊢
  rcases r0 with _ | ⟨nex0, s0⟩
  · exact h1.elim
  · obtain ⟨rfl, -⟩ := h1
    exact ⟨s0, rfl⟩

/-! ## `oneF` at `finT` -/

/-- A bell alone in its SCC with no self call is a key, and its SCC is `[b]`. -/
theorem doneT_key {L : LongB FinMap} {b : Bell} (hd : doneT L b = true) :
    sccL L b = [b.toNoun] ∧ ∃ e, FinMap.get L.code b = some e := by
  have hd1 : sccL L b = [b.toNoun] := by
    have hd' := hd
    unfold doneT at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    exact hd'.1
  exact ⟨hd1, (mem_sccL.1 (show b.toNoun ∈ sccL L b by rw [hd1]; exact List.mem_singleton.2 rfl)).1⟩

/-- **At a `doneT` bell the table's pessimized need is `~`**: its final pass is one `%done` compile
from the empty state, which finds no entry (`prev = ~`). -/
theorem tabPes_done (L : LongB FinMap) (h : Noun) {b : Bell} (hd : doneT L b = true) :
    tabOf.pes L h b = Option.none := by
  have hst := (tabOf_done L h hd).1
  show ((tabSt L b).bind fun x => finPes x b.toNoun) = Option.none
  rw [hst, Option.bind_some]
  show finPes ((sccL L b).foldl (fun st k =>
    (member (tabCfg L b (tabEnv L b)) (fun _ => NeedOrd.none) k Mode.done false st).2) St.empty) b.toNoun = _
  rw [(doneT_key hd).1]
  simp [finPes, finEv, member, St.empty]

open Comp in
/-- **THE FIELD `oneF` OF `FinRest` AT `F := finT` IS A THEOREM** (track L1): at a state with
`jets-hot = ~` whose code table is closed, for the noun `COLE` of `call.cole`, `finT` admits the data
of the table's one-bell compile of every `doneT` bell.  The environment is `envFinT` with the rings
of `call.cole` (`coleP`); the nomm of `+inlined` is `inlP` at no hot jet (`inlSt_inlOf`); the shape
of the run with rings is `ordT`, the table's run with none (`runLCS2_noRing_nex`, `envFinT_ring`); the
table's `pes` is `~` (`tabPes_done`). -/
theorem oneFData_finT {st : PSt} {COLE : Noun} (hcole : coleP st.jets = COLE) (hh : st.hot = A 0)
    (hC : CodeClosed st.long.code) {b : Bell} (hd : doneT st.long b = true) :
    OneFData finT st st.long COLE b := by
  intro cape DATA FOL e nm nex g1 ord hb he hn hrun hcol
  obtain ⟨-, hbk⟩ := doneT_key hd
  have hn' := inlSt_inlOf hC hbk hn
  obtain ⟨e', he', -, hnr⟩ := envFinT_ring st.long (A 0) COLE hd (snP st.long) [] (fun _ => [])
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  refine ⟨e, he, by rw [hcole], ?_, ?_, (tabPes_done st.long st.hot hd).symm⟩
  · show inlOf st.long (hotP st.jets st.hot) b = some nm
    rw [hh, hotP_empty]
    exact hn'
  · obtain ⟨g0, hg0⟩ := runLCS2_noRing_nex _ _ nm hrun
    rw [hnr] at hg0
    subst hb
    show ord = (((envFinT st.long _).bind fun envb =>
      (inlOf st.long (fun _ => false) ⟨Sock.mk cape DATA, FOL⟩).bind fun nm =>
        (Comp.runLCS2 (S := CSet) (Map := TreapMap mugF) envb (snP st.long) Option.none nm Comp.CGoalL.done []
          (Comp.GenSf.ofGen Comp.gen0)).bind fun r => Comp.shapeColT r.1.laz cape).getD NeedOrd.none)
    rw [he, Option.bind_some, hn', Option.bind_some]
    have hg0' : Comp.runLCS2 (S := CSet) (Map := TreapMap mugF) e (snP st.long) Option.none nm Comp.CGoalL.done []
        (Comp.GenSf.ofGen Comp.gen0) = some (nex, g0) := hg0
    rw [hg0', Option.bind_some, hcol]
    rfl

/-! ## `fix` at `finT` from L1 alone -/

/-- A bell with a nomm of `+inlined` is a key of the code table. -/
theorem inlOf_key {L : LongB FinMap} {hot : Bell → Bool} {b : Bell} {nm : Nomm} (h : inlOf L hot b = some nm) :
    ∃ e, FinMap.get L.code b = some e := by
  unfold inlOf at h
  split at h
  · rename_i hx
    generalize Classical.choose hx = f at h
    cases f with
    | zero => cases h
    | succ f =>
      simp only [inlinedM] at h
      cases hc : realOf L.code b with
      | none => rw [hc] at h; cases h
      | some n =>
        obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hc
        exact ⟨e, he⟩
  · cases h

/-- **THE FIELD `fix` OF `LinkedLeft` AT `F := finT`, FROM L1 ALONE** (track L1): `tabOf_fix` with
`tabSt_some`, the key of `b` (`inlOf_key`), and the invariants of the code table from `PGood4` of a
`RunOr17` state.  The one premise is L1 (`FinalStillT`) at the keys of the reached tables whose SCC
goes through the loop. -/
theorem fix_finT
    (hL1 : ∀ (st : PSt) b, RunOr17 st → TabReach ArP st.long → (∃ e, FinMap.get st.long.code b = some e) →
      doneT st.long b = false → FinalStillT st.long b) :
    ∀ (st : PSt) b env nm ord pes, RunOr17 st → TabReach ArP st.long → finT st b env nm ord pes →
      inlP st.long st.jets st.hot b = some nm ∧ tabOf.ord st.long st.hot b = ord ∧
      tabOf.pes st.long st.hot b = pes ∧
      Comp.FinOn env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
        (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) nm b pes ∧
      ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c := by
  intro st b env nm ord pes hr hX hF
  have g4 := (runOr17_good hr).good5.good4
  have hbk : ∃ e, FinMap.get st.long.code b = some e := by
    obtain ⟨-, -, -, hinl, -, -⟩ := hF
    exact inlOf_key hinl
  obtain ⟨s, hs⟩ := tabSt_some st.long b
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tabOf_fix st b hs (mem_sccL.2 ⟨hbk, Compiler.Reach.refl b, Compiler.Reach.refl b⟩)
    (hL1 st b hr hX hbk) env nm ord pes hF g4.good3.good2.closed g4.info (trapCalls_of_sites g4.sites)
  exact ⟨h1, h2, h3, Comp.FinOn.of_envOn h5 h4, h6⟩

/-! ## KIDS: the pill's `kids` are the table's -/

open Classical in
/-- **KIDS (the leaf of `loop.envIs`, `loop.fdata`): the `kids` the pill's `+compile-scc-in`
computes are the table's `kidsT` at every member**, as lists.  `csi_kids` gives the members of the
pill's set at `m` (the members `m` calls in `calls.long-ska`), the encodings `callsNoun`,
`sccSet` give the model's (`kidSet`), and two set nouns with the same members have the same
`+tap:in` (`tapList_set_ext`).  So the configuration the gate's loop runs (the order `dfsOrder kids`
too) is the table's.  Executed first: `checks/Glue/LeftModelKidsCheck.lean`. -/
theorem kidsL_kidsOf (L : LongB FinMap) (b : Bell) (CODE JETS JH CA0 : Noun) {k : Noun} (hk : k ∈ sccL L b) :
    kidsL (kidsOf (FinMap.setNoun (sccSet L.code b)) (C CODE (C JETS (callsNoun L))) JH CA0) k = kidsT L b k := by
  have hcalls := callsOK_callsNoun L
  obtain ⟨KIDS, hn, -, hsp⟩ := csi_kids (FinMap.setNoun (sccSet L.code b)) CODE JETS (callsNoun L) JH CA0
    (FinMap.isSet_setNoun _) hcalls.1 (fun k v h => by
      obtain ⟨b', e, -, -, rfl⟩ := (FinMap.get_toNoun _ L.code k v).1 h
      exact FinMap.isSet_setNoun _)
  have hK : kidsOf (FinMap.setNoun (sccSet L.code b)) (C CODE (C JETS (callsNoun L))) JH CA0 = KIDS := by
    unfold kidsOf; rw [hn]; rfl
  rw [hK]
  obtain ⟨m, rfl⟩ := sccL_bell hk
  have hm : Has (FinMap.setNoun (sccSet L.code b)) m.toNoun := (mem_tapList_set (FinMap.isSet_setNoun _) _).1 hk
  obtain ⟨S, hg, hS, hmem⟩ := hsp _ hm
  rw [kidsL_of hg]
  show tapList S = (match bellN m.toNoun with | some m => tapList (FinMap.setNoun (kidSet L b m)) | none => [])
  rw [bellN_toNoun]
  refine tapList_set_ext hS (FinMap.isSet_setNoun _) fun c => ?_
  rw [hmem c]
  constructor
  · rintro ⟨hc, v, hG, hv⟩
    obtain ⟨d, hd, rfl⟩ := (FinMap.has_setNoun _ _).1 hc
    obtain ⟨m', e, he, hme, rfl⟩ := (FinMap.get_toNoun _ L.code _ v).1 hG
    obtain rfl : m = m' := TKey.enc_inj _ _ hme
    obtain ⟨d', hd', hde⟩ := (FinMap.has_setNoun _ _).1 hv
    obtain rfl : d = d' := TKey.enc_inj _ _ hde
    refine (FinMap.has_setNoun _ _).2 ⟨d, ?_, rfl⟩
    have hcp : callsP L m d = true := by
      show (match FinMap.get L.code m with | some e => (FinMap.get e.calls d).isSome | none => false) = true
      rw [show FinMap.get L.code m = some e from he]
      show (e.calls.1 d).isSome = true
      rw [hd']; rfl
    show (if InScc L.code b d ∧ callsP L m d = true then some () else none) = some ()
    rw [if_pos ⟨sccSet_get.1 hd, hcp⟩]
  · intro hc
    obtain ⟨d, hd, rfl⟩ := (FinMap.has_setNoun _ _).1 hc
    have hd2 : InScc L.code b d ∧ callsP L m d = true := by
      by_cases hn : InScc L.code b d ∧ callsP L m d = true
      · exact hn
      · have : (kidSet L b m).1 d = none := by
          show (if InScc L.code b d ∧ callsP L m d = true then some () else none) = none
          rw [if_neg hn]
        rw [this] at hd; cases hd
    refine ⟨(FinMap.has_setNoun _ _).2 ⟨d, sccSet_get.2 hd2.1, rfl⟩, ?_⟩
    have hcp := hd2.2
    cases he : FinMap.get L.code m with
    | none => simp [callsP, he] at hcp
    | some e =>
      have hcx : e.calls.1 d = some () := by
        have h1 : (FinMap.get e.calls d).isSome = true := by simpa [callsP, he] using hcp
        cases hx : FinMap.get e.calls d with
        | none => rw [hx] at h1; cases h1
        | some u => cases u; exact hx
      exact ⟨FinMap.setNoun e.calls, (FinMap.get_toNoun _ _ _ _).2 ⟨m, e, he, rfl, rfl⟩,
        (FinMap.has_setNoun _ _).2 ⟨d, hcx, rfl⟩⟩

/-! ## `loop.envIs`: the gate's loop is the table's, but for the `%done` compile -/

open Classical in
/-- **A direct call or a trap of a member's nomm that is not a member is below `b`** (`calleeOf_inl`
at the member, whose SCC is that of `b`). -/
theorem below_of_member {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    {b : Bell} {k : Noun} (hk : k ∈ sccL L b) {c : Bell}
    (hc : (∃ key, (c, key) ∈ Comp.callInfos (infoT L k).nm) ∨ c ∈ Comp.trapBells (infoT L k).nm)
    (hm : c.toNoun ∉ sccL L b) : (tabSrc L).below b c = true := by
  obtain ⟨m, rfl⟩ := sccL_bell hk
  have hmS : InScc L.code b m := mem_sccL.1 hk
  rcases infoT_inl L m with h0 | hn
  · rw [h0] at hc
    simp [Comp.callInfos, Comp.trapBells] at hc
  · rcases (calleeOf_inl hC hI hT hn hc).1 with ⟨hcm, -⟩ | hbel
    · have e : sccL L m = sccL L b := by
        show tapList (FinMap.setNoun (sccSet L.code m)) = tapList (FinMap.setNoun (sccSet L.code b))
        rw [sccSet_eq hmS]
      rw [e] at hcm
      exact absurd hcm hm
    · have h' : Compiler.Reach L.code m c ∧ ¬ Compiler.Reach L.code c m := of_decide_eq_true hbel
      exact decide_eq_true ⟨hmS.2.1.trans h'.1, fun hcb => h'.2 (hcb.trans hmS.2.1)⟩

/-- **A direct call or a trap of a member's nomm is a callee of `b`** (`CalleeOf`): a member (the
SCC goes through the loop) or a bell below `b` (`below_of_member`). -/
theorem calleeOf_member {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    {b : Bell} (hd : doneT L b = false) {k : Noun} (hk : k ∈ sccL L b) {c : Bell}
    (hc : (∃ key, (c, key) ∈ Comp.callInfos (infoT L k).nm) ∨ c ∈ Comp.trapBells (infoT L k).nm) : CalleeOf L b c := by
  by_cases hm : c.toNoun ∈ sccL L b
  · exact Or.inl ⟨hm, hd⟩
  · exact Or.inr (below_of_member hC hI hT hk hc hm)

open Comp in
/-- **At a call or a trap of a member's nomm, the gate's views and the table's give the same need
and sure need**: a member reads the views on both sides, a bell below `b` the table on both
(`below_of_member`, `envT_need`). -/
theorem envView_tab_at {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) {k : Noun} (hk : k ∈ sccL L b)
    (vn vs : Noun → NeedOrd) {c : Bell}
    (hc : (∃ key, (c, key) ∈ Comp.callInfos (infoT L k).nm) ∨ c ∈ Comp.trapBells (infoT L k).nm) :
    (envView (envTab L COLE (A 0) sof) (sccL L b) vn vs).need c = (envView (envSofT L b) (sccL L b) vn vs).need c ∧
    (envView (envTab L COLE (A 0) sof) (sccL L b) vn vs).sure c = (envView (envSofT L b) (sccL L b) vn vs).sure c := by
  show (if c.toNoun ∈ sccL L b then some (vn c.toNoun) else (envTab L COLE (A 0) sof).need c) =
      (if c.toNoun ∈ sccL L b then some (vn c.toNoun) else (envSofT L b).need c) ∧
    (if c.toNoun ∈ sccL L b then vs c.toNoun else (envTab L COLE (A 0) sof).sure c) =
      (if c.toNoun ∈ sccL L b then vs c.toNoun else (envSofT L b).sure c)
  by_cases hm : c.toNoun ∈ sccL L b
  · rw [if_pos hm, if_pos hm, if_pos hm, if_pos hm]
    exact ⟨rfl, rfl⟩
  · rw [if_neg hm, if_neg hm, if_neg hm, if_neg hm]
    have e := envT_need (tabSrc L) (rkT L) b c (below_of_member hC hI hT hk hc hm)
    exact ⟨e.1.symm, e.2.symm⟩

open Classical Comp in
/-- **At any views, the gate's view environment agrees with the table's where the final pass reads
it** (track L3, `Comp.FinOn`; cut out of `doneAgree`, which is its instance with the rings dropped):
the gate's `envTab` with the views and its `sof` against the table's `envSofT` with the same views
and the rings of `COLE`, on the nomm of a member, given the gate's choice of `sof` (`hsof`, the field
`FinRest.sofIs`):
* but for `sof`, the two agree at the calls and traps of the member's nomm (`envView_tab_at`;
  `pure`, `cod` are the code noun's on both sides, the rings `COLE`'s);
* the two tests agree where the run reads them (`sofArgs`: `(made p ms) p q c` at a call with no
  key): the gate's is `sofTest` on the whole table there (`hsof`), the table's is `sofMask` on what
  `b` reaches (`tabOf_sof` at the callee, `calleeOf_member`), and the mask changes nothing there
  (`sofT_eq`): `b` reaches the calls of `made p ms`, `p`, `q` (`sofArgs_bells`: they are calls of the
  member's nomm) and the callee (`calleeOf_reach`);
* the ring at any bell: `COLE`'s on both sides. -/
theorem finOn_view {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb)
    {k : Noun} (hk : k ∈ sccL L b) (vn vs : Noun → NeedOrd) (b' : Bell) (pes : Option NeedOrd) :
    FinOn (envView (envTab L COLE (A 0) sof) (sccL L b) vn vs)
      { envView (envSofT L b) (sccL L b) vn vs with ring := ringOf COLE } (infoT L k).nm b' pes := by
  obtain ⟨s, hs⟩ := tabSt_some L b
  have hat := fun c (hc : (∃ key, (c, key) ∈ callInfos (infoT L k).nm) ∨ c ∈ trapBells (infoT L k).nm) =>
    envView_tab_at (COLE := COLE) (sof := sof) hC hI hT hk vn vs hc
  have hreach : ∀ c ∈ callBells (infoT L k).nm, reachB L b c = true := fun c hc => by
    obtain ⟨key, hi⟩ := callBells_infos _ c hc
    exact decide_eq_true (calleeOf_reach (calleeOf_member hC hI hT hd hk (Or.inl ⟨key, hi⟩)))
  refine ⟨⟨fun i hi => ⟨congrArg (memoNeed i.2) (hat i.1 (Or.inl ⟨i.2, hi⟩)).1, rfl, rfl, rfl,
      fun _ _ => ⟨(hat i.1 (Or.inl ⟨i.2, hi⟩)).2, fun _ _ _ _ => rfl⟩⟩, fun _ _ => rfl,
      fun _ c hc => (hat c (Or.inr hc)).1⟩, ?_, fun _ => rfl⟩
  rintro ⟨x, p, q, c⟩ ha nd
  have hca : (c, Option.none) ∈ callInfos (infoT L k).nm := (sofArgs_call _ _ _ ha).1
  obtain ⟨ms, hms⟩ : ∃ ms, x = made p ms := (sofArgs_call _ _ _ ha).2
  obtain ⟨hm, hp, hq⟩ := sofArgs_bells (fun c => reachB L b c = true) _ _ hreach (fun _ e => by cases e) _ ha
  subst hms
  have hco := calleeOf_member hC hI hT hd hk (Or.inl ⟨_, hca⟩)
  have e1 : sof (made p ms) p q c nd = sofTest (snP L) (Compiler.codeOf (codeNoun flagsOf L.code))
      ((tabSrc L).sure (rkT L)) (made p ms) p q c nd := hsof ms p q c nd
  show sof (made p ms) p q c nd = (envSofT L b).sof (made p ms) p q c nd
  rw [e1, tabOf_sof L (A 0) b hs hco, show tabOf.sof L (A 0) b = sofT L b ((tabSrc L).sure (rkT L)) from rfl,
    sofT_eq L b _ (reachB_closed hC hI b) hm hp hq (decide_eq_true (calleeOf_reach hco)) nd]

open Classical Comp in
/-- **DONEAGREE IS A THEOREM** (track L2; the leaf `hdone` of track L1's `loopEnvIs_of`): at any
views, the `%done` compile of a member at `envTab` with no ring and the gate's `sof` is the one at
the table's `envSofT`, given the gate's choice of `sof` (`hsof`, the field `FinRest.sofIs`).
`runLCS2_congr_sof` at `finOn_view` with the rings dropped (track L3), after `ringBlindDone` drops
the rings of the table's side. -/
theorem doneAgree {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb) :
    ∀ k ∈ sccL L b, ∀ vn vs : Noun → NeedOrd,
      memDoneMS2 (envView (envTab L COLE (A 0) sof).noRing (sccL L b) vn vs) (snP L) (infoT L k) =
        memDoneMS2 (envView (envSofT L b) (sccL L b) vn vs) (snP L) (infoT L k) := by
  intro k hk vn vs
  have H := finOn_view (COLE := COLE) (sof := sof) hC hI hT hd hsof hk vn vs b Option.none
  rw [ringBlindDone (envView (envSofT L b) (sccL L b) vn vs)]
  unfold memDoneMS2
  rw [runLCS2_congr_sof (S := CSet) (Map := TreapMap mugF)
    (env := envView (envTab L COLE (A 0) sof).noRing (sccL L b) vn vs)
    (env' := (envView (envSofT L b) (sccL L b) vn vs).noRing) (snP L) (snP L) _ H.1.noRing (SndOn.refl _ _)
    Option.none H.2.1]

open Comp in
/-- **The gate's loop at `rTab` has the table's configuration** (`CfgAgree`; cut out of
`loopEnvIs_of`, for `loop.fdata` too): `kids` and the order (`hkids`, `dfsOrder_congr`), the rings
(L3: `ringBlindDone`; the sweeps read none), the sweeps (`+run-shape` reads `need`, `sure`, `cod` at
the calls and traps of the members' nomms, `envView_tab_at`) and the `%done` compile (`doneAgree`,
from the gate's choice of `sof`, `hsof`). -/
theorem cfgAgree_rTab {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (kids : Noun → List Noun) (hkids : ∀ k ∈ sccL L b, kids k = kidsT L b k)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb) :
    CfgAgree (fun _ => True)
      (cfgRealSS2 (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) (cfgT L b (envSofT L b)) := by
  have hcl : ∀ x ∈ sccL L b, ∀ k ∈ kidsT L b x, k ∈ sccL L b := fun _ _ _ hk => mem_kidsT hk
  have hord : dfsOrder kids (sccL L b) = dfsOrder (kidsT L b) (sccL L b) := dfsOrder_congr _ _ _ hkids hcl
  have hsub : ∀ x ∈ dfsOrder kids (sccL L b), x ∈ sccL L b := fun x hx => dfsOrder_sub _ _ hcl x (hord ▸ hx)
  exact {
    scc := rfl
    order := hord
    none := rfl
    kids := fun x hx => hkids x (hsub x hx)
    msg := fun _ _ => rfl
    meet := rfl
    comp := fun k mode _ hk' => by
      have hk : k ∈ sccL L b := hk'.elim id (hsub k)
      funext vn vs
      cases mode with
      | done =>
        show (memDoneMS2 (envView (envTab L COLE (A 0) sof) (sccL L b) vn vs) (snP L) (infoT L k)).getD _ =
          (memDoneMS2 (envView (envSofT L b) (sccL L b) vn vs) (snP L) (infoT L k)).getD _
        rw [ringBlindDone]
        exact congrArg (fun o => Option.getD o _) (doneAgree hC hI hT hd hsof k hk vn vs)
      | may | must =>
        have hrun : Comp.runShape (S := CSet)
            (shapeEnvOf (xT L) (envView (envTab L COLE (A 0) sof) (sccL L b) vn vs)) Option.none (infoT L k).nm =
            Comp.runShape (shapeEnvOf (xT L) (envView (envSofT L b) (sccL L b) vn vs)) Option.none (infoT L k).nm :=
          Comp.runShape_congr (shapeEnvOf (xT L) (envView (envTab L COLE (A 0) sof) (sccL L b) vn vs))
            (shapeEnvOf (xT L) (envView (envSofT L b) (sccL L b) vn vs)) (fun _ => True) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ _
            (fun i hi => ⟨trivial, envView_tab_at hC hI hT hk vn vs (Or.inl ⟨i.2, hi⟩)⟩)
            (fun c hc => ⟨trivial, (envView_tab_at hC hI hT hk vn vs (Or.inr hc)).1⟩)
            Option.none fun _ h => by cases h
        simp only [cfgRealSS2, cfgRealS2, cfgT, rTab, compRealS2, sweepM, lazeReal, lazeRealG, hrun] }

open Comp in
/-- **`LoopEnvIs` (the field `loop.envIs`) at `rTab`** (track L1; track L2: from the gate's choice
of `sof`, DONEAGREE a theorem, `doneAgree`): the gate's loop on the SCC of `b` IS the table's
(`cfgAgree_rTab`, `compileSccIn_congr`), so its final state is the table's at the members
(`tabOf_agree`). -/
theorem loopEnvIs_of {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (kids : Noun → List Noun) (hkids : ∀ k ∈ sccL L b, kids k = kidsT L b k)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb) :
    LoopEnvIs (envTab L COLE (A 0) sof) (snP L) (rTab L COLE sof b) (xT L) (dfsOrder kids (sccL L b)) kids
      St.empty := by
  intro rk s hs b' hb'
  have hrun2 : compileSccIn (tabCfg L b (tabEnv L b)) (doneT L b) (rk.fuel St.empty) St.empty = some s := by
    rw [hd, tabCfg_eq, ← compileSccIn_congr (cfgAgree_rTab hC hI hT hd kids hkids hsof) false]
    exact hs
  exact tabOf_agree L (A 0) b hrun2 b' hb'

/-- **THE FIELD `loop.envIs` AT THE PILL'S `kids` IS A THEOREM** (the configuration `FinRest.loop`
asks it at): `loopEnvIs_of` with KIDS (`kidsL_kidsOf`), from the gate's choice of `sof` (`hsof`, the
field `FinRest.sofIs` of the same record) and the invariants of the code table. -/
theorem loopEnvIs_pill {L : LongB FinMap} {COLE CODE JETS NR CR : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb) :
    LoopEnvIs (envTab L COLE (A 0) sof) (snP L) (rTab L COLE sof b) (xT L)
      (dfsOrder (kidsL (kidsOf (FinMap.setNoun (sccSet L.code b)) (C CODE (C JETS (callsNoun L))) (A 0) (C NR CR)))
        (sccL L b))
      (kidsL (kidsOf (FinMap.setNoun (sccSet L.code b)) (C CODE (C JETS (callsNoun L))) (A 0) (C NR CR))) St.empty :=
  loopEnvIs_of hC hI hT hd _ (fun _ hk => kidsL_kidsOf L b CODE JETS (A 0) (C NR CR) hk) hsof

/-! ## VIEWS and PES: the table's state at a member is the gate's final pass (track L4) -/

section FinalFrame
variable {B N : Type} [DecidableEq B] [DecidableEq N]

/-- A compile appends one event, of its member and its mode. -/
theorem member_tr (c : Cfg B N) (top : B → N) (a : B) (mode : Mode) (keep : Bool) (st : St B N) :
    ∃ e : SkaModel.SccLoop.Ev B N, (member c top a mode keep st).2.tr = st.tr ++ [e] ∧ e.b = a ∧ e.mode = mode :=
  ⟨_, rfl, rfl, rfl⟩

/-- **A compile leaves the last `%done` event of a bell it does not compile in `%done`.** -/
theorem finEv_member_other (c : Cfg B N) (top : B → N) (a : B) (mode : Mode) (keep : Bool) (st : St B N) {b : B}
    (h : b ≠ a ∨ mode ≠ Mode.done) : finEv (member c top a mode keep st).2 b = finEv st b := by
  obtain ⟨e, he, heb, hem⟩ := member_tr c top a mode keep st
  unfold finEv
  rw [he, List.filter_append]
  have : ([e].filter fun e => e.b == b && e.mode == Mode.done) = [] := by
    rcases h with h | h
    · simp [heb, Ne.symm h]
    · simp [hem, h]
  rw [this, List.append_nil]

/-- The same over a list of compiles. -/
theorem finEv_foldl_member (c : Cfg B N) (top : B → N) (mode : Mode) (keep : Bool) {b : B} :
    ∀ (l : List B) (st : St B N), (b ∉ l ∨ mode ≠ Mode.done) →
      finEv (l.foldl (fun st k => (member c top k mode keep st).2) st) b = finEv st b
  | [], _, _ => rfl
  | a :: l, st, hb => by
    simp only [List.foldl_cons]
    refine (finEv_foldl_member c top mode keep l _ (hb.imp (fun h h' => h (List.mem_cons_of_mem _ h')) id)).trans
      (finEv_member_other c top a mode keep st (hb.imp (fun h e => h (e ▸ List.mem_cons_self ..)) id))

/-- **Compiles of other members leave `b`'s entry (`ml`) and the views and output of `b`'s compile
recorded** (`rd`; track L6: and `ml`). -/
theorem foldl_member_frame (c : Cfg B N) (top : B → N) (mode : Mode) (keep : Bool) {b : B} :
    ∀ (l : List B) (st : St B N), b ∉ l →
      (l.foldl (fun st k => (member c top k mode keep st).2) st).ml b = st.ml b ∧
        (l.foldl (fun st k => (member c top k mode keep st).2) st).rd b = st.rd b
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: l, st, hb => by
    have hab : b ≠ a := by rintro rfl; exact hb (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    have ih := foldl_member_frame c top mode keep l (member c top a mode keep st).2
      (fun h => hb (List.mem_cons_of_mem _ h))
    exact ⟨ih.1.trans (member_ml_ne c top a mode keep st hab).1, ih.2.trans (member_ml_ne c top a mode keep st hab).2.2⟩

/-- **The sweeps add no `%done` event.** -/
theorem finEv_sweep (c : Cfg B N) (top : B → N) : ∀ (l : List B) (st : St B N), (∀ k, finEv st k = none) →
    ∀ k, finEv (l.foldl (sweepStep c top) st) k = none
  | [], _, h => h
  | a :: l, st, h => finEv_sweep c top l _ fun k => by
      unfold sweepStep
      split
      · exact (finEv_member_other c top a Mode.must _ st (Or.inr (by decide))).trans (h k)
      · exact h k

theorem finEv_loop (c : Cfg B N) (top : B → N) : ∀ (n : Nat) (st : St B N) {sw : St B N},
    (∀ k, finEv st k = none) → loop c top n st = some sw → ∀ k, finEv sw k = none
  | 0, _, _, _, h => by cases h
  | n + 1, st, sw, h0, h => by
    have hs := finEv_sweep c top c.order st h0
    simp only [loop] at h
    split at h
    · refine finEv_loop c top n _ ?_ h
      exact hs
    · cases h; exact hs

theorem finEv_sweepsOf (c : Cfg B N) {n : Nat} {st0 sw : St B N} (h0 : ∀ k, finEv st0 k = none)
    (h : sweepsOf c n st0 = some sw) : ∀ k, finEv sw k = none := by
  unfold sweepsOf at h
  refine finEv_loop c _ n _ ?_ h
  exact fun k => (finEv_foldl_member c (fun _ => c.none) Mode.may false c.order st0
    (Or.inr (by decide))).trans (h0 k)

/-- **Where a bell has a last `%done` event** (track L4; track L5: the event's compile): its entry is
that event's need `np`, which is `need-new` where there was no entry before and the join `msg` of
`need-new` with the entry `prev` where there was one (track L6); `rd` records the views of the state
`s'` the compile ran on, a state with the entry invariant `inv`, and the event's `need-new` is that
compile's. -/
def EvNeed (c : Cfg B N) (inv : B → N → Prop) (st : St B N) : Prop := ∀ k e, finEv st k = some e →
  st.ml k = some e.np ∧ e.np = e.prev.elim e.nn (c.msg k e.nn) ∧
    ∃ s', EntInv inv s' ∧ st.rd k = some (viewN (fun _ => c.none) s', viewS c s',
        c.comp k Mode.done (viewN (fun _ => c.none) s') (viewS c s')) ∧
      e.nn = (c.comp k Mode.done (viewN (fun _ => c.none) s') (viewS c s')).nn

theorem evNeed_member (c : Cfg B N) (inv : B → N → Prop) (a : B) (keep : Bool) (st : St B N)
    (hI : EntInv inv st) (h : EvNeed c inv st) : EvNeed c inv (member c (fun _ => c.none) a Mode.done keep st).2 := by
  intro k e hk
  by_cases hka : k = a
  · subst hka
    unfold finEv member at hk
    unfold member
    split at hk <;> rename_i heq <;> simp [heq] at hk ⊢ <;> subst hk <;> simp <;>
      exact ⟨st, hI, ⟨rfl, rfl, rfl⟩, rfl⟩
  · rw [finEv_member_other c _ a Mode.done keep st (Or.inl hka)] at hk
    obtain ⟨h1, h2, h3⟩ := h k e hk
    have hf := member_ml_ne c (fun _ => c.none) a Mode.done keep st hka
    rw [hf.1, hf.2.2]
    exact ⟨h1, h2, h3⟩

theorem evNeed_foldl (c : Cfg B N) {inv : B → N → Prop} (hK : EntKeep c inv) (keep : Bool) :
    ∀ (l : List B) (st : St B N), EntInv inv st → EvNeed c inv st →
      EvNeed c inv (l.foldl (fun st b => (member c (fun _ => c.none) b Mode.done keep st).2) st)
  | [], _, _, h => h
  | a :: l, st, hI, h =>
    evNeed_foldl c hK keep l _ (hK.member _ a Mode.done keep hI) (evNeed_member c inv a keep st hI h)

/-- **A `%done` pass over a list leaves a `%done` event at each of its members.** -/
theorem finEv_foldl_mem (c : Cfg B N) (top : B → N) (keep : Bool) {b : B} :
    ∀ (l : List B) (st : St B N), b ∈ l →
      (finEv (l.foldl (fun st k => (member c top k Mode.done keep st).2) st) b).isSome
  | [], _, h => by cases h
  | a :: l, st, hb => by
    simp only [List.foldl_cons]
    by_cases hl : b ∈ l
    · exact finEv_foldl_mem c top keep l _ hl
    · have hba : b = a := by simpa [hl] using hb
      subst hba
      rw [finEv_foldl_member c top Mode.done keep l _ (Or.inl hl)]
      obtain ⟨e, he, heb, hem⟩ := member_tr c top b Mode.done keep st
      unfold finEv
      rw [he, List.filter_append]
      simp [heb, hem]

/-- **`EvNeed` of the loop's final state**, at an entry invariant the configuration keeps, and a
`%done` event at every member: the sweeps make no `%done` event, the final pass makes one per member. -/
theorem evNeed_compileSccIn (c : Cfg B N) {inv : B → N → Prop} (hK : EntKeep c inv) (done : Bool) (n : Nat)
    {x : St B N} (h : compileSccIn c done n St.empty = some x) :
    EvNeed c inv x ∧ ∀ b ∈ c.scc, (finEv x b).isSome := by
  have h0 : ∀ k, finEv (St.empty : St B N) k = none := fun k => rfl
  have hI0 : EntInv inv (St.empty : St B N) := fun _ _ hp => by simp [St.empty] at hp
  cases done with
  | true =>
    simp only [compileSccIn, if_true, Option.some.injEq] at h
    subst h
    exact ⟨evNeed_foldl c hK false c.scc _ hI0 (fun k e hk => by rw [h0 k] at hk; cases hk),
      fun b hb => finEv_foldl_mem c _ false c.scc _ hb⟩
  | false =>
    rw [compileSccIn_sweeps, Option.map_eq_some_iff] at h
    obtain ⟨sw, hsw, rfl⟩ := h
    have hn := finEv_sweepsOf c h0 hsw
    have hIs : EntInv inv sw := by
      unfold sweepsOf at hsw
      exact hK.loop _ n (fun _ _ hp => by simp at hp) hsw
    exact ⟨evNeed_foldl c hK true c.scc sw hIs (fun k e hk => by rw [hn k] at hk; cases hk),
      fun b hb => finEv_foldl_mem c _ true c.scc _ hb⟩

/-- **The pessimized need of a member's `%done` compile** (`finPes`, read off its event): none
without an entry, else the join `msg` of `need-new` with the entry, where it is not `need-new`. -/
theorem finPes_member (c : Cfg B N) (top : B → N) (b : B) (keep : Bool) (st : St B N) :
    finPes (member c top b Mode.done keep st).2 b = (st.ml b).bind fun p =>
      if c.msg b (c.comp b Mode.done (viewN top st) (viewS c st)).nn p !=
        (c.comp b Mode.done (viewN top st) (viewS c st)).nn
      then some (c.msg b (c.comp b Mode.done (viewN top st) (viewS c st)).nn p) else none := by
  unfold finPes finEv member
  split <;> rename_i heq <;> simp [heq]

end FinalFrame

open Comp in
/-- **The table's state at a member `b'` of the SCC of `b` is the gate's final pass at `rTab`**
(track L4): the table's sweeps are the gate's (`sweepsOf_congr` at `cfgAgree_rTab`), so the table's
state is the final pass on `cfgT` from the gate's `sw` (`tabOf_run`, `tabAt_scc`); over the members
`pre` before `b'` its steps are the gate's (`member_congr` at `%done`). -/
theorem tabSt_gate {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (kids : Noun → List Noun) (hkids : ∀ k ∈ sccL L b, kids k = kidsT L b k)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb)
    {n : Nat} {sw : St Noun NeedOrd} {pre post : List Noun} {b' : Bell}
    (hsw : sweepsOf (cfgRealSS2 (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) n St.empty
      = some sw)
    (hsplit : sccL L b = pre ++ b'.toNoun :: post) :
    tabSt L b' = some (post.foldl
      (fun st k => (member (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) k Mode.done true st).2)
      (member (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) b'.toNoun Mode.done true
        (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw)).2) := by
  have hA := cfgAgree_rTab hC hI hT hd kids hkids hsof
  have hk : b'.toNoun ∈ sccL L b := by rw [hsplit]; simp
  have hswT : sweepsOf (cfgT L b (envSofT L b)) n St.empty = some sw := by
    rw [← sweepsOf_congr hA trivial trivial]; exact hsw
  have hrun : compileSccIn (tabCfg L b (tabEnv L b)) (doneT L b) n St.empty =
      some (final (cfgT L b (envSofT L b)) true sw) := by
    rw [hd, tabCfg_eq, compileSccIn_sweeps, hswT]; rfl
  rw [tabAt_scc L (mem_sccL.1 hk), tabOf_run L b hrun]
  have hpre : ∀ y, ∀ a ∈ pre, doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids y a =
      (member (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) a Mode.done true y).2 := by
    intro y a ha
    have ha' : a ∈ sccL L b := by rw [hsplit]; exact List.mem_append_left _ ha
    exact congrArg Prod.snd (member_congr _ _ (fun _ => NeedOrd.none) a Mode.done true y hA.none
      (hA.msg a (Or.inl ha')) hA.meet (hA.comp a Mode.done trivial (Or.inl ha')))
  show some ((sccL L b).foldl
    (fun st k => (member (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) k Mode.done true st).2) sw) = _
  conv => lhs; rw [hsplit]
  rw [List.foldl_append, List.foldl_cons, foldl_congr_mem _ _ pre sw hpre]

/-- The list `~(tap in scc)` has no repeat. -/
theorem sccL_nodup (L : LongB FinMap) (b : Bell) : (sccL L b).Nodup := by
  unfold sccL
  exact (List.pairwise_map.mp (tapList_set_pairwise (FinMap.isSet_setNoun _))).imp fun {x y} hxy e => by
    subst e; exact TapBefore.asymm hxy hxy

open Comp in
/-- **VIEWS** (track L4; the leaf `hV` of L3's `fdata_finT_of`): the table's environment of the
`%done` compile of a member `b'` is the view environment of the gate's final pass at the state
before `b'`.  The table's state at `b'` is the gate's pass (`tabSt_gate`), `member` records at `b'`
the views of that state (`member_rd`) and the later members leave it (`foldl_member_frame`; the
SCC list has no repeat, `sccL_nodup`); `envSofT` and `sccL` are those of `b` (`tabSrc_scc`). -/
theorem envFinT_gate {L : LongB FinMap} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (kids : Noun → List Noun) (hkids : ∀ k ∈ sccL L b, kids k = kidsT L b k)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb)
    {n : Nat} {sw : St Noun NeedOrd} {pre post : List Noun} {b' : Bell}
    (hsw : sweepsOf (cfgRealSS2 (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) n St.empty
      = some sw)
    (hsplit : sccL L b = pre ++ b'.toNoun :: post) :
    envFinT L b' = some (envView (envSofT L b) (sccL L b)
      (viewN (fun _ => NeedOrd.none)
        (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw))
      (viewS (cfgRealS2 (rTab L COLE sof b) (snP L) (dfsOrder kids (sccL L b)) kids)
        (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw))) := by
  have hk : b'.toNoun ∈ sccL L b := by rw [hsplit]; simp
  obtain ⟨-, -, -, -, hs, he⟩ := tabSrc_scc L (mem_sccL.1 hk)
  have hnd := sccL_nodup L b
  rw [hsplit] at hnd
  have hpost : b'.toNoun ∉ post := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  unfold envFinT
  rw [hs, he]
  show ((tabSt L b').bind fun x => (x.rd b'.toNoun).map fun r => (r.1, r.2.1)).map _ = _
  rw [tabSt_gate hC hI hT hd kids hkids hsof hsw hsplit, Option.bind_some,
    (foldl_member_frame (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) Mode.done true post _ hpost).2, member_rd,
    upd_same]
  rfl

open Comp in
/-- **PES** (track L4; the leaf `hP` of L3's `fdata_finT_of`): the finish `pes` of the gate's
`%done` compile of a member (`FinAt`) is the table's pessimized need there, where `+sure-of` of the
run's root answers (`hsur`; with it the gate's compile `memDoneMS2` answers `need-new`, which is the
table's compile at the same views, `cfgAgree_rTab`).  The table's state at the member is the gate's
pass (`tabSt_gate`); its event is that of the member's step (`foldl_member_frame`), whose `finPes`
is `pesOf` of the entry before it (`finPes_member`). -/
theorem tabPes_gate {L : LongB FinMap} {COLE h : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hd : doneT L b = false)
    (kids : Noun → List Noun) (hkids : ∀ k ∈ sccL L b, kids k = kidsT L b k)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb)
    {n : Nat} {sw : St Noun NeedOrd} {pre post : List Noun} {cape : Cape} {DATA FOL : Noun} {nm : Nomm}
    {ord : NeedOrd} {pes : Option NeedOrd}
    (hsw : sweepsOf (cfgRealSS2 (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) n St.empty
      = some sw)
    (hsplit : sccL L b = pre ++ C (C cape.toNoun DATA) FOL :: post)
    (hat : FinAt { rTab L COLE sof b with laze := lazeReal (xT L) } (snP L) (dfsOrder kids (sccL L b)) kids
      (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw)
      (C (C cape.toNoun DATA) FOL) cape DATA nm ord pes)
    (hsur : ∀ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
      runLCS2 (S := CSet) (Map := TreapMap mugF)
        (envDoneS2 { rTab L COLE sof b with laze := lazeReal (xT L) } (snP L) (dfsOrder kids (sccL L b)) kids
          (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw))
        (snP L) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur) :
    pes = tabOf.pes L h ⟨Sock.mk cape DATA, FOL⟩ := by
  obtain ⟨fuel, nex, g1, nedF, g2, hinfo, hrun, hcol, hnoar, hpes⟩ := hat
  obtain ⟨sur, hs⟩ := hsur nex g1 hrun
  have hA := cfgAgree_rTab hC hI hT hd kids hkids hsof
  have hsplit' : sccL L b = pre ++ (⟨Sock.mk cape DATA, FOL⟩ : Bell).toNoun :: post := hsplit
  have hk : C (C cape.toNoun DATA) FOL ∈ sccL L b := by rw [hsplit]; simp
  have hnd := sccL_nodup L b
  rw [hsplit] at hnd
  have hpost : C (C cape.toNoun DATA) FOL ∉ post := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  -- the compile of the member at the views of the state: the gate's, which answers `need-new`
  have hmd := memDoneMS2_eqP _ (snP L) nm cape DATA fuel nex g1 hrun (runLCS2_done_args hrun) ord hcol nedF g2
    hnoar sur hs
  rw [← hinfo] at hmd
  have hcomp : (cfgT L b (envSofT L b)).comp (C (C cape.toNoun DATA) FOL) Mode.done
      (viewN (fun _ => NeedOrd.none)
        (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw))
      (viewS (cfgT L b (envSofT L b))
        (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw)) =
      ⟨needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1, sur⟩ := by
    rw [← hA.comp _ Mode.done trivial (Or.inl hk)]
    exact compRealS2_done _ _ _ _ _ _ hmd
  have hmsg : ∀ a p, (cfgT L b (envSofT L b)).msg (C (C cape.toNoun DATA) FOL) a p = msgOrdKept a p cape := by
    intro a p
    show msgOrdKept a p (infoT L (C (C cape.toNoun DATA) FOL)).cape = _
    have : infoT L (C (C cape.toNoun DATA) FOL) = ⟨nm, cape, DATA, fuel⟩ := hinfo
    rw [this]
  show pes = (tabSt L ⟨Sock.mk cape DATA, FOL⟩).bind fun x => SccLoop.finPes x (C (C cape.toNoun DATA) FOL)
  rw [tabSt_gate hC hI hT hd kids hkids hsof hsw hsplit', Option.bind_some]
  show pes = SccLoop.finPes _ (C (C cape.toNoun DATA) FOL)
  unfold SccLoop.finPes
  rw [finEv_foldl_member (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) Mode.done true post _ (Or.inl hpost)]
  have e := finPes_member (cfgT L b (envSofT L b)) (fun _ => NeedOrd.none) (C (C cape.toNoun DATA) FOL) true
    (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw)
  unfold SccLoop.finPes at e
  erw [e]
  rw [hcomp]
  simp only [hmsg]
  rw [hpes]
  cases (pre.foldl (doneStep (rTab L COLE sof b) (xT L) (snP L) (dfsOrder kids (sccL L b)) kids) sw).ml
    (C (C cape.toNoun DATA) FOL) with
  | none => rfl
  | some p =>
    simp only [pesOf, Option.bind_some]
    by_cases hq : msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) p cape =
      needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1
    · simp [hq]
    · simp [hq]

/-! ## `loop.fdata` at `F := finT`, from VIEWS and PES (track L3) -/

open Classical Comp in
/-- **THE FIELD `loop.fdata` AT `F := finT`** (track L3, on the field restated with `Comp.FinOn`; track
L4: the leaves VIEWS and PES are theorems, `envFinT_gate`, `tabPes_gate`): at a member `b'` that the
gate's final pass compiles on the state `pre.foldl doneStep sw` (after the sweeps `sw`), `finT`
admits the table's environment `env' := { e with ring := .. }` (`envFinT L b' = some e`), and `env'`
agrees with the gate's where the final pass reads it.
* the agreement: `finOn_view` at the views of that state, since `e` IS the table's view environment
  at those views (`envFinT_gate`, from `hkids`: the gate's `kids` are the table's);
* `inlP`: the member's nomm of `infoT` is `+inlined`'s (`inlSt_some`, `inlSt_inlOf`, `jets-hot = ~`);
* `ord = ordT`: the run at the gate's environment is the run at `env'` (`runLCS2_congr_sof`), whose
  `NextL` is that of the run at `e` with no ring (`runLCS2_noRing_nex`, `tabEnv_ring`);
* `pes`: `tabPes_gate`, where `+sure-of` of the `%done` run's root answers at the states of the final
  pass (`hsur`, TOTALITY; `doneRun_sureOf` at the pill's context, `fdata_finT_pill`). -/
theorem fdata_finT_of {st : PSt} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    {kids : Noun → List Noun} (hcole : coleP st.jets = COLE) (hh : st.hot = A 0)
    (hC : CodeClosed st.long.code) (hI : InfoCalls st.long.code) (hT : TrapCalls st.long.code)
    (hd : doneT st.long b = false)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb)
    (hkids : ∀ k ∈ sccL st.long b, kids k = kidsT st.long b k)
    (hsur : ∀ s, FinalSt (cfgRealSS2 (rTab st.long COLE sof b) (xT st.long) (snP st.long) (dfsOrder kids (sccL st.long b))
        kids) St.empty s →
      ∀ (m : Bell) (nm : Nomm), m.toNoun ∈ sccL st.long b → inlOf st.long (fun _ => false) m = some nm →
      ∀ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
        runLCS2 (S := CSet) (Map := TreapMap mugF)
          (envDoneS2 { rTab st.long COLE sof b with laze := lazeReal (xT st.long) } (snP st.long)
            (dfsOrder kids (sccL st.long b)) kids s) (snP st.long) Option.none nm CGoalL.done [] (GenSf.ofGen gen0)
          = some (nex, g1) →
        ∀ cape, ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur) :
    FDataOK finT st (rTab st.long COLE sof b) (xT st.long) (dfsOrder kids (sccL st.long b)) kids St.empty := by
  intro n sw pre post cape DATA FOL nm ord pes hsw hsplit hat
  obtain ⟨fuel, nex, g1, nedF, g2, hinfo, hrun, hcol, hnoar, hpesE⟩ := hat
  have hsplit' : sccL st.long b = pre ++ (⟨Sock.mk cape DATA, FOL⟩ : Bell).toNoun :: post := hsplit
  have hk : (⟨Sock.mk cape DATA, FOL⟩ : Bell).toNoun ∈ sccL st.long b := by rw [hsplit']; simp
  obtain ⟨e0, he0⟩ := (mem_sccL.1 hk).1
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI ⟨e0, he0⟩
  have hio := inlSt_inlOf hC ⟨e0, he0⟩ hnm0
  have hinf : infoT st.long (⟨Sock.mk cape DATA, FOL⟩ : Bell).toNoun = ⟨nm0, cape, DATA, 0⟩ := by
    unfold infoT
    rw [bellN_toNoun]
    simp only [hio]
    rfl
  have hnm : nm = nm0 := congrArg MemInfo.nm (hinfo.symm.trans hinf)
  subst hnm
  have he := envFinT_gate hC hI hT hd kids hkids hsof hsw hsplit'
  have hpes := tabPes_gate (h := st.hot) hC hI hT hd kids hkids hsof hsw hsplit
    ⟨fuel, nex, g1, nedF, g2, hinfo, hrun, hcol, hnoar, hpesE⟩
    fun nex' g1' hr => hsur _ ⟨n, sw, pre, _ :: post, hsw, hsplit, rfl⟩ _ nm hk hio nex' g1' hr cape
  subst hcole
  have H : FinOn (envDoneS2 { rTab st.long (coleP st.jets) sof b with laze := lazeReal (xT st.long) } (snP st.long)
      (dfsOrder kids (sccL st.long b)) kids (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long)
        (snP st.long) (dfsOrder kids (sccL st.long b)) kids) sw))
      { envView (envSofT st.long b) (sccL st.long b)
        (viewN (fun _ => NeedOrd.none) (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long)
          (snP st.long) (dfsOrder kids (sccL st.long b)) kids) sw))
        (viewS (cfgRealS2 (rTab st.long (coleP st.jets) sof b) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
          (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long) (snP st.long)
            (dfsOrder kids (sccL st.long b)) kids) sw)) with ring := ringOf (coleP st.jets) }
      nm ⟨Sock.mk cape DATA, FOL⟩ pes := by
    have := finOn_view (COLE := coleP st.jets) (sof := sof) hC hI hT hd hsof hk
      (viewN (fun _ => NeedOrd.none) (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long)
        (snP st.long) (dfsOrder kids (sccL st.long b)) kids) sw))
      (viewS (cfgRealS2 (rTab st.long (coleP st.jets) sof b) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
        (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long) (snP st.long)
          (dfsOrder kids (sccL st.long b)) kids) sw)) ⟨Sock.mk cape DATA, FOL⟩ pes
    rw [hinf] at this
    exact this
  refine ⟨⟨_, ⟨_, he, rfl, ?_, ?_, hpes⟩, H⟩, by simp [realOf, tget_fin, he0]⟩
  · show inlOf st.long (hotP st.jets st.hot) ⟨Sock.mk cape DATA, FOL⟩ = some nm
    rw [hh, hotP_empty]
    exact hio
  · rw [runLCS2_congr_sof (S := CSet) (Map := TreapMap mugF) (snP st.long) (snP st.long) nm H.1 (SndOn.refl _ _)
      Option.none H.2.1] at hrun
    obtain ⟨g0, hg0⟩ := runLCS2_noRing_nex _ _ nm hrun
    have hnr : ({ envView (envSofT st.long b) (sccL st.long b)
        (viewN (fun _ => NeedOrd.none) (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long)
          (snP st.long) (dfsOrder kids (sccL st.long b)) kids) sw))
        (viewS (cfgRealS2 (rTab st.long (coleP st.jets) sof b) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
          (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long) (snP st.long)
            (dfsOrder kids (sccL st.long b)) kids) sw)) with ring := ringOf (coleP st.jets) } : CallEnv).noRing =
        envView (envSofT st.long b) (sccL st.long b)
        (viewN (fun _ => NeedOrd.none) (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long)
          (snP st.long) (dfsOrder kids (sccL st.long b)) kids) sw))
        (viewS (cfgRealS2 (rTab st.long (coleP st.jets) sof b) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
          (pre.foldl (doneStep (rTab st.long (coleP st.jets) sof b) (xT st.long) (snP st.long)
            (dfsOrder kids (sccL st.long b)) kids) sw)) := by
      have key : ∀ (E : CallEnv) (R : Bell → Option Noun), E.ring = (fun _ => Option.none) →
          ({ E with ring := R } : CallEnv).noRing = E := by
        intro E R hE
        cases E
        simp only at hE
        subst hE
        rfl
      exact key _ _ (tabEnv_ring st.long b)
    rw [hnr] at hg0
    show ord = (((envFinT st.long _).bind fun envb =>
      (inlOf st.long (fun _ => false) ⟨Sock.mk cape DATA, FOL⟩).bind fun nm =>
        (Comp.runLCS2 (S := CSet) (Map := TreapMap mugF) envb (snP st.long) Option.none nm Comp.CGoalL.done []
          (Comp.GenSf.ofGen Comp.gen0)).bind fun r => Comp.shapeColT r.1.laz cape).getD NeedOrd.none)
    rw [he, Option.bind_some, hio, Option.bind_some, hg0, Option.bind_some, hcol]
    rfl

/-! ## The `%done` run of a member of the table's SCC has its context (track L8) -/

/-- The data of the loop of the table on the SCC of `b` (`cfgT` is `cfgRealSS2` of it). -/
noncomputable abbrev rT (L : LongB FinMap) (b : Bell) : RealCfg := ⟨sccL L b, infoT L, envSofT L b, lazeReal (xT L)⟩

open Classical in
/-- **A member of the table's SCC is a non-void key whose `MemInfo` is the nomm of `+inlined`.** -/
theorem tabMem_tie {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code)) {b : Bell} {k : Noun}
    (hk : k ∈ sccL L b) : ∃ (m : Bell) (nm : Nomm) (cape : Cape) (data fol : Noun), m.toNoun = k ∧
      m = ⟨Sock.mk cape data, fol⟩ ∧ (∃ e, FinMap.get L.code m = some e) ∧ Compiler.inlSt L.code k = some nm ∧
      infoT L k = ⟨nm, cape, data, 0⟩ := by
  obtain ⟨m, rfl⟩ := sccL_bell hk
  have hmk : ∃ e, FinMap.get L.code m = some e := (mem_sccL.1 hk).1
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI hmk
  have hv := less_of_codeOf hana (codeOf_key hFL hmk).choose_spec
  have hinl := inlSt_inlOf hC hmk hnm0
  obtain ⟨less, fol⟩ := m
  cases less with
  | void => exact absurd rfl hv
  | mk cape data =>
    refine ⟨_, nm0, cape, data, fol, rfl, rfl, hmk, hnm0, ?_⟩
    unfold infoT
    rw [bellN_toNoun]
    simp only []
    rw [hinl]
    rfl

open Comp in
/-- **The needs of `envSofT` are the table's below `b`**, so in the author's normal form. -/
theorem envSofT_alloc (L : LongB FinMap) (b : Bell) :
    ∀ d n, (envSofT L b).need d = some n → OrdAlloc n := by
  intro d n hd
  have hd' : (if (tabSrc L).below b d then tabOf.need L (A 0) d else Option.none) = some n := hd
  split at hd'
  · exact tabOf_need_inv entKeep_alloc L (A 0) d n hd'
  · cases hd'

open Classical Comp in
/-- **A callee or trap of a member that is not a member has a need in `envSofT`** (it is below `b`,
`below_of_member`, where `envSofT` is the table, `tabNeed_inl`): `CalleeNeedTotal`. -/
theorem envSofT_needTotal {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code)) (b : Bell) :
    CalleeNeedTotal (envSofT L b) (rT L b) := by
  intro k hk d hd hm
  obtain ⟨m, nm, cape, data, fol, rfl, -, hmk, hnm, hinfo⟩ := tabMem_tie hC hI hFL hana hk
  have hd' : (∃ key, (d, key) ∈ Comp.callInfos (infoT L m.toNoun).nm) ∨ d ∈ Comp.trapBells (infoT L m.toNoun).nm :=
    hd.imp (callBells_infos _ d) id
  have hbel := below_of_member hC hI hT hk hd' hm
  show ∃ nb, (if (tabSrc L).below b d then tabOf.need L (A 0) d else Option.none) = some nb
  rw [if_pos hbel]
  rw [hinfo] at hd'
  exact tabNeed_inl hC hI hT hmk hnm d hd'

open Classical Comp in
/-- **The `%done` run of a member of the table's SCC has its context** (`RunPre`, `SoftCases`) at the
view environment of every state whose entries are in the author's normal form: `doneRun_pre` at
`rT L b` (`CodeAna`, `envOf_from`, the table's needs below `b`, `NoAx0` of the nomm of `+inlined`,
the code entries and table needs of its callees). -/
theorem tabMem_pre {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {b : Bell} {k : Noun} (hk : k ∈ sccL L b)
    (order : List Noun) (kids : Noun → List Noun) {s : St Noun NeedOrd} (hs : EntInv (fun _ p => OrdAlloc p) s) :
    RunPre (envDoneS2 (rT L b) (snP L) order kids s) (snP L) true Option.none (infoT L k).nm ∧
      SoftCases (envDoneS2 (rT L b) (snP L) order kids s) (infoT L k).nm := by
  obtain ⟨m, nm, cape, data, fol, rfl, -, hmk, hnm, hinfo⟩ := tabMem_tie hC hI hFL hana hk
  have hbase := envOf_from (codeNoun flagsOf L.code) (A 0) (fun _ => Option.none) (fun _ => NeedOrd.none)
    (fun _ _ _ _ _ => false)
  have hN : ∀ c, c ∈ callBells (infoT L m.toNoun).nm ∨ c ∈ trapBells (infoT L m.toNoun).nm →
      c.toNoun ∉ sccL L b → ∃ nb, (envSofT L b).need c = some nb := envSofT_needTotal hC hI hT hFL hana b m.toNoun hk
  rw [hinfo] at hN ⊢
  exact doneRun_pre (r := rT L b) hana ⟨hbase.cod, hbase.pure, hbase.ring⟩ (envSofT_alloc L b) hs
    (Compiler.inlSt_noAx0 hax hnm) (codeOf_inl_tab hC hI hT hFL hmk hnm) hN

open Comp in
/-- **`+sure-of` of the `%done` run's root answers** (track L4; the premise `hsur` of `fdata_finT_of`,
TOTALITY): the run returns with `Post` (`runLCS2_ret`), whose `NOK` has no look at `0` in the root's
`lok` (`SOK`, `LokOK`), so `+sure-of` answers at every cape (`sureOf_some`).  Track L8: at every
environment where the run has its context (`RunPre`, `SoftCases`), as `doneRun_col`; until then at
`envDoneS2` from the premises of `doneRun_pre`, which its callers now apply. -/
theorem doneRun_sureOf {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm) {nex : NextL CSet}
    {g1 : GenSf (TreapMap mugF)}
    (hrun : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)
      = some (nex, g1)) (cape : Cape) :
    ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur := by
  obtain ⟨nex', g1', e, π', -, -, hnok, -⟩ := runLCS2_ret (S := CSet) (Map := TreapMap mugF) _ _ nm Option.none
    hpre hT (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial
    (softHeads_ofGen gen0)
  rw [hrun] at e
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  have hl := hnok.laz
  obtain ⟨⟨sr, fk, bd⟩, th⟩ := nex
  unfold LOK LWf at hl
  exact sureOf_some cape sr.lok hl.1.1 _

open Comp in
/-- **THE FIELD `loop.fdata` AT `F := finT` IS A THEOREM** (track L4) wherever `FinRest` is asked:
at a `PGood6` state with `jets-hot = ~`, the `COLE` of its `call.cole`, a test `sof` with the gate's
choice (`FinRest.sofIs`), every bell whose SCC goes through the loop and the pill's `kids` of every
rest.  `fdata_finT_of` with KIDS (`kidsL_kidsOf`) and its premise `hsur` by `doneRun_sureOf`, whose
context facts are those `nestOwn_tab` reads (`CodeAna`, `envOf_from`, `envTab_need_alloc`,
`entInv_finalSt`, `NoAx0` of the nomms of `+inlined`, the code entries and table needs of their
callees and traps). -/
theorem fdata_finT_pill {st : PSt} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hg6 : PGood6 OptTotal st) (hh : st.hot = A 0) (h190 : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb)
    (b : Bell) (hd : doneT st.long b = false) (NR CR : Noun) :
    FDataOK finT st (rTab st.long COLE sof b) (xT st.long)
      (dfsOrder (kidsL (kidsOf (FinMap.setNoun (sccSet st.long.code b))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) (A 0) (C NR CR))) (sccL st.long b))
      (kidsL (kidsOf (FinMap.setNoun (sccSet st.long.code b))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) (A 0) (C NR CR))) St.empty := by
  have hg5 := hg6.good5
  have hC := hg5.good4.good3.good2.closed
  have hI := hg5.good4.info
  have hT : TrapCalls st.long.code := trapCalls_of_sites hg5.good4.sites
  obtain ⟨lib, hib⟩ := hg5.invB
  have hax := invB_noAx0 hib
  have hFL := flagsLoob_good st hg6
  refine fdata_finT_of (coleP_of_good hg6 h190) hh hC hI hT hd hsof
    (fun k hk => kidsL_kidsOf st.long b _ st.jets (A 0) (C NR CR) hk) ?_
  intro s hs m nm hm hinl nex g1 hrun cape
  obtain ⟨e, he⟩ := (mem_sccL.1 hm).1
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI ⟨e, he⟩
  obtain rfl : nm0 = nm := Option.some.inj ((inlSt_inlOf hC ⟨e, he⟩ hnm0).symm.trans hinl)
  obtain ⟨hpre, hTc⟩ := doneRun_pre (r := { rTab st.long COLE sof b with laze := lazeReal (xT st.long) })
    (order := dfsOrder (kidsL (kidsOf (FinMap.setNoun (sccSet st.long.code b))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) (A 0) (C NR CR))) (sccL st.long b))
    (kids := kidsL (kidsOf (FinMap.setNoun (sccSet st.long.code b))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) (A 0) (C NR CR)))
    (codeAna_of_good hg5) (envOf_from _ _ _ _ _) (envTab_need_alloc _ _ _ _)
    (entInv_finalSt (entKeep_alloc _ _ _ _) hs) (Compiler.inlSt_noAx0 hax hnm0)
    (codeOf_inl_tab hC hI hT hFL ⟨e, he⟩ hnm0)
    (fun c hc _ => tabNeed_inl (h := A 0) hC hI hT ⟨e, he⟩ hnm0 c (hc.imp (callBells_infos _ c) id))
  exact doneRun_sureOf hpre hTc hrun cape

/-! ## `callee` at `T := tabOf` (track L4) -/

/-- **At a pessimized bell the table's need is the pessimized need** (`EvNeed` of the loop's final
state: the final pass writes `need-pessimized` into the entry it records in the event). -/
theorem tabNeed_of_pes (L : LongB FinMap) (h : Noun) {c : Bell} {np : NeedOrd} (hp : tabOf.pes L h c = some np) :
    tabOf.need L h c = some np := by
  have hp' : ((tabAt (tabSrc L) (rkT L) c).bind fun x => SccLoop.finPes x c.toNoun) = some np := hp
  show ((tabAt (tabSrc L) (rkT L) c).bind fun x => x.ml c.toNoun) = some np
  obtain ⟨x, hx, hf⟩ := Option.bind_eq_some_iff.1 hp'
  rw [hx, Option.bind_some]
  unfold SccLoop.finPes at hf
  obtain ⟨e, he, hf⟩ := Option.bind_eq_some_iff.1 hf
  rw [tabAt_eq (tabSrc L) (tabSrc_rk L) c] at hx
  have hnp : e.np = np := by
    split at hf
    · exact Option.some.inj hf
    · cases hf
  rw [← hnp]
  exact ((evNeed_compileSccIn _ (inv := fun _ _ => True) ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    _ _ hx).1 _ e he).1

/-- `+optimize`'s loop keeps the need (every pass changes the blocks only, `withBlocks`). -/
theorem optLoop_need (fuel : Nat) (P : Opt.Passes (TreapMap mugF)) :
    ∀ (n : Nat) (s s' : Straight (TreapMap mugF)), Opt.optLoop fuel P n s = some s' → s'.need = s.need
  | 0, _, _, h => by cases h
  | n + 1, s, s', h => by
    unfold Opt.optLoop at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    have hr2 : r.2.need = s.need := by
      unfold Opt.optimizeOnce at hr
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hr
      rfl
    split at h
    · exact (optLoop_need fuel P n _ _ h).trans hr2
    · cases h; exact hr2

/-- **The pill's `+optimize` keeps the need** on the class `OptTotal` (where it is the model's,
`optimizeP_ref`). -/
theorem optimizeP_need {s : Straight (TreapMap mugF)} (h : OptTotal s) : (optimizeP s).need = s.need := by
  obtain ⟨fuel, sfuel, e⟩ := optimizeP_ref h
  unfold Opt.optimizeF at e
  obtain ⟨s', h1, h2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨bl, -, h3⟩ := Option.map_eq_some_iff.1 h2
  rw [← h3]
  show s'.need = s.need
  exact optLoop_need _ _ _ _ _ h1

/-! ## NEEDNEW (track L5): the reference's need where the final pass does not pessimize -/

open Classical Comp in
/-- **The record of the table at a key `c`** (track L5): the table's state at `c` has a last `%done`
event of `c` (the final pass compiles every member, `finEv_foldl_mem`); the compile that `rd`
records ran on a state `s'` whose entries are `OrdAlloc` (`EvNeed` at `entKeep_alloc`); the table's
`%done` environment `envFinT` is the view environment of `s'`, and the event's `need-new` is that
compile's. -/
theorem tabEv (L : LongB FinMap) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e) {x : St Noun NeedOrd}
    (hx : tabSt L c = some x) :
    ∃ e s', finEv x c.toNoun = some e ∧ EntInv (fun _ p => OrdAlloc p) s' ∧
      x.ml c.toNoun = some e.np ∧ e.np = e.prev.elim e.nn ((cfgT L c (envSofT L c)).msg c.toNoun e.nn) ∧
      envFinT L c = some (envView (envSofT L c) (sccL L c) (viewN (fun _ => NeedOrd.none) s')
        (viewS (cfgT L c (envSofT L c)) s')) ∧
      e.nn = ((cfgT L c (envSofT L c)).comp c.toNoun Mode.done (viewN (fun _ => NeedOrd.none) s')
        (viewS (cfgT L c (envSofT L c)) s')).nn := by
  have hx' := hx
  unfold tabSt at hx'
  rw [tabAt_eq (tabSrc L) (tabSrc_rk L) c] at hx'
  obtain ⟨hE, hF⟩ := evNeed_compileSccIn _ (entKeep_alloc _ _ _ _) _ _ hx'
  have hmem : c.toNoun ∈ sccL L c := mem_sccL.2 ⟨hk, Compiler.Reach.refl c, Compiler.Reach.refl c⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hF c.toNoun hmem)
  obtain ⟨h1, h2, s', hI, h3, h4⟩ := hE c.toNoun e he
  refine ⟨e, s', he, hI, h1, h2, ?_, h4⟩
  unfold envFinT
  show (((tabAt (tabSrc L) (rkT L) c).bind fun x => (x.rd c.toNoun).map fun r => (r.1, r.2.1)).map _) = _
  rw [show tabAt (tabSrc L) (rkT L) c = some x from hx, Option.bind_some, h3]
  rfl

open Classical Comp in
/-- **The table's need where the final pass does not pessimize is `need-new` of its `%done` compile**
at the views it read (`tabEv`; `finPes = ~` means the entry before was none or the join kept
`need-new`). -/
theorem tabNeed_nn (L : LongB FinMap) (h : Noun) {c : Bell} {nd : NeedOrd}
    (hk : ∃ e, FinMap.get L.code c = some e)
    (hn : tabOf.need L h c = some nd) (hp : tabOf.pes L h c = Option.none) :
    ∃ vn vs, envFinT L c = some (envView (envSofT L c) (sccL L c) vn vs) ∧
      nd = ((cfgT L c (envSofT L c)).comp c.toNoun Mode.done vn vs).nn := by
  obtain ⟨x, hx, hml⟩ := Option.bind_eq_some_iff.1
    (show ((tabSt L c).bind fun x => x.ml c.toNoun) = some nd from hn)
  obtain ⟨e, s', he, -, h1, h2, henv, h4⟩ := tabEv L hk hx
  have hp' : ((tabSt L c).bind fun x => SccLoop.finPes x c.toNoun) = Option.none := hp
  rw [hx, Option.bind_some] at hp'
  unfold SccLoop.finPes at hp'
  rw [he, Option.bind_some] at hp'
  have hnp : e.np = e.nn := by
    refine Classical.byContradiction fun hne => ?_
    cases hpv : e.prev with
    | none => exact hne (by rw [h2, hpv]; rfl)
    | some p =>
      rw [if_pos (by simp [hpv, hne])] at hp'
      cases hp'
  refine ⟨_, _, henv, ?_⟩
  rw [hml] at h1
  rw [Option.some.inj h1, hnp, h4]

open Classical Comp in
/-- **The soft reference answers what `refS` answers** at an n-ary form: at a pessimized bell `refS`
is `softR`; elsewhere `refS` is `refR` where it answers, and there `softR` answers the same
(`finishLFCS2_of_finishLFCR`; the step of `softAgree_all`). -/
theorem softR_of_refS {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {c : Bell}
    {s : Straight (TreapMap mugF)} (hs : refS D L j h c false = some s) :
    softR D L j h c false = some s := by
  by_cases hp : D.pes L j h c = Option.none
  · have hn : ¬ (false = false ∧ D.pes L j h c ≠ Option.none) := fun h => h.2 hp
    unfold refS at hs
    rw [if_neg hn] at hs
    cases hr : refR D L j h c false with
    | none => rw [hr] at hs; exact hs
    | some x =>
      rw [hr] at hs
      cases hs
      simp only [refR, refDHR, Bool.false_eq_true, if_false] at hr
      simp only [softR, Bool.false_eq_true, if_false, hp, Option.map_none]
      revert hr
      cases c.less with
      | mk cape data =>
        simp only []
        intro hr
        obtain ⟨_, hreal, hr⟩ := Option.bind_eq_some_iff.1 hr
        obtain ⟨nm, hinl, hr⟩ := Option.bind_eq_some_iff.1 hr
        rw [hreal, Option.bind_some, hinl, Option.bind_some]
        exact finishLFCS2_of_finishLFCR _ _ rfl _ _ _ _ _ hr
      | _ => intro hr; cases hr
  · rw [refS_pes hp] at hs; exact hs

open Classical Comp in
/-- **The need of the reference's straight where the final pass does not pessimize** is
`+bake-need-ord` of the table's shape `ordT` at `less` (whatever the run): the soft finish ends at
`(finish ~)`, `+to-straight` of the bake of the registers allocated for `ordT` (`bakeNeed_ord`,
`needOrdAllocRegs_ord`).  And `c` is a key with a cell `less`. -/
theorem refS_need {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hp : tabOf.pes L h c = Option.none) (hs : refS (DOf tabOf) L j h c false = some s) :
    (∃ e, FinMap.get L.code c = some e) ∧ ∃ cape data, c.less = Sock.mk cape data ∧
      s.need = bakeNeedOrd (ordT L c) c.less := by
  have hp' : (DOf tabOf).pes L j h c = Option.none := hp
  have hs' := softR_of_refS hs
  unfold softR at hs'
  simp only [Bool.false_eq_true, if_false] at hs'
  revert hs'
  cases hl : c.less with
  | mk cape data =>
    simp only []
    intro hs'
    obtain ⟨nb, hreal, hs'⟩ := Option.bind_eq_some_iff.1 hs'
    obtain ⟨nm, -, hs'⟩ := Option.bind_eq_some_iff.1 hs'
    rw [hp', Option.map_none] at hs'
    have hreal' : (Treap.get L.code c).map (·.nomm) = some nb := hreal
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hreal'
    refine ⟨⟨e, he⟩, cape, data, rfl, ?_⟩
    have hs2 := hs'
    unfold finishLFCS2 at hs2
    obtain ⟨⟨nex, g1⟩, hrun, hs2⟩ := Option.bind_eq_some_iff.1 hs2
    dsimp only at hs2
    by_cases ha : nex.th.args ≠ []
    · rw [if_pos ha] at hs2; cases hs2
    · rw [if_neg ha] at hs2
      obtain ⟨⟨nedF, g2⟩, hal, -⟩ := Option.bind_eq_some_iff.1 hs2
      rw [finishLFCS2_need _ _ _ _ _ _ _ nex g1 hrun nedF g2 hal s hs']
      show needToOrd (bakeNeed nedF c.less).1 = _
      rw [hl, bakeNeed_ord, needOrdAllocRegs_ord _ _ _ _ hal]
      rfl
  | void => intro hs'; cases hs'

open Classical Comp in
/-- **The table's `need-new` at a key is `+bake-need-ord` of its shape `ordT`** (track L6, cut out
of `needNew_of`): the `%done` compile of `c` at the views `envFinT c` reads is
`+bake-need-ord` at `less` of the collapse of its own run (`memDoneMS2_eqP`), `[%none ~]` on both
sides where the run or the collapse fails, given that `+sure-of` of the run's root answers (`hsur`,
TOTALITY: `tabDone_sureOf`). -/
theorem tabNn_ord {L : LongB FinMap} {c : Bell} {cape : Cape} {data : Noun} {nm0 : Nomm} {vn vs : Noun → NeedOrd}
    (hl : c.less = Sock.mk cape data) (hinl : inlOf L (fun _ => false) c = some nm0)
    (henv : envFinT L c = some (envView (envSofT L c) (sccL L c) vn vs))
    (hsur : ∀ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
      runLCS2 (S := CSet) (Map := TreapMap mugF) (envView (envSofT L c) (sccL L c) vn vs) (snP L) Option.none nm0
        CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur) :
    ((cfgT L c (envSofT L c)).comp c.toNoun Mode.done vn vs).nn = bakeNeedOrd (ordT L c) c.less := by
  have hinfo : infoT L c.toNoun = ⟨nm0, cape, data, 0⟩ := by
    unfold infoT
    rw [bellN_toNoun]
    obtain ⟨less, fol⟩ := c
    cases hl
    simp only [] at hinl ⊢
    rw [hinl]
    rfl
  have hord : ordT L c = ((runLCS2 (S := CSet) (Map := TreapMap mugF)
      (envView (envSofT L c) (sccL L c) vn vs) (snP L) Option.none nm0 CGoalL.done []
      (GenSf.ofGen gen0)).bind fun r => shapeColT r.1.laz cape).getD NeedOrd.none := by
    unfold ordT
    rw [henv, Option.bind_some]
    split
    · rename_i cape' data' hl'
      rw [hl] at hl'
      cases hl'
      rw [hinl, Option.bind_some]
    · rename_i hl'
      rw [hl] at hl'
      cases hl'
  show (compRealS2 ⟨sccL L c, infoT L, envSofT L c, lazeReal (xT L)⟩ (snP L) c.toNoun Mode.done vn vs).nn =
    bakeNeedOrd (ordT L c) c.less
  symm
  unfold compRealS2
  simp only []
  rw [hinfo, hord]
  cases hrun : runLCS2 (S := CSet) (Map := TreapMap mugF)
      (envView (envSofT L c) (sccL L c) vn vs) (snP L) Option.none nm0 CGoalL.done [] (GenSf.ofGen gen0) with
  | none => simp [memDoneMS2, hrun, bakeNeedOrd]
  | some r =>
    obtain ⟨nex, g1⟩ := r
    cases hcol : shapeColT nex.laz cape with
    | none => simp [memDoneMS2, hrun, hcol, bakeNeedOrd]
    | some ord =>
      have hoa := shapeColT_ordAlloc_s2 hrun hcol
      obtain ⟨nedF, g2, hal, -⟩ := needOrdAllocRegs_ret ord g1.g hoa
      obtain ⟨sur, hsr⟩ := hsur nex g1 hrun
      rw [memDoneMS2_eqP _ _ nm0 cape data 0 nex g1 hrun (runLCS2_done_args hrun) ord hcol nedF g2 hal sur hsr]
      simp only [Option.bind_some, Option.getD_some]
      rw [hl, bakeNeed_ord, needOrdAllocRegs_ord _ _ _ _ hal, hcol]
      rfl

open Classical Comp in
/-- **NEEDNEW from SUREOF** (track L5): where the final pass does not pessimize, the need of the
reference's straight is the table's.  Both are `+bake-need-ord` at `less` of the shape of the
table's own `%done` run at `envFinT c` (`refS_need`: the reference bakes `ordT`, which IS that
shape; `tabNeed_nn`: the table's need is `need-new` of that compile, `memDoneMS2_eqP`), and where
the run or the collapse fails both are `[%none ~]`.  The one premise `hsur` (TOTALITY): `+sure-of`
of that run's root answers (else the compile `memDoneMS2` gives `[%none ~]`); `tabDone_sureOf`
proves it at a code table with the invariants of a reached state. -/
theorem needNew_of {L : LongB FinMap} {j h : Noun} {c : Bell} {nd : NeedOrd} {s : Straight (TreapMap mugF)}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hsur : ∀ cape data env nm (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)), c.less = Sock.mk cape data →
      envFinT L c = some env → inlOf L (fun _ => false) c = some nm →
      runLCS2 (S := CSet) (Map := TreapMap mugF) env (snP L) Option.none nm CGoalL.done [] (GenSf.ofGen gen0)
        = some (nex, g1) →
      ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (hn : tabOf.need L h c = some nd) (hp : tabOf.pes L h c = Option.none)
    (hs : refS (DOf tabOf) L j h c false = some s) : s.need = nd := by
  obtain ⟨hk, cape, data, hl, hsn⟩ := refS_need hp hs
  obtain ⟨vn, vs, henv, hnd⟩ := tabNeed_nn L h hk hn hp
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI hk
  have hinl : inlOf L (fun _ => false) c = some nm0 := inlSt_inlOf hC hk hnm0
  rw [hsn, hnd, tabNn_ord hl hinl henv fun nex g1 hrun => hsur cape data _ nm0 nex g1 hl henv hinl hrun]

open Classical Comp in
/-- **SUREOF** (track L5, TOTALITY; the premise `hsur` of `needNew_of`): `+sure-of` of the table's own
`%done` run at a key answers, at a code table with the invariants of a reached state (those
`fdata_finT_pill` reads off `PGood6`).  `doneRun_sureOf` at the table's configuration
`⟨sccL, infoT, envSofT, ..⟩`: the run's environment is the view environment of a state with
`OrdAlloc` entries (`tabEv`), where the run has its context (`tabMem_pre`, track L8, cut out of this
proof: `envSofT` has the code noun's `pure` and `cod` and no ring, its needs are the table's below `c`,
and every callee or trap of the inlined nomm outside the SCC is below `c` with a table need). -/
theorem tabDone_sureOf {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell} {env : CallEnv} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)} (hk : ∃ e, FinMap.get L.code c = some e)
    {cape0 : Cape} {data0 : Noun} (hl : c.less = Sock.mk cape0 data0) (henv : envFinT L c = some env) (hinl : inlOf L (fun _ => false) c = some nm)
    (hrun : runLCS2 (S := CSet) (Map := TreapMap mugF) env (snP L) Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) = some (nex, g1)) (cape : Cape) :
    ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur := by
  obtain ⟨x, hx⟩ : ∃ x, tabSt L c = some x := by
    unfold envFinT TabSrc.views at henv
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 henv
    obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hv
    exact ⟨x, hx⟩
  obtain ⟨e, s', -, hI', -, -, henv', -⟩ := tabEv L hk hx
  rw [henv'] at henv
  cases henv
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI hk
  rw [inlSt_inlOf hC hk hnm0] at hinl
  have e0 := Option.some.inj hinl
  subst e0
  have hmem : c.toNoun ∈ sccL L c := mem_sccL.2 ⟨hk, Compiler.Reach.refl c, Compiler.Reach.refl c⟩
  obtain ⟨m1, nm1, cape1, data1, fol1, hm1, hm2, hm3, hnm1, hinfo⟩ := tabMem_tie hC hI hFL hana hmem
  obtain rfl : nm1 = nm0 := Option.some.inj (hnm1.symm.trans hnm0)
  obtain ⟨hpre, hTc⟩ := tabMem_pre hC hI hT hFL hana hax hmem (dfsOrder (kidsT L c) (sccL L c)) (kidsT L c) hI'
  rw [hinfo] at hpre hTc
  exact doneRun_sureOf hpre hTc hrun cape

open Classical Comp in
/-- **NEEDNEW IS A THEOREM at a code table with the invariants of a reached state** (track L5): the
leaf `hnew` of `callee_of`, from `needNew_of` and `tabDone_sureOf`. -/
theorem needNew_tab {L : LongB FinMap} {j h : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) (c : Bell) (nd : NeedOrd) (s : Straight (TreapMap mugF))
    (hn : tabOf.need L h c = some nd) (hp : tabOf.pes L h c = Option.none)
    (hs : refS (DOf tabOf) L j h c false = some s) : s.need = nd :=
  needNew_of hC hI (fun cape _ _ _ _ _ hl henv hinl hrun =>
    tabDone_sureOf hC hI hT hFL hana hax (refS_need hp hs).1 hl henv hinl hrun cape) hn hp hs

/-! ## REFANS and OPTTOT (track L5): both read the soft reference only -/

open Classical Comp in
/-- **REFANS from SOFTANS** (track L5): `refS` answers wherever the soft reference `softR` does (it is
`softR`, or `refR` where that answers). -/
theorem refS_some_of_softR {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun}
    {c : Bell} {s : Straight (TreapMap mugF)} (hs : softR D L j h c false = some s) :
    ∃ s', refS D L j h c false = some s' := by
  unfold refS
  split
  · exact ⟨s, hs⟩
  · cases refR D L j h c false with
    | some x => exact ⟨x, rfl⟩
    | none => exact ⟨s, hs⟩

open Classical Comp in
/-- **OPTFACTS: the facts of the optimizer's link class at the reference's finish** (track L5; named
premise): the four facts `NaryFacts` (`Glue/DireMap.lean`) asks at the final data `F`, here at the
soft finish of the reference at `c` (`envD`, `+inlined`, the table's shape `ordT`, its `pes`):
`SoftCntSt` of the run, `DefFirst`, `DownPar`, `ReadsLoop` of the straight.  The same class that
`hD`'s `leaves.naryCls` asks of the straights the gates return (`optTotal_finForm`). -/
def RefOptFacts (L : LongB FinMap) (j h : Noun) (c : Bell) (s : Straight (TreapMap mugF)) : Prop :=
  ∀ cape data nm, c.less = Sock.mk cape data → inlP L j h c = some nm →
    finishLFCS2 (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) TreapMap.tap nm
      (ordT L c) cape (fun n => bakeNeed n (Sock.mk cape data)) ((tabOf.pes L h c).map fun np => (c, np)) = some s →
    Raw.SoftCntSt (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm (ordT L c) cape ∧
      Opt.DefFirst s.blocks ∧ Opt.DownPar s.blocks ∧ ReadsLoop (Ana.pickR FinMap) s.nargs s.blocks

open Classical Comp in
/-- **OPTTOT from OPTFACTS** (track L5): the reference's straight is a straight of the soft finish
(`softR_of_refS`), and there `OptTotal` is `optTotal_finishLFCS2_treap` (`BakeRegs` is
`bakeRegs_bakeNeed`), as `optTotal_finForm` at the final data. -/
theorem optTotal_refS {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hs : refS (DOf tabOf) L j h c false = some s) (hN : RefOptFacts L j h c s) : OptTotal s := by
  have hs' := softR_of_refS hs
  unfold softR at hs'
  simp only [Bool.false_eq_true, if_false] at hs'
  revert hs'
  cases hl : c.less with
  | mk cape data =>
    simp only []
    intro hs'
    obtain ⟨_, -, hs'⟩ := Option.bind_eq_some_iff.1 hs'
    obtain ⟨nm, hinl, hs'⟩ := Option.bind_eq_some_iff.1 hs'
    have hs2 : finishLFCS2 (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L)
        TreapMap.tap nm (ordT L c) cape (fun n => bakeNeed n (Sock.mk cape data))
        ((tabOf.pes L h c).map fun np => (c, np)) = some s := by
      rw [← hl]; exact hs'
    obtain ⟨hC, hD, hW, hR⟩ := hN cape data nm hl hinl hs2
    exact Compiler.optTotal_finishLFCS2_treap hs2 hC (bakeRegs_bakeNeed _) hD hW hR
  | void => intro hs'; cases hs'

open Classical Comp in
/-- **THE FIELD `callee` (at `T := tabOf`) FROM THREE NAMED LEAVES** (track L4): at a bell `c`
that `b` reaches with a table need `nd`, the reference `refS` answers (REFANS, TOTALITY), its
straight is in the optimizer's class `OptTotal` (OPTTOT, the optimizer's link; there `+optimize`
keeps the need, `optimizeP_need`), and where the final pass does not pessimize, the need of the
reference's straight is the table's (NEEDNEW, MODEL FACT: the reference's `%done` run at `envD`
against the table's at `envFinT c`, at the callees, with L1).  At a pessimized `c` the need IS
the table's, proved: the reference is the soft one (`refS`), whose straight has the pessimized
need (`finishLFCS2_pes_need`), which is the table's need (`tabNeed_of_pes`). -/
theorem callee_of {long : LongB FinMap} {jets hot : Noun} {b : Bell} {m : Bool}
    (hans : ∀ c nd, Compiler.Reach long.code b c → tabOf.need long hot c = some nd →
      ∃ s, refS (DOf tabOf) long jets hot c false = some s)
    (hopt : ∀ c s, Compiler.Reach long.code b c → refS (DOf tabOf) long jets hot c false = some s → OptTotal s)
    (hnew : ∀ c nd s, Compiler.Reach long.code b c → tabOf.need long hot c = some nd →
      tabOf.pes long hot c = Option.none → refS (DOf tabOf) long jets hot c false = some s → s.need = nd) :
    Comp.CalleeNeeds ((DOf tabOf).env long jets hot b m) (refN ArP (refS (DOf tabOf)) long jets hot) := by
  intro c nd hcn
  have hcn' : (if Compiler.Reach long.code b c then tabOf.need long hot c else Option.none) = some nd := hcn
  by_cases hr : Compiler.Reach long.code b c
  · rw [if_pos hr] at hcn'
    obtain ⟨s, hs⟩ := hans c nd hr hcn'
    show (refS (DOf tabOf) long jets hot c false).map (fun s => (optimizeP s).need) = some nd
    rw [hs, Option.map_some, optimizeP_need (hopt c s hr hs)]
    congr 1
    cases hpe : tabOf.pes long hot c with
    | none => exact hnew c nd s hr hcn' hpe hs
    | some np =>
      have hn := tabNeed_of_pes long hot hpe
      rw [hcn'] at hn
      obtain rfl := Option.some.inj hn
      have hsoft : refS (DOf tabOf) long jets hot c false = softR (DOf tabOf) long jets hot c false := by
        unfold refS
        rw [if_pos ⟨rfl, by show tabOf.pes long hot c ≠ Option.none; rw [hpe]; exact Option.some_ne_none _⟩]
      rw [hsoft] at hs
      unfold softR at hs
      simp only [Bool.false_eq_true, if_false] at hs
      split at hs
      · obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
        obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
        have hp : (DOf tabOf).pes long jets hot c = some nd := hpe
        rw [hp, Option.map_some] at hs
        exact finishLFCS2_pes_need hs
      · cases hs
  · rw [if_neg hr] at hcn'
    cases hcn'

/-! ## `loop.fdata` at `F := finT`: a finding (on the field as it stood until track L3) -/

open Classical in
/-- **FINDING (track L2): `loop.fdata` at `F := finT` asked what fails on a table with a key outside
the SCC of `b` and not below it** (the field as it stood until track L3, which asks `F` at an
environment that agrees with the gate's where the final pass reads it, `Comp.FinOn`).  `finT` asks the environment EQUAL to the table's `envFinT` (with
the rings of `call.cole`), whose need outside the SCC is the table BELOW `b` only (`tabEnv`, `none`
elsewhere); `FDataOK` hands `F` the gate's environment (`envDoneS2` at `rTab`: `envView` of `envTab`),
whose need outside the SCC is the table at EVERY bell.  So where `finT` admits a view environment of
the gate, no bell outside the SCC and not below `b` has a table need.  (The `sof` of the two differs
as well: the gate's, pinned by `FinRest.sofIs` to the unmasked `sofTest`, against the masked
`sofT`; `doneAgree` needs them equal only where the run reads them.) -/
theorem finT_gate_need {st : PSt} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    {vn vs : Noun → NeedOrd} {nm : Nomm} {ord : NeedOrd} {pes : Option NeedOrd} {c : Bell}
    (hF : finT st b (envView (envTab st.long COLE (A 0) sof) (sccL st.long b) vn vs) nm ord pes)
    (hm : c.toNoun ∉ sccL st.long b) (hb : (tabSrc st.long).below b c = false) :
    tabOf.need st.long (A 0) c = Option.none := by
  obtain ⟨e, he, henv, -⟩ := hF
  have h1 := congrArg (fun E : Comp.CallEnv => E.need c) henv
  unfold envFinT at he
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 he
  have h2 : (envSofT st.long b).need c = Option.none := by
    show (if (tabSrc st.long).below b c then _ else Option.none) = Option.none
    simp [hb]
  have h3 : (if c.toNoun ∈ sccL st.long b then some (vn c.toNoun) else (envTab st.long COLE (A 0) sof).need c) =
      (if c.toNoun ∈ sccL st.long b then some (v.1 c.toNoun) else (envSofT st.long b).need c) := h1
  rw [if_neg hm, if_neg hm, h2] at h3
  exact h3

open Comp in
/-- **FINDING (track L2): with the gate's choice `sofIs`, the field `fix` AS IT STOOD UNTIL TRACK L3
(`hfix`), at an environment whose test is the gate's (the one `FDataOK` handed `F`, at any `F`), pins
the table's masked test to the unmasked one at every made-form** of a call with no key of the nomm:
it compared `sof` at EVERY argument (`EnvOn`, `EnvAt.nary`), `sofIs` pins the gate's `sof` to
`sofTest` on the whole table at every made-form.  The two tests differ at a made-form that calls a
bell `b` does not reach: WITNESS on the corpus, `checks/Glue/LeftModelSofCheck.lean` (track L3; case
`dec`: `+hinted` of the made-form reads the purity of the unreached key).  So `fix`, `sofIs` and
`loop.fdata` could not hold together; track L3 restated `fix` and `loop.fdata` with `Comp.FinOn`. -/
theorem fix_gate_sof {L : LongB FinMap} {COLE COLE' h : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    {b c : Bell} {env : CallEnv} {nm : Nomm}
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE (A 0) sof) (codeNoun flagsOf L.code) ms p q c nb)
    (henv : env.sof = sof)
    (hfix : EnvOn false env
      (envOf (codeNoun flagsOf L.code) COLE' (tabOf.need L h) (tabOf.sure L h) (tabOf.sof L h b)) nm)
    (hc : (c, Option.none) ∈ callInfos nm) (ms : Option Nomm) (p q : Nomm) (nd : NeedOrd) :
    sofTest (snP L) (Compiler.codeOf (codeNoun flagsOf L.code)) (tabOf.sure L (A 0)) (made p ms) p q c nd =
      tabOf.sof L h b (made p ms) p q c nd := by
  have e1 : sof (made p ms) p q c nd = sofTest (snP L) (Compiler.codeOf (codeNoun flagsOf L.code))
      (tabOf.sure L (A 0)) (made p ms) p q c nd := hsof ms p q c nd
  rw [← e1, ← henv]
  exact ((hfix.1 _ hc).nary rfl rfl).2 _ p q nd

/-! ## RUNAGREE and SOFTANS (track L6) -/

mutual
/-- **A well-formed lazy need (`LWf`, as `runLCS2_ret`'s `NOK.laz` gives it) has its sure-need
property at every node** (`WalkP`, as `+inter1-to-inter2` and the collapse read it). -/
theorem walkP_of_lwf {Ps Q : Comp.Sure CSet → Prop} {Pl : Nat → Prop} {π : Nat → Nat} (hQ : ∀ s, Ps s → Q s) :
    ∀ (o : Nat) (laz : Comp.Lazy CSet), Comp.LWf Ps Pl π laz → WalkP (fun _ s => Q s) o laz
  | o, Comp.Lazy.mk s f b, h => by
    rw [Comp.LWf] at h
    rw [WalkP]
    exact ⟨hQ s h.1, walkPF_of_fwf hQ f h.2.1, walkPB_of_bwf hQ b h.2.2⟩
theorem walkPF_of_fwf {Ps Q : Comp.Sure CSet → Prop} {Pl : Nat → Prop} {π : Nat → Nat} (hQ : ∀ s, Ps s → Q s) :
    ∀ f : List (Comp.Lazy.ForkE CSet), Comp.FWf Ps Pl π f → WalkPF (fun _ s => Q s) f
  | [], _ => by rw [WalkPF]; trivial
  | ((oy, y), (on, n)) :: r, h => by
    rw [Comp.FWf] at h
    rw [WalkPF]
    exact ⟨walkP_of_lwf hQ oy y h.2.1, walkP_of_lwf hQ on n h.2.2.1, walkPF_of_fwf hQ r h.2.2.2⟩
theorem walkPB_of_bwf {Ps Q : Comp.Sure CSet → Prop} {Pl : Nat → Prop} {π : Nat → Nat} (hQ : ∀ s, Ps s → Q s) :
    ∀ b : List (Nat × Comp.Lazy CSet), Comp.BWf Ps Pl π b → WalkPB (fun _ s => Q s) b
  | [], _ => by rw [WalkPB]; trivial
  | (ob, l) :: r, h => by
    rw [Comp.BWf] at h
    rw [WalkPB]
    exact ⟨walkP_of_lwf hQ ob l h.2.1, walkPB_of_bwf hQ r h.2.2⟩
end

open Comp in
/-- **The `%done` run's collapse answers wherever `RunPre` and `SoftCases` hold** (TOTALITY): the
run's `NOK.laz` (`runLCS2_ret`) has no look at `0` at any node (`walkP_of_lwf`), so
`+inter1-to-inter2` answers (`i12_some`, `l2i_lokOk`), and the shapes are normal (`l2i_allN_s2`). -/
theorem doneRun_col {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm) {nex : NextL CSet}
    {g1 : GenSf (TreapMap mugF)}
    (hrun : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) = some (nex, g1)) (cape : Cape) :
    ∃ ord, shapeColT nex.laz cape = some ord := by
  obtain ⟨nex', g1', e, π', -, -, hnok, -⟩ := runLCS2_ret (S := CSet) (Map := TreapMap mugF) _ _ nm Option.none
    hpre hT (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial
    (softHeads_ofGen gen0)
  rw [hrun] at e
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  have hw : WalkP (fun _ s => CrLok s) 0 nex.laz := walkP_of_lwf (fun s h => h.1) 0 nex.laz hnok.laz
  exact Option.isSome_iff_exists.1
    (shapeColT_some (i12_some cape _ (l2i_lokOk 0 nex.laz hw)) (l2i_allN_s2 hrun))

open Classical Comp in
/-- **The reference's `%done` run has its context** (`RunPre`, `SoftCases`) at `envD` (track L6; since
track L7 an instance of `runPre_of_env`, as `doneRun_pre` is at `envDoneS2`):
every call and trap of the nomm of `+inlined` is reached from `c` (`calleeOf_inl`), has a code entry
(`codeOf_inl_tab`) and a table need (`tabNeed_inl`) in the author's normal form (`tabOf_need_inv`), and
its sock is not void (`CodeAna`, `less_of_codeOf`); the nomm has no axis `0` (`inlSt_noAx0`). -/
theorem refRun_pre {L : LongB FinMap} {j : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e)
    {nm : Nomm} (hnm : Compiler.inlSt L.code c.toNoun = some nm) :
    RunPre (envD tabOf L j (A 0) c) (snP L) true Option.none nm ∧ SoftCases (envD tabOf L j (A 0) c) nm := by
  have hinl := inlSt_inlOf hC hk hnm
  have hcode := codeOf_inl_tab hC hI hT hFL hk hnm
  have hr : ∀ d, d ∈ callBells nm ∨ d ∈ trapBells nm → Compiler.Reach L.code c d := fun d hd =>
    calleeOf_reach (calleeOf_inl hC hI hT hinl (hd.imp (callBells_infos nm d) id)).1
  have hN : ∀ d, d ∈ callBells nm ∨ d ∈ trapBells nm →
      ∃ nb, (envD tabOf L j (A 0) c).need d = some nb ∧ OrdAlloc nb := by
    intro d hd
    obtain ⟨nb, hnb⟩ := tabNeed_inl (h := A 0) hC hI hT hk hnm d (hd.imp (callBells_infos nm d) id)
    refine ⟨nb, ?_, tabOf_need_inv entKeep_alloc L (A 0) d nb hnb⟩
    show (if Compiler.Reach L.code c d then tabOf.need L (A 0) d else Option.none) = some nb
    rw [if_pos (hr d hd), hnb]
  exact runPre_of_env hana (Compiler.inlSt_noAx0 hax hnm) hcode
    (fun d hd => by
      have hd' : d ∈ callBells nm ∨ d ∈ trapBells nm := Or.inl (hintBells_sub nm d hd)
      obtain ⟨v, hv⟩ := hcode d hd'
      show (if Compiler.Reach L.code c d then Compiler.codeOf (codeNoun flagsOf L.code) d else Option.none).isSome
        = true
      rw [if_pos (hr d hd'), hv]
      rfl) hN

open Classical Comp in
/-- **Under L1 the reference's environment `envD` agrees with the table's `%done` environment
`envFinT` (with the rings of `call.cole`) where the run of the nomm of `+inlined` reads it** (track
L6, `EnvOn false`): at every call and trap `d` of the nomm, `d` is a callee of `c` (`calleeOf_inl`),
so reached from `c` (`calleeOf_reach`), where `envD` is the table; and under L1 `envFinT` is the
table at the callees (`envFinT_at`).  The same agreement as the field `fix`'s (`tabOf_fix`), here
against the reference's `envD` in the place of the gate's `envOf`: since track L7 both are instances
of `envOn_finT`. -/
theorem envOn_envD {L : LongB FinMap} {j : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e)
    (hL1 : doneT L c = false → FinalStillT L c) {nm : Nomm} (hinl : inlOf L (fun _ => false) c = some nm) :
    ∃ e, envFinT L c = some e ∧ EnvOn false (envD tabOf L j (A 0) c) { e with ring := ringOf (coleP j) } nm := by
  obtain ⟨s, hs⟩ := tabSt_some L c
  have hb : c.toNoun ∈ sccL L c := mem_sccL.2 ⟨hk, Compiler.Reach.refl c, Compiler.Reach.refl c⟩
  obtain ⟨e, he, hon⟩ := envOn_finT (A 0) hs hb hL1 (fun d hd => (calleeOf_inl hC hI hT hinl hd).1)
    (ringOf (coleP j)) (envD tabOf L j (A 0) c) (fun d hd => by
      have hr := calleeOf_reach hd
      refine ⟨?_, ?_, ?_, ?_, rfl, fun x p q nd => rfl⟩
      · show (if Compiler.Reach L.code c d then tabOf.need L (A 0) d else Option.none) = tabOf.need L (A 0) d
        rw [if_pos hr]
      · show (if Compiler.Reach L.code c d then tabOf.sure L (A 0) d else NeedOrd.none) = tabOf.sure L (A 0) d
        rw [if_pos hr]
      · show (if Compiler.Reach L.code c d then (Compiler.codeOf (codeNoun flagsOf L.code) d).getD false else false) =
          (tabEnv L c).pure d
        rw [if_pos hr]
        rfl
      · show (if Compiler.Reach L.code c d then Compiler.codeOf (codeNoun flagsOf L.code) d else Option.none) =
          (tabEnv L c).cod d
        rw [if_pos hr]
        rfl)
  exact ⟨e, he, hon.symm⟩

/-- **The table's `%done` environment has no ring** (`tabEnv_ring`). -/
theorem envFinT_noRing {L : LongB FinMap} {c : Bell} {e : Comp.CallEnv} (he : envFinT L c = some e) : e.noRing = e := by
  unfold envFinT at he
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 he
  have hr : (envView (envSofT L c) (sccL L c) v.1 v.2).ring = fun _ => Option.none := tabEnv_ring L c
  show { envView (envSofT L c) (sccL L c) v.1 v.2 with ring := fun _ => Option.none } = _
  rw [← hr]

open Classical Comp in
/-- **RUNAGREE** (track L6): under L1 at `c`, the reference's `%done` run (at `envD`, the nomm of
`+inlined`) and the table's own (at `envFinT c`, which `ordT` collapses) return the same `NextL`.
The rings: `runLCS2_noRing_nex` (the table's side has none, `envFinT_noRing`); the rest:
`runLCS2_congr_sof` at `envOn_envD`. -/
theorem runAgree_tab {L : LongB FinMap} {j : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e)
    (hL1 : doneT L c = false → FinalStillT L c) {nm : Nomm} (hinl : inlOf L (fun _ => false) c = some nm)
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (h1 : runLCS2 (S := CSet) (Map := TreapMap mugF) (envD tabOf L j (A 0) c) (snP L) Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) = some (nex, g1)) :
    ∃ e g0, envFinT L c = some e ∧ runLCS2 (S := CSet) (Map := TreapMap mugF) e (snP L) Option.none nm
      CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g0) := by
  obtain ⟨e, he, hE⟩ := envOn_envD (j := j) hC hI hT hk hL1 hinl
  have H := FinOn.of_envOn (b := c) (pes := Option.none) hE (fun h => absurd rfl h)
  obtain ⟨g0, h0⟩ := runLCS2_noRing_nex _ _ _ h1
  rw [runLCS2_congr_sof (S := CSet) (Map := TreapMap mugF) (env := (envD tabOf L j (A 0) c).noRing)
    (env' := ({ e with ring := ringOf (coleP j) } : CallEnv).noRing) (snP L) (snP L) _ H.1.noRing
    (SndOn.refl _ _) Option.none H.2.1] at h0
  have e1 : ({ e with ring := ringOf (coleP j) } : CallEnv).noRing = e := envFinT_noRing he
  rw [e1] at h0
  exact ⟨e, g0, he, h0⟩

#check @walkP_of_lwf
#check @doneRun_col
#check @refRun_pre
#check @envOn_envD
#check @envFinT_noRing
#check @runAgree_tab

open Classical Comp in
/-- **The pessimized need of the table at a key is the join of the table's `need-new` with the entry
before** (track L6): `finPes` of the last `%done` event of `c` (`tabEv`) is its `np` where there was an
entry `p` and `np` is not `need-new`, and `np` is `msg` of `need-new` with `p` (`EvNeed`). -/
theorem tabPes_kept (L : LongB FinMap) (h : Noun) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e) {np : NeedOrd}
    (hp : tabOf.pes L h c = some np) :
    ∃ p vn vs, envFinT L c = some (envView (envSofT L c) (sccL L c) vn vs) ∧
      np = msgOrdKept ((cfgT L c (envSofT L c)).comp c.toNoun Mode.done vn vs).nn p (infoT L c.toNoun).cape := by
  have hp' : ((tabSt L c).bind fun x => SccLoop.finPes x c.toNoun) = some np := hp
  obtain ⟨x, hx, hf⟩ := Option.bind_eq_some_iff.1 hp'
  obtain ⟨e, s', he, -, -, h2, henv, h4⟩ := tabEv L hk hx
  unfold SccLoop.finPes at hf
  rw [he, Option.bind_some] at hf
  split at hf
  · rename_i hc
    obtain rfl := Option.some.inj hf
    cases hpv : e.prev with
    | none => rw [hpv] at hc; simp at hc
    | some p =>
      refine ⟨p, _, _, henv, ?_⟩
      rw [h2, hpv, ← h4]
      rfl
  · cases hf

/-- **A bell with a table need is a key** (track L6): the loop on the SCC of `c` writes entries at
its members only (`compileSccIn_ml_out`; the final pass alone, `foldl_member_frame`), and a member is a
key (`mem_sccL`). -/
theorem tabNeed_key (L : LongB FinMap) (h : Noun) {c : Bell} {nd : NeedOrd} (hn : tabOf.need L h c = some nd) :
    ∃ e, FinMap.get L.code c = some e := by
  obtain ⟨x, hx, hml⟩ := Option.bind_eq_some_iff.1
    (show ((tabSt L c).bind fun x => x.ml c.toNoun) = some nd from hn)
  refine Classical.byContradiction fun hk => ?_
  have hm : c.toNoun ∉ sccL L c := fun hm => hk (mem_sccL.1 hm).1
  rw [tabOf_run_iff] at hx
  cases hd : doneT L c with
  | true =>
    rw [hd] at hx
    simp only [compileSccIn, if_true, Option.some.injEq] at hx
    subst hx
    unfold final at hml
    rw [(foldl_member_frame (tabCfg L c (tabEnv L c)) _ Mode.done false (tabCfg L c (tabEnv L c)).scc St.empty
      hm).1] at hml
    cases hml
  | false =>
    rw [hd] at hx
    rw [compileSccIn_ml_out _ (fun k hk => dfsOrder_sub (kidsT L c) (sccL L c) (fun _ _ _ hk => mem_kidsT hk) k hk)
      _ _ _ hx _ hm] at hml
    cases hml

open Classical Comp in
/-- **The collapse of the reference's `%done` run at `envD` is the table's shape `ordT`** (track L6,
under L1 at `c`): RUNAGREE (`runAgree_tab`: the table's own run returns the same `NextL`) and the
collapse answers (`doneRun_col` at `refRun_pre`). -/
theorem refCol_ordT {L : LongB FinMap} {j : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e)
    (hL1 : doneT L c = false → FinalStillT L c) {cape : Cape} {data : Noun} (hl : c.less = Sock.mk cape data)
    {nm : Nomm} (hinl : inlOf L (fun _ => false) c = some nm) {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (h1 : runLCS2 (S := CSet) (Map := TreapMap mugF) (envD tabOf L j (A 0) c) (snP L) Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) = some (nex, g1)) :
    shapeColT nex.laz cape = some (ordT L c) := by
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI hk
  obtain rfl : nm0 = nm := Option.some.inj ((inlSt_inlOf hC hk hnm0).symm.trans hinl)
  obtain ⟨hpre, hTc⟩ := refRun_pre (j := j) hC hI hT hFL hana hax hk hnm0
  obtain ⟨e, g0, he, h0⟩ := runAgree_tab (j := j) hC hI hT hk hL1 hinl h1
  obtain ⟨ord, hcol⟩ := doneRun_col hpre hTc h1 cape
  rw [hcol]
  congr 1
  unfold ordT
  rw [he, Option.bind_some]
  split
  · rename_i cape' data' hl'
    rw [hl] at hl'
    cases hl'
    rw [hinl, Option.bind_some, h0, Option.bind_some, hcol]
    rfl
  · rename_i hl'
    rw [hl] at hl'
    cases hl'

open Classical Comp in
/-- **SOFTANS IS A THEOREM under L1 at `c`** (track L6, TOTALITY): at a key `c` of a code table with
the invariants of a reached state, with `jets-hot = ~`, the soft reference answers.  `finishLFCS2_of`
at the reference's own `%done` run at `envD` (`refRun_pre`: its `RunPre` and `SoftCases`; the run
answers, `runLCS2_done_some`), at the table's shape `ordT`, which by RUNAGREE (`runAgree_tab`, L1) is
the collapse of that very run (`doneRun_col`); `CovNode` is `covNode_of_run`, `+soft-done` as in
`memFinS2_of`; at a pessimized `c` the pessimized need is the join of `+bake-need-ord` of `ordT` with
the entry before (`tabPes_kept`, `tabNn_ord`, SUREOF `tabDone_sureOf`), which covers it
(`kept_covers`), and is `OrdAlloc` (`tabOf_need_inv`).  (Track S12: at any `pes` that is `~` or the table's,
`hpes` vacuous at `~`: the finish of the same final pass at `~`, the plain straight, answers too; the old
statement, `softR` answers, is the instance at the table's `pes`, `softR_of_finish`.) -/
theorem softAns_tab {L : LongB FinMap} {j : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e)
    (hL1 : doneT L c = false → FinalStillT L c) {pes : Option (Bell × NeedOrd)}
    (hpes : pes = Option.none ∨ pes = (tabOf.pes L (A 0) c).map fun np => (c, np)) :
    ∃ cape data nm s, c.less = Sock.mk cape data ∧ inlP L j (A 0) c = some nm ∧
      finishLFCS2 (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j (A 0) c false) (snP L) TreapMap.tap nm
        (ordT L c) cape (fun n => bakeNeed n (Sock.mk cape data)) pes = some s := by
  obtain ⟨v, hv⟩ := codeOf_key hFL hk
  obtain ⟨cape, data, hl⟩ : ∃ cape data, c.less = Sock.mk cape data := by
    cases h : c.less with
    | void => exact absurd h (less_of_codeOf hana hv)
    | mk cape data => exact ⟨cape, data, rfl⟩
  obtain ⟨nm, hnm⟩ := inlSt_some hC hI hk
  have hinl := inlSt_inlOf hC hk hnm
  have hinlP : inlP L j (A 0) c = some nm := by
    show inlOf L (hotP j (A 0)) c = some nm
    rw [hotP_empty]
    exact hinl
  obtain ⟨hpre, hTc⟩ := refRun_pre (j := j) hC hI hT hFL hana hax hk hnm
  obtain ⟨nex, g1, h1⟩ := runLCS2_done_some (S := CSet) (Map := TreapMap mugF) hpre hTc
  have hcol := refCol_ordT hC hI hT hFL hana hax hk hL1 hl hinl h1
  obtain ⟨nedF, g2, h2⟩ := allocRegs_s2 h1 hcol g1.g
  have hcov := covNode_of_run h1 hcol h2
  have hent := Comp.runLCS2_done_noInto hpre hTc h1
  have hsd : ∀ u g3, coerceLazyLS nedF cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) =
      some (u, g3) → SoftDoneFin TreapMap.tap g3 nex.th.there := fun u g3 e3 =>
    softDoneFin_fin (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => Raw.tap_keys_nodup m) h1 h2 e3
      (Comp.softDone_rest (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => Raw.tap_keys_nodup m) hpre hTc
        h1 h2 hcov e3 (doneItems_of_run hpre hTc h1 _ hcol nedF g2 h2 u g3 e3) (reqNB_fin h1 h2 e3)
        (reqOA_fin h1 e3))
  have hge := (needOrdAllocRegs_ge _ g1.g nedF g2 h2).2
  have hbk : needToOrd (bakeNeed nedF c.less).1 = bakeNeedOrd (ordT L c) c.less := by
    rw [bakeNeed_ord, needOrdAllocRegs_ord _ _ _ _ h2]
  have hcape : (infoT L c.toNoun).cape = cape := by
    unfold infoT
    rw [bellN_toNoun]
    obtain ⟨less, fol⟩ := c
    cases hl
    rfl
  obtain ⟨s, hs⟩ := finishLFCS2_of (bake := fun n => bakeNeed n c.less)
    (pes := pes) hpre hTc Raw.softDoneSt_treap h1 h2 hcov hent hsd
    (fun b np hpe => by
      rcases hpes with rfl | rfl
      · cases hpe
      obtain ⟨np', hnp', hbn⟩ := Option.map_eq_some_iff.1 hpe
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbn
      refine ⟨?_, tabOf_need_inv entKeep_alloc L (A 0) c _ (tabNeed_of_pes L (A 0) hnp'),
        (fun h => by rw [hl] at h; cases h), bakeNeed_nb (fun r hr => (hge r hr).2) _⟩
      obtain ⟨p, vn, vs, henv, hkp⟩ := tabPes_kept L (A 0) hk hnp'
      show CovOrd false false np' (needToOrd (bakeNeed nedF c.less).1)
      rw [hbk, hkp, tabNn_ord hl hinl henv fun nex g1 hrun => tabDone_sureOf hC hI hT hFL hana hax hk hl henv hinl
        hrun cape, hcape]
      exact kept_covers _ p cape (canon_of_ordAlloc (SccLoop.ordAlloc_bakeNeedOrd _ _)))
  rw [hl] at hs
  exact ⟨cape, data, nm, s, hl, hinlP, hs⟩

open Comp in
/-- (track S12) **`softR` answers what the finish at the table's `pes` answers** (the converse of
`softR_finish`), at a key. -/
theorem softR_of_finish {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hk : ∃ e, FinMap.get L.code c = some e)
    (H : ∃ cape data nm, c.less = Sock.mk cape data ∧ inlP L j h c = some nm ∧
      finishLFCS2 (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) TreapMap.tap nm
        (ordT L c) cape (fun n => bakeNeed n (Sock.mk cape data)) ((tabOf.pes L h c).map fun np => (c, np)) =
        some s) :
    softR (DOf tabOf) L j h c false = some s := by
  obtain ⟨cape, data, nm, hl, hinl, hs⟩ := H
  obtain ⟨e0, he0⟩ := hk
  have hreal : realOf L.code c = some e0.nomm := by
    show (Treap.get L.code c).map (·.nomm) = _
    rw [show Treap.get L.code c = some e0 from he0]
    rfl
  rw [← hl] at hs
  unfold softR
  simp only [Bool.false_eq_true, if_false]
  split
  · rename_i cape' data' hl'
    rw [hl] at hl'
    cases hl'
    rw [hreal, Option.bind_some, show (DOf tabOf).inl L j h c = some nm from hinl, Option.bind_some]
    exact hs
  · rename_i hl'
    rw [hl] at hl'
    exact (hl' cape data rfl).elim

open Classical Comp in
/-- **`RefOptFacts` from `hD`'s `NaryFacts` at the final data `finT`** (track L6, the cache link under
L1 at `c`): at a state `st` of `W` with `jets-hot = ~`, the reference's straight at `c` IS a straight of
the final pass at the data `finT` (`FinOn.finish` at `envOn_envD`: the finish at `envD` is the finish
at `envFinT c` with the rings of `call.cole`), so `NaryFacts finT W` gives `DefFirst`, `DownPar` and
`ReadsLoop` of it; `SoftCntSt` at `envD` is `softCntSt_of` (`CovNode` by `covNode_of_run` at
`refCol_ordT`).  What `hD` does not give in the field `callee`'s context: a state of `W` whose
`long`, `jets` are the field's (the field is stated at `long`, `jets`, not at a state). -/
theorem refOptFacts_of {W : PSt → Bell → Prop} (hNF : NaryFacts finT W) {st : PSt} {b0 : Bell} (hw : W st b0)
    (hh : st.hot = A 0) (hC : CodeClosed st.long.code) (hI : InfoCalls st.long.code) (hT : TrapCalls st.long.code)
    (hFL : FlagsLoob flagsOf st.long.code) (hana : CodeAna (codeNoun flagsOf st.long.code))
    (hax : ∀ b e, FinMap.get st.long.code b = some e → NoAx0 e.nomm) {c : Bell}
    (hk : ∃ e, FinMap.get st.long.code c = some e) (hL1 : doneT st.long c = false → FinalStillT st.long c)
    (s : Straight (TreapMap mugF)) : RefOptFacts st.long st.jets (A 0) c s := by
  intro cape data nm hl hinlP hs
  have hinl : inlOf st.long (fun _ => false) c = some nm := by
    have h' : inlOf st.long (hotP st.jets (A 0)) c = some nm := hinlP
    rw [hotP_empty] at h'
    exact h'
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI hk
  obtain rfl : nm = nm0 := Option.some.inj (hinl.symm.trans (inlSt_inlOf hC hk hnm0))
  obtain ⟨hpre, hTc⟩ := refRun_pre (j := st.jets) hC hI hT hFL hana hax hk hnm0
  obtain ⟨e, he, hE⟩ := envOn_envD (j := st.jets) hC hI hT hk hL1 hinl
  have H := FinOn.of_envOn (b := c) (pes := tabOf.pes st.long (A 0) c) hE (fun _ => rfl)
  have hs' := (H.finish (S := CSet) (Map := TreapMap mugF) (snP st.long) TreapMap.tap (ordT st.long c) cape
    (fun n => bakeNeed n (Sock.mk cape data))).symm.trans hs
  have hF : finT st c { e with ring := ringOf (coleP st.jets) } nm (ordT st.long c) (tabOf.pes st.long (A 0) c) :=
    ⟨e, he, rfl, by rw [hh]; exact hinlP, rfl, by rw [hh]⟩
  obtain ⟨-, hD, hW, hR⟩ := hNF st b0 c _ nm _ _ cape data s hw hF hl hs'
  exact ⟨Raw.softCntSt_of hpre hTc fun nex g1 nedF g2 h1 h2 =>
    covNode_of_run h1 (refCol_ordT hC hI hT hFL hana hax hk hL1 hl hinl h1) h2, hD, hW, hR⟩

/-! ## L1 AT THE TABLE (track L8): `hans` and `hso` are theorems, so `FinalStillT` is

`finalStillT_frag` (track L7) asked two premises on the table's environment at the views of the state
the sweeps leave.  `hans` (TOTALITY, `tabAns`): the `%done` compile of a member answers
(`memDoneMS2_some` at `tabMem_pre`), and so does its `%must` compile (`+run-shape` by
`sweepRunTotal_of_cls` at trivial heights, the collapse by `NeedNormal`).  `hso` (MODEL FACT,
`tabSof`): at every direct call the table's masked test is the test on the whole table
(`sofT_eq`), `+run-shape`'s sure need of a member is what the first run of `cfgSof` left
(`run1_sure`: both runs sweep alike), and `+sound-far`, `+need-soft`, `+hinted` answer.  So L1 holds
at every SCC that goes through the loop of a code table with the invariants of a reached state
(`finalStillT_tab`). -/

open Comp in
/-- **The `%done` compile of a member answers wherever its run has its context** (TOTALITY):
`runLCS2_done_some`, the collapse `doneRun_col`, `+need-ord-alloc-regs` on it (`allocRegs_s2`), no
argument (`runLCS2_done_args`), `+sure-of` (`doneRun_sureOf`). -/
theorem memDoneMS2_some {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {m : MemInfo}
    (hpre : RunPre env snd true Option.none m.nm) (hT : SoftCases env m.nm) :
    ∃ od, memDoneMS2 env snd m = some od := by
  obtain ⟨nex, g1, hrun⟩ := runLCS2_done_some (S := CSet) (Map := TreapMap mugF) hpre hT
  obtain ⟨ord, hcol⟩ := doneRun_col hpre hT hrun m.cape
  obtain ⟨sur, hsur⟩ := doneRun_sureOf hpre hT hrun m.cape
  obtain ⟨nedF, g2, hal⟩ := Compiler.allocRegs_s2 hrun hcol g1.g
  obtain ⟨nm, cape, data, fuel⟩ := m
  exact ⟨_, memDoneMS2_eqP _ _ nm cape data fuel nex g1 hrun (runLCS2_done_args hrun) ord hcol nedF g2 hal sur hsur⟩

/-- **The state the sweeps leave keeps every `EntKeep` invariant** (from no entry). -/
theorem entInv_sweepsOf {B N : Type} [DecidableEq B] [DecidableEq N] {c : Cfg B N} {inv : B → N → Prop} (h : EntKeep c inv)
    {n : Nat} {st0 sl : St B N} (h0 : EntInv inv st0) (hs : sweepsOf c n st0 = some sl) : EntInv inv sl := by
  unfold sweepsOf at hs
  exact h.loop _ n (fun _ _ hp => by simp at hp) hs

open Classical Comp in
/-- **`hans` OF L1 IS A THEOREM** (TOTALITY): at the views of every state the sweeps leave, the
`%done` compile (`memDoneMS2_some` at `tabMem_pre`) and the `%must` compile (`lazeReal_some`: the
model's `+run-shape` answers, `sweepRunTotal_of_cls` at the trivial heights, and the callee needs are
normal, `needNormal_envSw`) of every member answer. -/
theorem tabAns {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) (b : Bell) :
    ∀ n sl, sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl → ∀ k ∈ sccL L b,
      ∃ od om, memDoneMS2 (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
          (viewS (tabCfg L b (tabEnv L b)) sl)) (snP L) (infoT L k) = some od ∧
        sweepM ⟨sccL L b, infoT L, envSofT L b, lazeReal (xT L)⟩ Mode.must
          (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
            (viewS (tabCfg L b (tabEnv L b)) sl)) (infoT L k) = some om := by
  intro n sl hsw k hk
  have hs : EntInv (fun _ p => OrdAlloc p) sl :=
    entInv_sweepsOf (entKeep_alloc (rT L b) (snP L) (dfsOrder (kidsT L b) (sccL L b)) (kidsT L b))
      (fun _ _ hp => by cases hp) hsw
  obtain ⟨hpre, hTc⟩ := tabMem_pre hC hI hT hFL hana hax hk (dfsOrder (kidsT L b) (sccL L b)) (kidsT L b) hs
  obtain ⟨od, hod⟩ := memDoneMS2_some hpre hTc
  refine ⟨od, ?_⟩
  have hbase := envOf_from (codeNoun flagsOf L.code) (A 0) (fun _ => Option.none) (fun _ => NeedOrd.none)
    (fun _ _ _ _ _ => false)
  have hsT := sweepRunTotal_of_cls (r := rT L b) (xs := xT L) (order := dfsOrder (kidsT L b) (sccL L b))
    (kids := kidsT L b) (inl := Compiler.inlSt L.code) (ht := fun _ => 0) (D := fun _ => True) (h := 1)
    (P := fun _ => False) (Pf := fun _ => False)
    hana rfl ⟨hbase.cod, hbase.pure, hbase.ring⟩ (nommOf_codeNoun flagsOf L.code).symm (fun _ => rfl) (above_empty _ _)
    (fun k hk => by
      obtain ⟨m, nm, cape, data, fol, rfl, rfl, hmk, hnm, hinfo⟩ := tabMem_tie hC hI hFL hana hk
      exact ⟨nm, cape, data, fol, 0, rfl, hnm, hinfo, Compiler.inlSt_noAx0 hax hnm,
        codeOf_inl_tab hC hI hT hFL hmk hnm⟩)
    (fun k _ => (shapeOKQT_hintAll _ _ _ _).2 (hintAll_of_bells _ _ (fun c _ => Or.inr ⟨trivial, Nat.zero_lt_one⟩)
      (fun c _ => Or.inr ⟨trivial, Nat.zero_lt_one⟩)))
    (envSofT_needTotal hC hI hT hFL hana b) (fun _ => NeedOrd.none) (fun _ => True)
  have hN := needNormal_envSw (r := rT L b) (xs := xT L) (order := dfsOrder (kidsT L b) (sccL L b))
    (kids := kidsT L b) (top := fun _ => NeedOrd.none)
    (fun c n h => canon_of_ordAlloc (envSofT_alloc L b c n h)) (fun k p h => canon_of_ordAlloc (hs k p h))
    (fun _ => trivial)
  have hl := lazeReal_some (mode := Mode.must) (m := infoT L k) (hsT sl trivial k hk) (fun _ => Or.inl hN)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hl
  exact ⟨_, hod, by unfold sweepM; exact congrArg (Option.map _) hp⟩

/-! ## `hso` (aim 2) -/

open Comp in
/-- A nomm whose direct callees all have a flag is `PureKnown` (so `+hinted` answers on it). -/
theorem pureKnown_of_bells (pu : Bell → Option Bool) :
    ∀ n : Nomm, (∀ c ∈ callBells n, pu c ≠ Option.none) → PureKnown pu n
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n12 _ _, _ => trivial
  | Nomm.mean _ _ _ _ _, _ => trivial
  | Nomm.n3 p, h => pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc]))
  | Nomm.n4 p, h => pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc]))
  | Nomm.n11s _ q _, h => pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))
  | Nomm.cons p q, h => ⟨pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))⟩
  | Nomm.n5 p q, h => ⟨pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))⟩
  | Nomm.n7 p q, h => ⟨pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))⟩
  | Nomm.n10 _ p q, h => ⟨pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))⟩
  | Nomm.n11d _ p q _, h => ⟨pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))⟩
  | Nomm.n6 p q r, h => ⟨pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu r (fun c hc => h c (by simp [callBells, hc]))⟩
  | Nomm.n2 _ _ Option.none, _ => trivial
  | Nomm.n2 p q (some (b, _)), h => ⟨h b (by simp [callBells]),
      pureKnown_of_bells pu p (fun c hc => h c (by simp [callBells, hc])),
      pureKnown_of_bells pu q (fun c hc => h c (by simp [callBells, hc]))⟩

open Comp in
/-- **`CallsAll` from `HintAll`**: the two visit the same direct calls with the same `sup`. -/
theorem callsAll_of_hintAll {P : Option Nomm → Nomm → Nomm → Bell → Prop} {M : Bell → Option Noun → Prop} :
    ∀ (n : Nomm) (ms : Option Nomm), HintAll (fun ms p q c _ => P ms p q c) M ms n → CallsAll P ms n
  | Nomm.n0 _, _, _ => trivial
  | Nomm.n1 _, _, _ => trivial
  | Nomm.n3 p, ms, h => callsAll_of_hintAll p ms h
  | Nomm.n4 p, ms, h => callsAll_of_hintAll p ms h
  | Nomm.n11s _ q _, ms, h => callsAll_of_hintAll q ms h
  | Nomm.cons p q, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2⟩
  | Nomm.n5 p q, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2⟩
  | Nomm.n12 p q, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2⟩
  | Nomm.n10 _ p q, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2⟩
  | Nomm.n11d _ p q _, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2⟩
  | Nomm.n7 p q, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q (some p) h.2⟩
  | Nomm.n6 p q r, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2.1,
      callsAll_of_hintAll r ms h.2.2⟩
  | Nomm.mean p _ q _ _, ms, h => ⟨callsAll_of_hintAll p ms h.2.1, callsAll_of_hintAll q ms h.2.2⟩
  | Nomm.n2 p q Option.none, ms, h => ⟨callsAll_of_hintAll p ms h.1, callsAll_of_hintAll q ms h.2⟩
  | Nomm.n2 p q (some (b, _)), ms, h => ⟨callsAll_of_hintAll p ms h.2.1, callsAll_of_hintAll q ms h.2.2, h.1⟩

/-- **The first run of the SCC of `b` leaves the sure needs of the state the sweeps leave** (an SCC
that goes through the loop): the two runs of `cfgSof` sweep alike (`cfgT_sweeps`,
`compileSccIn_sure_congr`), and the final pass with `keep` puts back the sure needs (`final_sure`). -/
theorem run1_sure (L : LongB FinMap) (b : Bell) (hd : doneT L b = false) {n : Nat} {sl : St Noun NeedOrd}
    (hsw : sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl) :
    ∃ s1, run1 L b = some s1 ∧ ∀ k, s1.sure k = sl.sure k := by
  have hsw' : sweepsOf (cfgT L b (envSofT L b)) n St.empty = some sl := hsw
  have hc2 : compileSccIn (cfgT L b (envSofT L b)) false n St.empty =
      some (final (cfgT L b (envSofT L b)) true sl) := by
    rw [compileSccIn_sweeps, hsw']; rfl
  obtain ⟨⟨s1, h1⟩, hall⟩ := compileSccIn_sure_congr
    (cfgT_sweeps L b (tabEnv L b) (sofT L b (tabEnv L b).sure)
      (sofT L b (sureIn (sccL L b) (tabEnv L b) (run1 L b))))
    (by simp) (by simp) (scc_sub_order L b _) hc2
  have h1' : run1 L b = some s1 := by
    show compileSccIn (cfgT L b (env1 L b (tabEnv L b))) (doneT L b)
      (loopFuel (cfgT L b (env1 L b (tabEnv L b))) (doneT L b)) St.empty = some s1
    rw [hd]
    exact loopFuel_spec h1
  have hent := sweepsOf_entries (cfgT L b (envSofT L b)) hsw' (scc_sub_order L b _)
  refine ⟨s1, h1', fun k => ?_⟩
  rw [hall _ s1 h1 k]
  exact final_sure _ sl (fun x hx => (hent x hx).2) k

open Classical Comp in
/-- **The two soft tests agree at one direct call of a member** (`SofAgreeAt`, at the views of the
state the sweeps leave): the table's masked test is the test on the whole table where the call's
bells are reached (`sofT_eq`); `+run-shape`'s sure need of the callee is the table's (at a member,
`run1_sure`; below, both are `tabEnv`'s); `+sound-far` answers (`soundFar_some`, the code is closed,
`sfClosed_of_bells`), and so do `+need-soft` (the callee is a key, so its sock is not void) and
`+hinted` (`pureKnown_of_bells`). -/
theorem sofAgree_tab {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hana : CodeAna (codeNoun flagsOf L.code)) {b : Bell} (hd : doneT L b = false) {n : Nat}
    {sl : St Noun NeedOrd} (hsw : sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl)
    {ms : Option Nomm} {p q : Nomm} {c : Bell}
    (hR : ∀ x, x ∈ callBells (made p ms) ∨ x ∈ callBells p ∨ x ∈ callBells q ∨ x = c →
      reachB L b x = true ∧ ∃ v, Compiler.codeOf (codeNoun flagsOf L.code) x = some v)
    (hn : NoAx0 (made p ms)) :
    SofAgreeAt (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
      (viewS (tabCfg L b (tabEnv L b)) sl)) ms p q c := by
  intro bNed _
  have hbase := envOf_from (codeNoun flagsOf L.code) (A 0) (fun _ => Option.none) (fun _ => NeedOrd.none)
    (fun _ _ _ _ _ => false)
  obtain ⟨s1, h1, hs1⟩ := run1_sure L b hd hsw
  have hsure : (if c.toNoun ∈ sccL L b then (sl.sure c.toNoun).getD NeedOrd.none else (envSofT L b).sure c) =
      sureIn (sccL L b) (tabEnv L b) (run1 L b) c := by
    unfold sureIn
    rw [h1]
    split
    · rw [Option.bind_some, hs1]
    · rfl
  have hsf : ∀ x ∈ callBells (made p ms), ∃ V, getF mugF x.toNoun (codeNoun flagsOf L.code) = some (C (A 0) V) := by
    intro x hx
    obtain ⟨v, hv⟩ := (hR x (Or.inl hx)).2
    obtain ⟨⟨V, hg, -⟩, -⟩ := codePure_of hbase hv
    exact ⟨V, hg⟩
  obtain ⟨s, hs⟩ := soundFar_some _ 3 (made p ms) (sfClosed_of_bells hana _ hn hsf) bNed
  have hpk : ∀ r : Nomm, (∀ x ∈ callBells r, x ∈ callBells p ∨ x ∈ callBells q) →
      ∃ v, hinted (Compiler.codeOf (codeNoun flagsOf L.code)) r = some v := fun r hr =>
    Option.ne_none_iff_exists'.1 (hinted_total _ r (pureKnown_of_bells _ r fun x hx => by
      obtain ⟨v, hv⟩ := (hR x (Or.inr ((hr x hx).elim Or.inl (fun h => Or.inr (Or.inl h))))).2
      rw [hv]; exact Option.some_ne_none _))
  obtain ⟨vp, hvp⟩ := hpk p (fun x hx => Or.inl hx)
  obtain ⟨vq, hvq⟩ := hpk q (fun x hx => Or.inr hx)
  obtain ⟨vc, hvc⟩ := (hR c (Or.inr (Or.inr (Or.inr rfl)))).2
  obtain ⟨ns, hns⟩ := needSoft_some bNed (sureIn (sccL L b) (tabEnv L b) (run1 L b) c) c.less
    (less_of_codeOf hana hvc)
  have hrc : ∀ x ∈ callBells (made p ms), reachB L b x = true := fun x hx => (hR x (Or.inl hx)).1
  rw [show (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
      (viewS (tabCfg L b (tabEnv L b)) sl)).sof = sofT L b (sureIn (sccL L b) (tabEnv L b) (run1 L b)) from rfl,
    sofT_eq L b _ (reachB_closed hC hI b) hrc (fun x hx => (hR x (Or.inr (Or.inl hx))).1)
      (fun x hx => (hR x (Or.inr (Or.inr (Or.inl hx)))).1) (hR c (Or.inr (Or.inr (Or.inr rfl)))).1]
  have hpu : (SccLoop.shapeEnvOf (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
      (viewS (tabCfg L b (tabEnv L b)) sl))).pure = Compiler.codeOf (codeNoun flagsOf L.code) :=
    funext hbase.cod
  have hco : (SccLoop.shapeEnvOf (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
      (viewS (tabCfg L b (tabEnv L b)) sl))).cod = Compiler.nommOf (codeNoun flagsOf L.code) :=
    (nommOf_codeNoun flagsOf L.code).symm
  have hsu : (if (SccLoop.shapeEnvOf (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
      (viewS (tabCfg L b (tabEnv L b)) sl))).jet c then NeedOrd.none
      else (SccLoop.shapeEnvOf (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
        (viewS (tabCfg L b (tabEnv L b)) sl))).sure c) = sureIn (sccL L b) (tabEnv L b) (run1 L b) c := hsure
  unfold softTest soundS sofTest
  rw [hsu, hco, hpu, hs, hvp, hvq, hns]
  show _ = some (!((soundFar (Compiler.nommOf (codeNoun flagsOf L.code)) 3 (made p ms) bNed).getD false) && _)
  rw [hs]
  cases s <;> cases ns <;> cases vp <;> cases vq <;> rfl

open Classical Comp in
/-- **`hso` OF L1 IS A THEOREM** (an SCC that goes through the loop): at the views of every state the
sweeps leave, the two soft tests agree at every direct call of every member (`sofAgree_tab`); the
call's bells are callees of the member (`calleeOf_inl`), so reached from `b` and keys of the code
table (`codeOf_inl_tab`), and the subject formula `made` has no axis `0` (`hintAll_noAx0`). -/
theorem tabSof {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) (b : Bell) (hd : doneT L b = false) :
    ∀ n sl, sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl → ∀ k ∈ sccL L b,
      Comp.CallsAll (Comp.SofAgreeAt (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
        (viewS (tabCfg L b (tabEnv L b)) sl))) Option.none (infoT L k).nm := by
  intro n sl hsw k hk
  obtain ⟨m, nm, cape, data, fol, rfl, -, hmk, hnm, hinfo⟩ := tabMem_tie hC hI hFL hana hk
  rw [hinfo]
  have hbm : Compiler.Reach L.code b m := (mem_sccL.1 hk).2.1
  have hinl := inlSt_inlOf hC hmk hnm
  have hR : ∀ x ∈ callBells nm, reachB L b x = true ∧ ∃ v, Compiler.codeOf (codeNoun flagsOf L.code) x = some v :=
    fun x hx => ⟨decide_eq_true (hbm.trans (calleeOf_reach
      (calleeOf_inl hC hI hT hinl (Or.inl (callBells_infos nm x hx))).1)),
      codeOf_inl_tab hC hI hT hFL hmk hnm x (Or.inl hx)⟩
  have hA := hintAll_noAx0 nm Option.none (Compiler.inlSt_noAx0 hax hnm) (fun s e => by cases e)
  have hE := hintAll_bells (R := fun x => x ∈ callBells nm)
    (Q' := fun ms p q c _ => SofAgreeAt (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
      (viewS (tabCfg L b (tabEnv L b)) sl)) ms p q c)
    (fun ms p q c k hm hp hq hc hn => sofAgree_tab hC hI hana hd hsw (fun x hx => by
      rcases hx with hx | hx | hx | rfl
      · exact hR x (hm x hx)
      · exact hR x (hp x hx)
      · exact hR x (hq x hx)
      · exact hR x hc) hn)
    nm Option.none (fun s e => by cases e) (fun x hx => hx) hA
  exact callsAll_of_hintAll nm Option.none hE

open Classical Comp in
/-- **L1 AT THE TABLE IS A THEOREM** (every SCC that goes through the loop), from the invariants of
the code table alone: `finalStillT_frag` with `hso` (`tabSof`) and `hans` (`tabAns`). -/
theorem finalStillT_tab {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) (b : Bell) (hd : doneT L b = false) :
    FinalStillT L b :=
  finalStillT_frag L b hC hI hT (tabSof hC hI hT hFL hana hax b hd) (tabAns hC hI hT hFL hana hax b)

/-- **`FixOK` AT `F := finT` IS A THEOREM** (track L8; until then the field `fix` of `LinkedLeft`):
`fix_finT` with L1 at every key of a `RunOr17` state whose SCC goes through the loop
(`finalStillT_tab`), the invariants of the code table read off `PGood6` as `fdata_finT_pill` reads
them. -/
theorem fixOK_finT : FixOK finT :=
  fix_finT fun st b hr _ _ hd => by
    have hg6 := runOr17_good hr
    have hg5 := hg6.good5
    obtain ⟨lib, hib⟩ := hg5.invB
    exact finalStillT_tab hg5.good4.good3.good2.closed hg5.good4.info (trapCalls_of_sites hg5.good4.sites)
      (flagsLoob_good st hg6) (codeAna_of_good hg5) (invB_noAx0 hib) b hd


open Classical Comp in
/-- **THE FIELD `callee` (at `T := tabOf`) FROM `RefOptFacts`** (track L5; track L6: SOFTANS
discharged, `softAns_tab`): `callee_of` at a code table with the invariants of a reached state and
`jets-hot = ~`, NEEDNEW `needNew_tab`, REFANS `refS_some_of_softR` of SOFTANS (`softAns_tab`, at a bell
with a table need, a key by `tabNeed_key`), OPTTOT `optTotal_refS` of `RefOptFacts`.  Until track L8
also L1 (`FinalStillT`) at the keys `b` reaches whose SCC goes through the loop: now the theorem
`finalStillT_tab` from the same invariants.  What is left: `RefOptFacts`. -/
theorem callee_tab {long : LongB FinMap} {jets : Noun} {b : Bell} {m : Bool}
    (hC : CodeClosed long.code) (hI : InfoCalls long.code) (hT : TrapCalls long.code)
    (hFL : FlagsLoob flagsOf long.code) (hana : CodeAna (codeNoun flagsOf long.code))
    (hax : ∀ b e, FinMap.get long.code b = some e → NoAx0 e.nomm)
    (hN : ∀ c s, Compiler.Reach long.code b c → refS (DOf tabOf) long jets (A 0) c false = some s →
      RefOptFacts long jets (A 0) c s) :
    Comp.CalleeNeeds ((DOf tabOf).env long jets (A 0) b m) (refN ArP (refS (DOf tabOf)) long jets (A 0)) :=
  callee_of (fun c nd hr hn => by
      have hk := tabNeed_key long (A 0) hn
      obtain ⟨cape, data, nm, s, H⟩ := softAns_tab (j := jets) hC hI hT hFL hana hax hk
        (finalStillT_tab hC hI hT hFL hana hax c) (Or.inr rfl)
      exact refS_some_of_softR (softR_of_finish hk ⟨cape, data, nm, H⟩))
    (fun c s hr hs => optTotal_refS hs (hN c s hr hs))
    (fun c nd s _ hn hp hs => needNew_tab hC hI hT hFL hana hax c nd s hn hp hs)

#check @refCol_ordT
#check @refOptFacts_of

#check @tabNn_ord
#check @tabPes_kept
#check @tabNeed_key
#check @softAns_tab
#check @softR_of_finish
#check @callee_tab
#check @tabMem_pre
#check @memDoneMS2_some
#check @tabAns
#check @run1_sure
#check @sofAgree_tab
#check @tabSof
#check @finalStillT_tab

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.kidsL_kidsOf
#check @Formalization.SkaModel.Glue.below_of_member
#check @Formalization.SkaModel.Glue.loopEnvIs_of
#check @Formalization.SkaModel.Glue.loopEnvIs_pill
#check @Formalization.SkaModel.Glue.calleeOf_member
#check @Formalization.SkaModel.Glue.envView_tab_at
#check @Formalization.SkaModel.Glue.doneAgree
#check @Formalization.SkaModel.Glue.finOn_view
#print axioms Formalization.SkaModel.Glue.finOn_view
#check @Formalization.SkaModel.Glue.fdata_finT_of
#print axioms Formalization.SkaModel.Glue.fdata_finT_of
#check @Formalization.SkaModel.Glue.envFinT_gate
#check @Formalization.SkaModel.Glue.tabPes_gate
#check @Formalization.SkaModel.Glue.tabSt_gate
#check @Formalization.SkaModel.Glue.doneRun_sureOf
#check @Formalization.SkaModel.Glue.fdata_finT_pill
#check @Formalization.SkaModel.Glue.foldl_member_frame
#check @Formalization.SkaModel.Glue.finPes_member
#check @Formalization.SkaModel.Glue.sccL_nodup
#check @Formalization.SkaModel.Glue.finEv_foldl_member
#check @Formalization.SkaModel.Glue.evNeed_compileSccIn
#check @Formalization.SkaModel.Glue.tabNeed_of_pes
#check @Formalization.SkaModel.Glue.optimizeP_need
#check @Formalization.SkaModel.Glue.callee_of
#print axioms Formalization.SkaModel.Glue.callee_of
#check @Formalization.SkaModel.Glue.tabEv
#check @Formalization.SkaModel.Glue.tabNeed_nn
#check @Formalization.SkaModel.Glue.softR_of_refS
#check @Formalization.SkaModel.Glue.refS_need
#check @Formalization.SkaModel.Glue.needNew_of
#check @Formalization.SkaModel.Glue.tabDone_sureOf
#check @Formalization.SkaModel.Glue.needNew_tab
#check @Formalization.SkaModel.Glue.finEv_foldl_mem
#print axioms Formalization.SkaModel.Glue.needNew_tab
#check @Formalization.SkaModel.Glue.refS_some_of_softR
#check @Formalization.SkaModel.Glue.RefOptFacts
#check @Formalization.SkaModel.Glue.optTotal_refS
#check @Formalization.SkaModel.Glue.callee_tab
#print axioms Formalization.SkaModel.Glue.optTotal_refS
#print axioms Formalization.SkaModel.Glue.callee_tab
#print axioms Formalization.SkaModel.Glue.envFinT_gate
#print axioms Formalization.SkaModel.Glue.tabPes_gate
#print axioms Formalization.SkaModel.Glue.fdata_finT_pill
#check @Formalization.SkaModel.Glue.cfgAgree_rTab
#print axioms Formalization.SkaModel.Glue.doneAgree
#check @Formalization.SkaModel.Glue.finT_gate_need
#print axioms Formalization.SkaModel.Glue.finT_gate_need
#check @Formalization.SkaModel.Glue.fix_gate_sof
#print axioms Formalization.SkaModel.Glue.fix_gate_sof
#print axioms Formalization.SkaModel.Glue.loopEnvIs_pill
#print axioms Formalization.SkaModel.Glue.kidsL_kidsOf
#check @Formalization.SkaModel.Glue.compRealS2_noRing
#check @Formalization.SkaModel.Glue.cfgRealSS2_noRing
#check @Formalization.SkaModel.Glue.runLCS2_noRing_nex
#check @Formalization.SkaModel.Glue.doneT_key
#check @Formalization.SkaModel.Glue.tabPes_done
#check @Formalization.SkaModel.Glue.oneFData_finT
#check @Formalization.SkaModel.Glue.inlOf_key
#check @Formalization.SkaModel.Glue.fix_finT
#print axioms Formalization.SkaModel.Glue.oneFData_finT
#print axioms Formalization.SkaModel.Glue.fix_finT
#print axioms Formalization.SkaModel.Glue.cfgRealSS2_noRing
#print axioms Formalization.SkaModel.Glue.runAgree_tab
#print axioms Formalization.SkaModel.Glue.softAns_tab
#print axioms Formalization.SkaModel.Glue.tabNeed_key
#print axioms Formalization.SkaModel.Glue.refOptFacts_of
#check @Formalization.SkaModel.Glue.finalStillT_tab
#print axioms Formalization.SkaModel.Glue.tabMem_pre
#print axioms Formalization.SkaModel.Glue.doneRun_sureOf
#print axioms Formalization.SkaModel.Glue.memDoneMS2_some
#print axioms Formalization.SkaModel.Glue.tabAns
#print axioms Formalization.SkaModel.Glue.run1_sure
#print axioms Formalization.SkaModel.Glue.sofAgree_tab
#print axioms Formalization.SkaModel.Glue.tabSof
#print axioms Formalization.SkaModel.Glue.finalStillT_tab
#print axioms Formalization.SkaModel.Glue.fixOK_finT
