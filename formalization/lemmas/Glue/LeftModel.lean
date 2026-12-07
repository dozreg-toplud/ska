import lemmas.Glue.Linked17
import lemmas.Compiler.CompSccLoopKids
import lemmas.Compiler.CompSccLoopClose
import lemmas.Compiler.CompSccOfMissEnc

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

/-! ## `loop.fdata` at `F := finT`, from VIEWS and PES (track L3) -/

open Classical Comp in
/-- **THE FIELD `loop.fdata` AT `F := finT`, FROM THE LEAVES VIEWS AND PES** (track L3, on the field
restated with `Comp.FinOn`): at a member `b'` that the gate's final pass compiles on the state
`pre.foldl doneStep sw` (after the sweeps `sw`), `finT` admits the table's environment
`env' := { e with ring := .. }` (`envFinT L b' = some e`), and `env'` agrees with the gate's where
the final pass reads it.
* the agreement: `finOn_view` at the views of that state, since `e` IS the table's view environment
  at those views (`hV`);
* `inlP`: the member's nomm of `infoT` is `+inlined`'s (`inlSt_some`, `inlSt_inlOf`, `jets-hot = ~`);
* `ord = ordT`: the run at the gate's environment is the run at `env'` (`runLCS2_congr_sof`), whose
  `NextL` is that of the run at `e` with no ring (`runLCS2_noRing_nex`, `tabEnv_ring`);
* `pes`: the leaf `hP`; the key: the member is in the SCC.
The two leaves (M): VIEWS (`hV`: the table's `envFinT` of the member is the view environment of the
gate's state; route: `cfgAgree_rTab` and `sweepsOf_congr`, `sweepsOf_fuel` give the table's sweeps
`sl = sw`; the final pass's fold over `pre` is the table's (`member_congr`); `member` records at `b'`
the views of that state in `rd`, which later members do not touch, so `TabSrc.views` at `b'` are
those views; and `envSofT L b' = envSofT L b`, `sccL L b' = sccL L b` from `tabSrc_scc`), and PES
(`hP`: the finish `pesOf` at that state is `finPes` of the table's final state at `b'`, the record
of the same `member` step). -/
theorem fdata_finT_of {st : PSt} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {b : Bell}
    {kids : Noun → List Noun} (hcole : coleP st.jets = COLE) (hh : st.hot = A 0)
    (hC : CodeClosed st.long.code) (hI : InfoCalls st.long.code) (hT : TrapCalls st.long.code)
    (hd : doneT st.long b = false)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb)
    (hV : ∀ n sw pre post (b' : Bell),
      sweepsOf (cfgRealSS2 (rTab st.long COLE sof b) (xT st.long) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
        n St.empty = some sw →
      sccL st.long b = pre ++ b'.toNoun :: post →
      envFinT st.long b' = some (envView (envSofT st.long b) (sccL st.long b)
        (viewN (fun _ => NeedOrd.none) (pre.foldl (doneStep (rTab st.long COLE sof b) (xT st.long) (snP st.long)
          (dfsOrder kids (sccL st.long b)) kids) sw))
        (viewS (cfgRealS2 (rTab st.long COLE sof b) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
          (pre.foldl (doneStep (rTab st.long COLE sof b) (xT st.long) (snP st.long)
            (dfsOrder kids (sccL st.long b)) kids) sw))))
    (hP : ∀ n sw pre post (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (ord : NeedOrd) (pes : Option NeedOrd),
      sweepsOf (cfgRealSS2 (rTab st.long COLE sof b) (xT st.long) (snP st.long) (dfsOrder kids (sccL st.long b)) kids)
        n St.empty = some sw →
      sccL st.long b = pre ++ C (C cape.toNoun DATA) FOL :: post →
      FinAt { rTab st.long COLE sof b with laze := lazeReal (xT st.long) } (snP st.long) (dfsOrder kids (sccL st.long b))
        kids (pre.foldl (doneStep (rTab st.long COLE sof b) (xT st.long) (snP st.long)
          (dfsOrder kids (sccL st.long b)) kids) sw) (C (C cape.toNoun DATA) FOL) cape DATA nm ord pes →
      pes = tabOf.pes st.long st.hot ⟨Sock.mk cape DATA, FOL⟩) :
    FDataOK finT st (rTab st.long COLE sof b) (xT st.long) (dfsOrder kids (sccL st.long b)) kids St.empty := by
  intro n sw pre post cape DATA FOL nm ord pes hsw hsplit hat
  have hpes := hP n sw pre post cape DATA FOL nm ord pes hsw hsplit hat
  obtain ⟨fuel, nex, g1, nedF, g2, hinfo, hrun, hcol, -, -⟩ := hat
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
  have he := hV n sw pre post _ hsw hsplit'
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
