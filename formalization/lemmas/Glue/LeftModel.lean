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

Nothing here edits `Glue/Linked17.lean`.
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
      (pes ≠ none → env.ring b = ringOf (coleP st.jets) b) ∧
      Comp.EnvOn false env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
        (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) nm ∧
      ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c := by
  intro st b env nm ord pes hr hX hF
  have g4 := (runOr17_good hr).good5.good4
  have hbk : ∃ e, FinMap.get st.long.code b = some e := by
    obtain ⟨-, -, -, hinl, -, -⟩ := hF
    exact inlOf_key hinl
  obtain ⟨s, hs⟩ := tabSt_some st.long b
  exact tabOf_fix st b hs (mem_sccL.2 ⟨hbk, Compiler.Reach.refl b, Compiler.Reach.refl b⟩) (hL1 st b hr hX hbk)
    env nm ord pes hF g4.good3.good2.closed g4.info (trapCalls_of_sites g4.sites)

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

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.kidsL_kidsOf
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
