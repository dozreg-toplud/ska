import lemmas.Glue.LeavesOfM2
import lemmas.Glue.Answers17
import lemmas.Glue.SccLeaf
import lemmas.Ska.CompRingSoft
import lemmas.Compiler.CompCovNode

/-!
# The leaf `ans` (`OneAnsT`, M2.4) as a theorem (track T1, 2026-12-07)

`OneAnsT L COLE h b` (`Glue/GateTableLeaves.lean`) asks three things of the model's `%done`
compile of a one-bell callee `b` at the table's environment `envFinT L b` with the rings of
`call.cole`: (1) the run answers, (2) its sure need and its need are the table's (the table runs with
NO ring), (3) the finisher `finishLFCS2` answers.  Here:

* **`ringBlindDone`** (2): a ring changes neither the need nor the sure need of the `%done` compile:
  `memDoneMS2 env = memDoneMS2 env.noRing`, from the simulation of track R2 (`Comp.runLCS2_ssim`,
  `Comp.needOrdAllocRegs_sim`): the two runs return the same `NextL`, the two register
  allocations the same need.  Proved, so not executed.
* `envFinT_ring`: at a `doneT` bell, `envFinT` with the rings of `COLE` IS the `%done` environment
  `envDoneS2` of a one-member configuration at the empty state, so the members' lemmas apply
  (`doneRun_pre`, `Compiler.memFinS2_of_items`).
* `DoneItemsRun`: W26's item (`Comp.SoftRest`, `last`'s empty body, through
  `Compiler.DoneItems`), closed: at every `%done` run from the empty state with `RunPre` and
  `SoftCases`.  The members' `DoneRunTotal` asks the same (`doneRunTotal_of_items`).
* **`oneAnsT_tab`**: `OneAnsT` from state facts of the code table and `DoneItemsRun`.  (1) is
  `Comp.runLCS2_done_some` at `doneRun_pre`; the collapse and `+sure-of` answer by `GInv` of the
  run's result at the class `OneCls` (`oneRun_ginv`); (3) is `Compiler.memFinS2_of_items`.
* **`finRestAns`**: the field `ans` of `FinRest` at a `PGood6` state with `jets-hot = ~`.

The file imports neither `Glue/SccFinalTab.lean` nor anything above it, so `leaves_of_rest` there
can read `finRestAns` in place of the field.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## A ring changes no need and no sure need -/

open Comp in
/-- **The `%done` compile does not see the rings** (the statement the docstring of `OneAnsT` said no
lemma gave): the need and the sure need `memDoneMS2` returns at an environment are those it returns
with every ring dropped. -/
def RingBlindDone : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (m : MemInfo), memDoneMS2 env snd m = memDoneMS2 env.noRing snd m

open Comp in
/-- **`RingBlindDone` is a theorem**: `runLCS2_ssim` (the two runs return the same `NextL`, their
states related by the rings) and `needOrdAllocRegs_sim` (the same need). -/
theorem ringBlindDone : RingBlindDone := by
  intro env snd m
  have hc := callRel_rings env
  have h0 : GenSfRel (Map := TreapMap mugF) (BRing env.rings fun _ => Option.none) env.ring
      (GenSf.ofGen gen0) (GenSf.ofGen gen0) :=
    ⟨genRel_gen0, (fun k => by
      show HoonMap.get (HoonMap.empty : TreapMap mugF SoftCall) k =
        (HoonMap.get (HoonMap.empty : TreapMap mugF SoftCall) k).map stripS
      rw [HoonMap.get_empty]; rfl), (fun k c h => by
      have h' : HoonMap.get (HoonMap.empty : TreapMap mugF SoftCall) k = some c := h
      rw [HoonMap.get_empty] at h'; cases h')⟩
  have h1 := runLCS2_ssim (S := CSet) env hc snd m.nm Option.none CGoalL.done [] _ _ h0
  unfold memDoneMS2
  generalize runLCS2 env snd Option.none m.nm (CGoalL.done : CGoalL CSet) []
    (GenSf.ofGen (gen0 : Comp.Gen (TreapMap mugF))) = r1 at h1 ⊢
  generalize runLCS2 env.noRing snd Option.none m.nm (CGoalL.done : CGoalL CSet) []
    (GenSf.ofGen (gen0 : Comp.Gen (TreapMap mugF))) = r0 at h1 ⊢
  rcases r1 with _ | ⟨nex, s1⟩ <;> rcases r0 with _ | ⟨nex0, s1'⟩
  · rfl
  · exact h1.elim
  · exact h1.elim
  obtain ⟨rfl, hs1⟩ := h1
  simp only [Option.bind_some]
  split
  · rfl
  cases shapeColT nex.laz m.cape with
  | none => rfl
  | some ord =>
    simp only [Option.bind_some]
    have h2 := needOrdAllocRegs_sim (B := BRing env.rings fun _ => Option.none) ord s1.g s1'.g hs1.g
    generalize needOrdAllocRegs ord s1.g = q1 at h2 ⊢
    generalize needOrdAllocRegs ord s1'.g = q0 at h2 ⊢
    rcases q1 with _ | ⟨nf, g2⟩ <;> rcases q0 with _ | ⟨nf0, g2'⟩
    · rfl
    · exact h2.elim
    · exact h2.elim
    obtain ⟨rfl, -⟩ := h2
    rfl

#check @RingBlindDone
#check @ringBlindDone

/-! ## The environment of a one-bell compile is a `%done` environment -/

/-- The table's base environment has no ring. -/
theorem tabEnv_ring (L : LongB FinMap) (b : Bell) : (tabEnv L b).ring = fun _ => Option.none := by
  funext c
  show ringOf (A 0) c = Option.none
  unfold ringOf
  cases e : getF mugF c.toNoun (A 0) with
  | none => rfl
  | some v =>
    have hv : A 0 = v := by simpa [getF] using e
    subst hv; rfl

/-- **The one-member configuration of a `doneT` bell** at an environment `E` (the views are those
of the empty state, so `order`, `kids` and `laze` are not read). -/
noncomputable def oneCfg (L : LongB FinMap) (b : Bell) (E : Comp.CallEnv) : RealCfg :=
  ⟨sccL L b, infoT L, E, lazeReal (xT L)⟩

/-- **At a `doneT` bell, `envFinT` with the rings of `COLE` is `envDoneS2` of the one-member
configuration at the empty state**, the outside environment `envSofT` with those rings. -/
theorem envFinT_ring (L : LongB FinMap) (h COLE : Noun) {b : Bell} (hd : doneT L b = true)
    (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun) :
    ∃ e, envFinT L b = some e ∧
      ({ e with ring := ringOf COLE } : Comp.CallEnv) =
        Compiler.envDoneS2 (oneCfg L b { envSofT L b with ring := ringOf COLE }) snd order kids St.empty ∧
      ({ e with ring := ringOf COLE } : Comp.CallEnv).noRing = e := by
  refine ⟨_, (tabOf_done L h hd).2.1, rfl, ?_⟩
  show ({ envView (envSofT L b) (sccL L b) (fun _ => NeedOrd.none) (fun _ => NeedOrd.none) with
    ring := fun _ => Option.none } : Comp.CallEnv) = _
  have hr : (envView (envSofT L b) (sccL L b) (fun _ => NeedOrd.none) (fun _ => NeedOrd.none)).ring =
      fun _ => Option.none := tabEnv_ring L b
  rw [← hr]

/-! ## W26's item, closed -/

open Comp in
/-- **W26's item in closed form** (`Comp.SoftRest`: `last`'s empty body at every entry where
`+soft-done` starts, as `Compiler.DoneItems` asks it): at every `%done` run from the empty state
with `RunPre` and `SoftCases`, at every cape.  EXECUTED by W21 (the 163 entries of the corpus).  It
gives the members' `DoneRunTotal` (`doneRunTotal_of_items`, whose premise `h` is this at
`envDoneS2`) and `OneAnsT` (`oneAnsT_tab`). -/
def DoneItemsRun : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (cape : Cape) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)), RunPre env snd true Option.none nm → SoftCases env nm →
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) →
    Compiler.DoneItems cape nex g1

#check @DoneItemsRun

/-! ## `OneAnsT` -/

/-- The sock of a key of the code table is not void (`CodeAna`'s last conjunct). -/
theorem less_of_codeOf {CODE : Noun} (hana : CodeAna CODE) {c : Bell} {v : Bool}
    (hv : Compiler.codeOf CODE c = some v) : c.less ≠ Sock.void := by
  unfold Compiler.codeOf at hv
  split at hv
  · rename_i V hg
    obtain ⟨-, -, -, -, hl⟩ := hana c V hg
    exact hl
  · cases hv

open Comp in
/-- **THE LEAF `ans` (`OneAnsT`, M2.4) IS A THEOREM** from state facts of the code table and W26's
item `DoneItemsRun`: at a bell of `sccs.cache` alone in its SCC with no self call (`doneT`), the
model's `%done` compile at the table's environment with the rings of `call.cole` answers, with the
table's sure need, and the finisher answers with the table's need.
* the run: `runLCS2_done_some` at `doneRun_pre` (the environment is a `%done` one, `envFinT_ring`;
  the callees and traps are below `b`, where the environment reads the table, `tabNeed_inl`);
* `+shape-collapse` and `+sure-of`: `GInv` of the run's result (`oneRun_ginv` at `oneTab_facts`; the
  class `OneCls` is `oneCls_of_states`);
* the table's need and sure need: the table's compile is the same with no ring (`ringBlindDone`);
* the finisher: `Compiler.memFinS2_of_items` with `DoneItemsRun`, its need `finishLFCS2_need`. -/
theorem oneAnsT_tab {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {JETS COLE h : Noun}
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hW : DoneItemsRun) {b : Bell} (hb : InSc sc b) (hd : doneT L b = true) :
    OneAnsT L COLE h b := by
  obtain ⟨S, hbs⟩ := hb
  have hd1 : sccL L b = [b.toNoun] := by
    have hd' := hd
    unfold doneT at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    exact hd'.1
  have hbk : ∃ eb, FinMap.get L.code b = some eb :=
    (mem_sccL.1 (show b.toNoun ∈ sccL L b by rw [hd1]; exact List.mem_singleton.2 rfl)).1
  obtain ⟨nm, hn⟩ := inlSt_some hC hI hbk
  have hn' := inlSt_inlOf hC hbk hn
  -- the sock
  obtain ⟨v, hv⟩ := codeOf_key hFL hbk
  obtain ⟨- | ⟨cape, DATA⟩, FOL⟩ := b
  · exact absurd rfl (less_of_codeOf hana hv)
  -- the environment
  let CODE := codeNoun flagsOf L.code
  let E := ({ envSofT L ⟨Sock.mk cape DATA, FOL⟩ with ring := ringOf COLE } : CallEnv)
  let r := oneCfg L ⟨Sock.mk cape DATA, FOL⟩ E
  obtain ⟨e, he, heq, hnr⟩ := envFinT_ring L h COLE hd (sfSnd CODE) [] (fun _ => [])
  have hst := (tabOf_done L h hd).1
  -- the run's context: `doneRun_pre`
  have hef : EnvFrom r.env CODE COLE := envFrom_fin (b := ⟨Sock.mk cape DATA, FOL⟩) (e := envSofT L ⟨Sock.mk cape DATA, FOL⟩) COLE rfl rfl
  have hbelow : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → (tabSrc L).below ⟨Sock.mk cape DATA, FOL⟩ c = true := by
    intro c hc
    rcases (calleeOf_inl hC hI hT hn' (hc.imp (callBells_infos nm c) id)).1 with ⟨-, h2⟩ | h2
    · rw [hd] at h2; cases h2
    · exact h2
  have henv : ∀ c n, r.env.need c = some n → OrdAlloc n := by
    intro c n hc
    by_cases hbc : (tabSrc L).below ⟨Sock.mk cape DATA, FOL⟩ c = true
    · have e1 := (envT_need (tabSrc L) (rkT L) ⟨Sock.mk cape DATA, FOL⟩ c hbc).1
      have e2 : r.env.need c = (tabEnv L ⟨Sock.mk cape DATA, FOL⟩).need c := rfl
      rw [e2, show tabEnv L ⟨Sock.mk cape DATA, FOL⟩ = envT (tabSrc L) (rkT L) ⟨Sock.mk cape DATA, FOL⟩ from rfl,
        e1] at hc
      exact envTab_need_alloc L COLE h (fun _ _ _ _ _ => false) c n hc
    · have e2 : r.env.need c = Option.none := by
        show (if (tabSrc L).below ⟨Sock.mk cape DATA, FOL⟩ c then _ else Option.none) = Option.none
        rw [if_neg hbc]
      rw [e2] at hc; cases hc
  have hs0 : EntInv (fun _ p => OrdAlloc p) (St.empty : St Noun NeedOrd) := fun k p hk => by cases hk
  have hneed : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → c.toNoun ∉ r.scc → ∃ nb, r.env.need c = some nb := by
    intro c hc _
    have e1 := (envT_need (tabSrc L) (rkT L) ⟨Sock.mk cape DATA, FOL⟩ c (hbelow c hc)).1
    have e2 : r.env.need c = (tabEnv L ⟨Sock.mk cape DATA, FOL⟩).need c := rfl
    rw [e2, show tabEnv L ⟨Sock.mk cape DATA, FOL⟩ = envT (tabSrc L) (rkT L) ⟨Sock.mk cape DATA, FOL⟩ from rfl, e1]
    exact tabNeed_inl (h := h) hC hI hT hbk hn c (hc.imp (callBells_infos nm c) id)
  obtain ⟨hpre, hTc⟩ := doneRun_pre (r := r) (order := []) (kids := fun _ => []) hana hef henv hs0
    (inlSt_noAx0 hax hn) (codeOf_inl_tab hC hI hT hFL hbk hn) hneed
  rw [← heq] at hpre hTc
  -- (1) the run answers
  obtain ⟨nex, g1, hrun⟩ := runLCS2_done_some (S := CSet) (Map := TreapMap mugF) hpre hTc
  -- `GInv` of its result, at the class
  obtain ⟨ht, hR, hS⟩ := htRank_of (L := L) hC hsi
  obtain ⟨-, -, hcole, hstat⟩ := oneTab_facts (h := h) hcm (fun _ _ _ _ _ => false) hC hI hT hFL hsi hcl hR hS
    (D := InSc sc) (fun c hc => hc) hbs (Classical.choose_spec hbk) hd hst he hn
    (oneCls_of_states hC hI hT hax hbk e nm he hn)
  have hG := oneRun_ginv hana hring hcs hcole hstat hrun
  obtain ⟨ord, hcol⟩ := Option.isSome_iff_exists.1 (shapeColT_some_s2 hrun hG cape)
  obtain ⟨sur, hsur⟩ := sureOf_some_ginv hG cape
  obtain ⟨nedF, g2, hal⟩ := Compiler.allocRegs_s2 hrun hcol g1.g
  -- (2) the table's compile is the same with no ring
  have hinfo : infoT L (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩) = ⟨nm, cape, DATA, 0⟩ := by
    unfold infoT
    rw [bellN_toNoun]
    simp only [hn']
    rfl
  have hmd : memDoneMS2 e (snP L) (infoT L (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩)) =
      some ⟨needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1, sur⟩ := by
    rw [← hnr, ← ringBlindDone, hinfo]
    exact memDoneMS2_eqP _ _ nm cape DATA 0 nex g1 hrun (runLCS2_done_args hrun) ord hcol nedF g2 hal sur hsur
  have hneedT := (tabOf_done L h hd).2.2.1
  have hsureT := (tabOf_done L h hd).2.2.2
  have heE : envView (envSofT L ⟨Sock.mk cape DATA, FOL⟩) (sccL L ⟨Sock.mk cape DATA, FOL⟩) (fun _ => NeedOrd.none)
      (fun _ => NeedOrd.none) = e := Option.some.inj ((tabOf_done L h hd).2.1.symm.trans he)
  rw [heE, hmd] at hneedT hsureT
  simp only [Option.getD_some] at hneedT hsureT
  -- (3) the finisher
  have hrun' := hrun
  rw [heq] at hrun'
  rw [heq] at hpre hTc
  have hfin := (Compiler.memFinS2_of_items (b := Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩) (DATA := DATA) (FOL := FOL)
    hrun' hpre hTc hs0 (hW _ _ nm cape nex g1 hpre hTc hrun') ord hcol nedF g2 hal).1
  rw [← heq] at hfin
  refine ⟨cape, DATA, FOL, e, nm, nex, g1, rfl, he, hn, hrun, by rw [hsureT]; exact hsur, fun ord' hcol' => ?_⟩
  rw [hcol] at hcol'
  cases hcol'
  obtain ⟨st, hst'⟩ := hfin
  refine ⟨st, hst', ?_⟩
  rw [hneedT, finishLFCS2_need _ _ _ nm ord cape _ nex g1 hrun nedF g2 hal st hst']

#check @oneAnsT_tab

/-- **THE FIELD `ans` OF `FinRest`** (the leaf `TableLeaves.ans`) at a `PGood6` state with
`jets-hot = ~`, at its `sccs.cache` `sc` and the state's `call.cole`: `oneAnsT_tab`, the state facts
read off the invariant (`codeAna_of_good`, `gateSt_good`, `rinOk_cole17`, `invB_noAx0`, ...).  So
the field, at both classes of pairs where `LinkedLeft` asks `FinRest` (`rest`, `finRest`), asks
nothing beyond `DoneItemsRun`. -/
theorem finRestAns {st : PSt} {sc : FinMap Bell (FinMap Bell Unit)} {COLE : Noun}
    (hg6 : PGood6 OptTotal { st with cache := { st.cache with sccs := sc } }) (hh : st.hot = A 0)
    (h190 : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (hW : DoneItemsRun) :
    ∀ b, InSc sc b → doneT st.long b = true → OneAnsT st.long COLE (A 0) b := by
  have hg5 := hg6.good5
  obtain ⟨lib, hib⟩ := hg5.invB
  obtain ⟨-, hcm⟩ := gateSt_good hg6 hh h190
  intro b hb hd
  exact oneAnsT_tab (codeAna_of_good hg5) h190 hcm (fun c => rinOk_cole17 hg6 h190 c)
    hg5.good4.good3.good2.closed hg5.good4.info (trapCalls_of_sites hg5.good4.sites)
    (flagsLoob_good _ hg6) (invB_noAx0 hib) hg5.sccsIs hg5.sccsClosed hW hb hd

#check @finRestAns

end Glue
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Glue.ringBlindDone
#print axioms Formalization.SkaModel.Glue.oneAnsT_tab
#print axioms Formalization.SkaModel.Glue.finRestAns
