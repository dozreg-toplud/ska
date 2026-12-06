import lemmas.Ska.RawStCases

/-!
# The run with hints over `CM` meets its post; `RunLUSt` (track O13)

`runLCH` is the case texts of `RawStCases.lean` at the identity lift (`liftOK_id`), with
`collapseLazyAtomL` (`colOK_M`), `kerf` (`kerfOK_M`), the `%6` tail `finM` (`finOK_M`); its own
cases: `%2` (`callLM`: `callL`, and `callDM` with `mono` `&`) and `%mean` (`post_meanH`).

* `hr_collapseLazyAtomL`, `colOK_M`; `OSt.emitP` (`+emit` of any block whose jumps fit);
  `o_monoTryLoop`, `o_monoBlocks` (the call blocks with `mono` `&`).
* `o_folTail` (the formula's run or `pure`, `+past`, the subject's run, `+copy`), `post_dropCall`,
  `post_callPathL`, `post_callPathDM`, `post_callL`, `post_callDM`, **`post_callLM`**.
* `post_meanH`; **`runOK_runLCH`**; **`runLUSt`** (`RunLUSt` of `StInvStraight.lean` holds);
  **`stInv_finishLUCH`** (`finishLUCH_stInv` without its premise).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`+collapse-lazy-atom` over `CM`**: the block it answers is the goal's target or new. -/
theorem hr_collapseLazyAtomL {A T : Nat → Prop} (B : Nat) (nex : NextL S) :
    GTrip id T A (fun g => JFit g nex.th ∧ B ≤ g.bo) (collapseLazyAtomL nex : CM Map (Option (Nat × Nat)))
      (fun x g => ∀ r o, x = some (r, o) → JFit g (jmp0 o) ∧ (o = nex.th.there ∨ B ≤ o)) := by
  unfold collapseLazyAtomL
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha]; exact GTrip.fail
  rw [if_neg ha]
  have ha' : nex.th.args = [] := Decidable.of_not_not ha
  refine GTrip.ite' _ (GTrip.pure' fun s h r o e => by cases e) ?_
  refine GTrip.conseq (P := fun g => JFit g (jmp0 nex.th.there) ∧ B ≤ g.bo) ?_
    (fun s h => ⟨jfit_jmp0 h.1 ha', h.2⟩) (fun _ _ h => h)
  refine GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_sureRequireLook _))
    (fun s s' F h => ⟨h.1.fr F, Nat.le_trans h.2 F.bo⟩)) fun ned => ?_
  refine GTrip.bind' (hr_collapseHead B ned nex.th.there) fun x => ?_
  rcases x with ⟨r, there⟩
  have st : ∀ g g' : Comp.Gen Map, Fr T g g' → (JFit g (jmp0 there) ∧ (there = nex.th.there ∨ B ≤ there)) →
      (JFit g' (jmp0 there) ∧ (there = nex.th.there ∨ B ≤ there)) := fun s s' F h => ⟨h.1.fr F, h.2⟩
  refine GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.get') st) fun g => ?_
  refine GTrip.ite' _ (GTrip.pure' fun g h r' o' e => by cases e; exact h) ?_
  exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_walkLazy (fun _ _ => qm_collapseGate _ _ _ _) _ _)) st) fun _ =>
    GTrip.pure' fun g h r' o' e => by cases e; exact h

theorem colOK_M : ColOK id (collapseLazyAtomL (Map := Map) (S := S)) := by
  intro goal g0 nx s s' a O J e
  obtain ⟨O', F, Q⟩ := O.trip (π := id) (hr_collapseLazyAtomL (T := OT g0 goal) (A := GEnt goal) g0.bo nx)
    ⟨J.1, O.fr.bo⟩ e
  refine ⟨O', F, fun r o ha => ?_⟩
  obtain ⟨j, ho⟩ := Q r o ha
  refine ⟨j, rfl, ?_⟩
  rcases ho with ho | ho
  · rw [ho]; exact J.2.2
  · exact Or.inr ho

/-- **`+emit` in the outer frame of any block** whose jumps fit and go into the frame (a two-way
end passes nothing): the block is at the new label `g.bo`. -/
theorem OSt.emitP {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {b : Blob} {o : Nat} (O : OSt goal g0 g)
    (hj : ∀ j ∈ finJumps b.fin, JFit g j ∧ OT g0 goal j.there)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = [])
    (e : (Comp.emit b : CM Map Nat) g = some (o, g')) :
    OSt goal g0 g' ∧ Fr (OT g0 goal) g g' ∧ HoonMap.get g'.blocks o = some b ∧ (b.par = [] → JFit g' (jmp0 o)) ∧
      g0.bo ≤ o ∧ o = g.bo ∧ g'.bo = g.bo + 1 := by
  obtain ⟨O', F, -, hb, J, -⟩ := O.trip (π := id) (GTrip.emit' (T := OT g0 goal) (A := GEnt goal)
    (P := fun g => ∀ j ∈ finJumps b.fin, JFit g j ∧ OT g0 goal j.there)
    (fun g _ h j hj => h j hj) (fun g _ _ tw j hj => h2 tw j hj)
    (fun g g' F h j hj => ⟨(h j hj).1.fr F, (h j hj).2⟩)) hj e
  obtain ⟨ho, hg⟩ := emit_lab e
  exact ⟨O', F, hb, J, by rw [ho]; exact O.fr.bo, ho, by rw [hg, emitted_bo]⟩

/-- **`+mono-try-call`'s loop**: the block it returns is its input `o` or new. -/
theorem o_monoTryLoop {goal : CGoalL S} {g0 : Comp.Gen Map} (fail : Nat) :
    ∀ (ned : Need) (r o : Nat) {g g' : Comp.Gen Map} {x : Nat}, OSt goal g0 g → OJ goal g0 g (jmp0 o) →
      OJ goal g0 g (jmp0 fail) → (monoTryLoop fail ned r o : CM Map Nat) g = some (x, g') →
      OSt goal g0 g' ∧ Fr (OT g0 goal) g g' ∧ OJ goal g0 g' (jmp0 x) := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' x O Jo Jf e
    simp only [monoTryLoop] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨O, Fr.refl _ _, Jo⟩
  | this rn =>
    intro r o g g' x O Jo Jf e
    simp only [monoTryLoop] at e
    split at e
    · cases e
    · obtain ⟨O1, F1, J1, h1⟩ := O.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact Jo) e
      exact ⟨O1, F1, oJ_new J1 h1⟩
  | pair hd tl ihh iht =>
    intro r o g g' x O Jo Jf e
    simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    obtain ⟨O1, F1⟩ := O.quiet (QM.re'.q _ _ _ e1)
    obtain ⟨O2, F2⟩ := O1.quiet (QM.re'.q _ _ _ e2)
    obtain ⟨O3, F3, J3⟩ := iht rt o O2 ((Jo.fr F1).fr F2) ((Jf.fr F1).fr F2) e3
    obtain ⟨O4, F4, J4⟩ := ihh rh ot O3 J3 (((Jf.fr F1).fr F2).fr F3) e4
    obtain ⟨O5, F5, J5, h5⟩ := O4.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact J4) e5
    have Jf5 := ((((Jf.fr F1).fr F2).fr F3).fr F4).fr F5
    obtain ⟨O6, F6, J6, h6⟩ := O5.emit rfl (by exact oJ_two (oJ_new J5 h5) Jf5) e
    exact ⟨O6, F1.trans (F2.trans (F3.trans (F4.trans (F5.trans F6)))), oJ_new J6 h6⟩
  | both rn hd tl ihh iht =>
    intro r o g g' x O Jo Jf e
    simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    split at e
    · cases e
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    obtain ⟨O1, F1⟩ := O.quiet (QM.re'.q _ _ _ e1)
    obtain ⟨O2, F2⟩ := O1.quiet (QM.re'.q _ _ _ e2)
    obtain ⟨O3, F3, J3⟩ := iht rt o O2 ((Jo.fr F1).fr F2) ((Jf.fr F1).fr F2) e3
    obtain ⟨O4, F4, J4⟩ := ihh rh ot O3 J3 (((Jf.fr F1).fr F2).fr F3) e4
    obtain ⟨O5, F5, J5, h5⟩ := O4.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact J4) e5
    have Jf5 := ((((Jf.fr F1).fr F2).fr F3).fr F4).fr F5
    obtain ⟨O6, F6, J6, h6⟩ := O5.emit rfl (by exact oJ_two (oJ_new J5 h5) Jf5) e
    exact ⟨O6, F1.trans (F2.trans (F3.trans (F4.trans (F5.trans F6)))), oJ_new J6 h6⟩

/-- **The call blocks with `mono` `&`**: the block returned is new. -/
theorem o_monoBlocks {goal : CGoalL S} {g g1 g2 : Comp.Gen Map} {b : Bell} {key : Option Noun} {subNed : Need}
    {x : Nat × Nat} (h : RG g) (pre : RunPre goal g) (O : OSt goal g g1)
    (e : (monoBlocks b key subNed goal : CM Map (Nat × Nat)) g1 = some (x, g2)) :
    OSt goal g g2 ∧ OJ goal g g2 (jmp0 x.2) := by
  unfold monoBlocks at e
  split at e
  · obtain ⟨sp, t1, f1, e⟩ := bind_some e
    obtain ⟨opt, t2, f2, e⟩ := bind_some e
    obtain ⟨pes, t3, f3, e⟩ := bind_some e
    obtain ⟨o, t4, f4, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨O1, -⟩ := O.quiet (QM.re'.q _ _ _ f1)
    obtain ⟨O2, F2, J2, h2⟩ := O1.emit rfl (fun j hj => by simp [finJumps] at hj) f2
    obtain ⟨O3, F3, J3, h3⟩ := O2.emit rfl (fun j hj => by simp [finJumps] at hj) f3
    obtain ⟨O4, -, J4⟩ := o_monoTryLoop _ _ _ _ O3 ((oJ_new J2 h2).fr F3) (oJ_new J3 h3) f4
    exact ⟨O4, J4⟩
  · obtain ⟨nx, t1, f1, e⟩ := bind_some e
    obtain ⟨⟨out, pro⟩, t2, f2, e⟩ := bind_some e
    obtain ⟨merged, t3, f3, e⟩ := bind_some e
    obtain ⟨sp, t4, f4, e⟩ := bind_some e
    obtain ⟨mg, t5, f5, e⟩ := bind_some e
    obtain ⟨pO, t6, f6, e⟩ := bind_some e
    obtain ⟨pP, t7, f7, e⟩ := bind_some e
    obtain ⟨opt, t8, f8, e⟩ := bind_some e
    obtain ⟨pes, t9, f9, e⟩ := bind_some e
    obtain ⟨o, t10, f10, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨O1, F1, J1, -⟩ := o_simpleNextL h pre O f1
    obtain ⟨O2, F2, J2⟩ := kerfOK_M _ _ _ _ _ _ O1 J1 f2
    obtain ⟨O3, F3⟩ := O2.quiet (QM.re'.q _ _ _ f3)
    obtain ⟨O4, F4⟩ := O3.quiet (QM.re'.q _ _ _ f4)
    have Jout := (J2.fr F3).fr F4
    obtain ⟨O5, F5, hg5, -, hm5, hb5, hn5⟩ := O4.emitP
      (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨Jout.1, Jout.2.2⟩)
      (fun _ j hj => by rw [finJumps_hop _ hj]; rfl) f5
    have h1 : 1 ≤ mg := Nat.le_trans h.rk.1 hm5
    have JM : ∀ y : Nat, JFit t5 ⟨[some y], mg⟩ := fun y =>
      ⟨h1, by show mg < t5.bo; omega, fun b' hb' => by rw [hg5] at hb'; cases hb'; rfl, fun hn => by rw [hg5] at hn; cases hn⟩
    obtain ⟨O6, F6⟩ := O5.quiet (QM.re'.q _ _ _ f6)
    obtain ⟨O7, F7⟩ := O6.quiet (QM.re'.q _ _ _ f7)
    obtain ⟨O8, F8, -, J8, hm8, -⟩ := O7.emitP
      (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨((JM pO).fr F6).fr F7, Or.inr hm5⟩)
      (fun tw => by simp [Compiler.twoWay] at tw) f8
    obtain ⟨O9, F9, -, J9, hm9, -⟩ := O8.emitP
      (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨(((JM pP).fr F6).fr F7).fr F8, Or.inr hm5⟩)
      (fun tw => by simp [Compiler.twoWay] at tw) f9
    obtain ⟨O10, -, J10⟩ := o_monoTryLoop _ _ _ _ O9 ((oJ_new (J8 rfl) hm8).fr F9) (oJ_new (J9 rfl) hm9) f10
    exact ⟨O10, J10⟩

/-- **The formula's run (or `pure` when `+safe-fol-fol`), `+past`, the subject's run, `+copy`**
over `CM` (the direct call's tail and the dropped call). -/
theorem o_folTail {goal : CGoalL S} {cod : Bell → Option Bool} {p q : Nomm} {region : List Nat}
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : RunOK id rp) (hq : RunOK id rq)
    {g g1 g2 g3 g4 g' : Comp.Gen Map} {th : Jmp} {L : Lazy S} {nF nF' nS nex : NextL S}
    (h : RG g) (O : OSt goal g g1) (J : OJ goal g g1 th) (Lz : OLz goal g g1 L)
    (eF : (if safeFolFol q = true then pure ⟨ofSure Sure.bunt, th⟩
      else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S)) g1 = some (nF, g2))
    (e3 : (pastL cod nF p region : CM Map (NextL S)) g2 = some (nF', g3))
    (e4 : rp (CGoalL.next L nF'.th) region g3 = some (nS, g4))
    (e : (copyL nS nF'.laz : CM Map (NextL S)) g4 = some (nex, g')) : OPost goal g g' nex := by
  refine o_twoRunCopy (g1 := g1) (g2 := g2) h O J (oLz_ofSure Sure.bunt) Lz ?_ e3 (fun R P => hp _ _ _ _ _ e4 R P) e
  split at eF
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eF); exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr fun R P => hq _ _ _ _ _ eF R P

/-- **A dropped pure call** (`callL`, `callDM`): the goal's jump handed to the formula. -/
theorem post_dropCall {cod : Bell → Option Bool} {p q : Nomm} {region : List Nat}
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : RunOK id rp) (hq : RunOK id rq) {laz : Lazy S} {th : Jmp}
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre (CGoalL.next laz th) g)
    (e : (do
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S))
      let nexFol ← pastL cod nexFol p region
      let nexSub ← rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
      copyL nexSub nexFol.laz : CM Map (NextL S)) g = some (nex, g')) : OPost (CGoalL.next laz th) g g' nex := by
  obtain ⟨nF, g1, e1, e⟩ := bind_some e
  obtain ⟨nF', g2, e2, e⟩ := bind_some e
  obtain ⟨nS, g3, e3, e⟩ := bind_some e
  exact o_folTail hp hq h (OSt.start h) (oJ_goal pre) (oLz_ofSure _) e1 e2 e3 e

theorem post_callPathL {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm} {b : Bell}
    {key : Option Noun} {bNed : NeedOrd} {goal : CGoalL S} {region : List Nat} (hp : RunOK id rp) (hq : RunOK id rq)
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g)
    (e : callPathL env rp rq p q b key bNed goal region g = some (nex, g')) : OPost goal g g' nex := by
  have O0 : OSt goal g g := OSt.start h
  unfold callPathL at e
  obtain ⟨subNed, g1, e1, e⟩ := bind_some e
  obtain ⟨cb, g2, e2, e⟩ := bind_some e
  obtain ⟨nF, g3, e3, e⟩ := bind_some e
  obtain ⟨nF', g4, e4, e⟩ := bind_some e
  obtain ⟨nS, g5, e5, e⟩ := bind_some e
  obtain ⟨O1, -⟩ := O0.quiet ((kdl_qm_needOrd _).q _ _ _ e1)
  have B : OSt goal g g2 ∧ OJ goal g g2 (jmp0 cb) := by
    unfold callBlockL at e2
    split at e2
    · obtain ⟨O2, -, J2, h2⟩ := O1.emit rfl (fun j hj => by simp [finJumps] at hj) e2
      exact ⟨O2, oJ_new J2 h2⟩
    · obtain ⟨nx, t1, f1, e2⟩ := bind_some e2
      obtain ⟨⟨out, pro⟩, t2, f2, e2⟩ := bind_some e2
      obtain ⟨Ot1, Ft1, Jt1, -⟩ := o_simpleNextL h pre O1 f1
      obtain ⟨Ot2, Ft2, Jt2⟩ := kerfOK_M _ _ _ _ _ _ Ot1 Jt1 f2
      obtain ⟨O2, -, J2, h2⟩ := Ot2.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact Jt2) e2
      exact ⟨O2, oJ_new J2 h2⟩
  obtain ⟨O2, J2⟩ := B
  exact o_folTail hp hq h O2 J2 (oLz_ofSure _) e3 e4 e5 e

theorem post_callPathDM {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm} {b : Bell}
    {key : Option Noun} {bNed : NeedOrd} {goal : CGoalL S} {region : List Nat} (hp : RunOK id rp) (hq : RunOK id rq)
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g)
    (e : callPathDM env rp rq p q b key bNed goal region g = some (nex, g')) : OPost goal g g' nex := by
  have O0 : OSt goal g g := OSt.start h
  unfold callPathDM at e
  obtain ⟨subNed, g1, e1, e⟩ := bind_some e
  obtain ⟨⟨sp, cb⟩, g2, e2, e⟩ := bind_some e
  obtain ⟨nF, g3, e3, e⟩ := bind_some e
  obtain ⟨nF', g4, e4, e⟩ := bind_some e
  obtain ⟨nS, g5, e5, e⟩ := bind_some e
  obtain ⟨O1, -⟩ := O0.quiet ((kdl_qm_needOrd _).q _ _ _ e1)
  obtain ⟨O2, J2⟩ := o_monoBlocks h pre O1 e2
  exact o_folTail hp hq h O2 J2 (oLz_ofSure _) e3 e4 e5 e

theorem post_callL {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm}
    {info : Option (Bell × Option Noun)} {sup : Option Nomm} {goal : CGoalL S} {region : List Nat}
    (hp : RunOK id rp) (hq : RunOK id rq) {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g)
    (e : callL env rp rq p q info sup goal region g = some (nex, g')) : OPost goal g g' nex := by
  have O0 : OSt goal g g := OSt.start h
  rcases info with _ | ⟨b, key⟩
  · simp only [callL] at e
    obtain ⟨nx, g1, e1, e⟩ := bind_some e
    obtain ⟨⟨out, pro⟩, g2, e2, e⟩ := bind_some e
    obtain ⟨rS, g3, e3, e⟩ := bind_some e
    obtain ⟨rF, g4, e4, e⟩ := bind_some e
    obtain ⟨o, g5, e5, e⟩ := bind_some e
    obtain ⟨nF, g6, e6, e⟩ := bind_some e
    obtain ⟨nF', g7, e7, e⟩ := bind_some e
    obtain ⟨nS, g8, e8, e⟩ := bind_some e
    obtain ⟨O1, F1, J1, -⟩ := o_simpleNextL h pre O0 e1
    obtain ⟨O2, F2, J2⟩ := kerfOK_M _ _ _ _ _ _ O1 J1 e2
    obtain ⟨O3, F3⟩ := O2.quiet (QM.re'.q _ _ _ e3)
    obtain ⟨O4, F4⟩ := O3.quiet (QM.re'.q _ _ _ e4)
    obtain ⟨O5, -, J5, h5⟩ := O4.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact (J2.fr F3).fr F4) e5
    exact o_twoRunCopy h O5 (oJ_new J5 h5) (oLz_ofSure _) (oLz_ofSure _) (Or.inr fun R P => hq _ _ _ _ _ e6 R P) e7
      (fun R P => hp _ _ _ _ _ e8 R P) e
  · by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
    · obtain ⟨laz, th, rfl, hc⟩ := hd
      simp only [callL, hc, if_true] at e
      exact post_dropCall hp hq h pre e
    · obtain ⟨bNed, -, e⟩ := callL_direct (fun laz th hg => by
        cases hb : (env.pure b && noneEquivalentL laz) with
        | false => rfl
        | true => exact absurd ⟨laz, th, hg, hb⟩ hd) e
      exact post_callPathL hp hq h pre e

theorem post_callDM {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm} {b : Bell}
    {key : Option Noun} {goal : CGoalL S} {region : List Nat} (hp : RunOK id rp) (hq : RunOK id rq)
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g)
    (e : callDM env rp rq p q b key goal region g = some (nex, g')) : OPost goal g g' nex := by
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hc⟩ := hd
    simp only [callDM, hc, if_true] at e
    exact post_dropCall hp hq h pre e
  · obtain ⟨bNed, -, e⟩ := callDM_direct (fun laz th hg => by
      cases hb : (env.pure b && noneEquivalentL laz) with
      | false => rfl
      | true => exact absurd ⟨laz, th, hg, hb⟩ hd) e
    exact post_callPathDM hp hq h pre e

/-- **`%2` over `CM`** (`callLM`: `callDM` for a direct call with `mono` `&`, else `callL`). -/
theorem post_callLM {env : CallEnv} {mono : Bool} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm}
    {info : Option (Bell × Option Noun)} {sup : Option Nomm} {goal : CGoalL S} {region : List Nat}
    (hp : RunOK id rp) (hq : RunOK id rq) {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g)
    (e : callLM env mono rp rq p q info sup goal region g = some (nex, g')) : OPost goal g g' nex := by
  unfold callLM at e
  split at e
  · exact post_callDM hp hq h pre e
  · exact post_callL hp hq h pre e

/-- **`%mean` of `runLCH`**: with no constant and `mono` the dynamic hint with the trap's run; with
a constant the hint `%hce` / `%hcp` and the trap's run with no need. -/
theorem post_meanH {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool} {sup : Option Nomm} {p : Nomm}
    {b : Bell} {q : Nomm} {body : Noun} {k : Option Noun} {goal : CGoalL S} {region : List Nat}
    (hp : RunOK id (runLCH (S := S) (Map := Map) env snd mono sup p))
    (hq : RunOK id (runLCH (S := S) (Map := Map) env snd mono sup q)) {g g' : Comp.Gen Map} {nex : NextL S}
    (h : RG g) (pre : RunPre goal g)
    (e : runLCH env snd mono sup (Nomm.mean p b q body k) goal region g = some (nex, g')) : OPost goal g g' nex := by
  have O0 : OSt goal g g := OSt.start h
  simp only [runLCH] at e
  rcases hk : meanKonst env b k with _ | n <;> simp only [hk] at e
  · split at e
    · obtain ⟨nx, g1, e1, e⟩ := bind_some e
      obtain ⟨nx', g2, e2, e⟩ := bind_some e
      obtain ⟨toke, g3, e3, e⟩ := bind_some e
      obtain ⟨epil, g4, e4, e⟩ := bind_some e
      obtain ⟨nF, g5, e5, e⟩ := bind_some e
      obtain ⟨nF2, g6, e6, e⟩ := bind_some e
      obtain ⟨prol, g7, e7, e⟩ := bind_some e
      obtain ⟨nT, g8, e8, e⟩ := bind_some e
      obtain ⟨O4, J4, L4⟩ := o_hintHead h pre O0 e1 e2 (QM.re'.q _ _ _ e3) e4
      obtain ⟨O7, J7, L7⟩ := o_hintMid h O4 J4 L4 (fun R P => hq _ _ _ _ _ e5 R P) e6 e7
      obtain ⟨P8, F8⟩ := O7.sub h (fun R P => hp _ _ _ _ _ e8 R P) ⟨J7, oLz_ofSure _⟩
      exact post_copyL P8.st P8.j P8.lz (L7.le F8.bo) e
    · cases e
  · obtain ⟨subNed, g1, e1, e⟩ := bind_some e
    obtain ⟨nx, g2, e2, e⟩ := bind_some e
    obtain ⟨nx', g3, e3, e⟩ := bind_some e
    obtain ⟨epil, g4, e4, e⟩ := bind_some e
    obtain ⟨nF, g5, e5, e⟩ := bind_some e
    obtain ⟨nF2, g6, e6, e⟩ := bind_some e
    obtain ⟨prol, g7, e7, e⟩ := bind_some e
    split at e
    · cases e
    · obtain ⟨nT, g8, e8, e⟩ := bind_some e
      obtain ⟨O1, -⟩ := O0.quiet ((kdl_qm_needOrd _).q _ _ _ e1)
      obtain ⟨O4, J4, L4⟩ := o_hintHead h pre O1 e2 e3 (Quiet.refl _) e4
      obtain ⟨O7, J7, L7⟩ := o_hintMid h O4 J4 L4 (fun R P => hq _ _ _ _ _ e5 R P) e6 e7
      obtain ⟨P8, F8⟩ := O7.sub h (fun R P => hp _ _ _ _ _ e8 R P) ⟨J7, oLz_ofSure _⟩
      exact post_copyL P8.st P8.j P8.lz (L7.le F8.bo) e

/-- **`RunOK` of `runLCH`** (any `mono`), by induction on the `Nomm`. -/
theorem runOK_runLCH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunOK id (runLCH (S := S) (Map := Map) env snd mono sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_cons] at e
    exact (post_consG liftOK_id (ihp sup) (ihq sup) h pre e).post
  | n0 ax =>
    intro sup goal region s nex s' e h pre
    have e' : (runLC env sup (Nomm.n0 ax) goal region : CM Map (NextL S)) s = some (nex, s') := e
    exact (post_runLC0 h pre e').post
  | n1 k =>
    intro sup goal region s nex s' e h pre
    have e' : (runLC env sup (Nomm.n1 k) goal region : CM Map (NextL S)) s = some (nex, s') := by
      cases goal <;> exact e
    exact (post_runLC1 h pre e').post
  | n2 p q info ihp ihq =>
    intro sup goal region s nex s' e h pre
    exact (post_callLM (ihp sup) (ihq sup) h pre e).post
  | n3 p ih =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n3] at e
    exact (post_n3G liftOK_id colOK_M (ih sup) h pre e).post
  | n4 p ih =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n4] at e
    exact (post_n4G liftOK_id colOK_M (ih sup) h pre e).post
  | n5 p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n5] at e
    exact (post_n5G liftOK_id colOK_M (ihp sup) (ihq sup) h pre e).post
  | n6 p q r ihp ihq ihr =>
    intro sup goal region s nex s' e h pre
    cases goal with
    | next laz th => exact (post_sixNextLC (ihp sup) (ihq sup) (ihr sup) 3 laz th region h pre e).post
    | pick z o =>
      rw [runLCH_n6 _ _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)] at e
      exact (post_n6G liftOK_id finOK_M (ihp sup) (ihq sup) (ihr sup) h pre e).post
    | done =>
      rw [runLCH_n6 _ _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)] at e
      exact (post_n6G liftOK_id finOK_M (ihp sup) (ihq sup) (ihr sup) h pre e).post
  | n7 p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    have e' : (runLCH env snd mono (some p) q goal region >>= fun nex => runLCH env snd mono sup p nex.goal region) s =
      some (nex, s') := e
    obtain ⟨n1, s1, e1, e2⟩ := sbind_some e'
    exact (post_n7 (ihp sup) (ihq (some p)) h pre e1 e2).post
  | n10 a v q ihv ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n10] at e
    exact (post_n10G liftOK_id (ihv sup) (ihq sup) h pre e).post
  | n11s tag q body ih =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n11s] at e
    exact (post_n11sG liftOK_id (ih sup) h pre e).post
  | n11d tag hn q body ihh ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n11d] at e
    exact (post_n11dG liftOK_id (ihh sup) (ihq sup) h pre e).post
  | n12 p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCH_n12] at e
    exact (post_n12G liftOK_id kerfOK_M (ihp sup) (ihq sup) h pre e).post
  | mean p b q body k ihp ihq =>
    intro sup goal region s nex s' e h pre
    exact (post_meanH (ihp sup) (ihq sup) h pre e).post

/-- **`RunLUSt` holds**: the run of `+compile-unary` with hints from `gen0` toward `%done`, then
`+kerf`, leaves `RawSt` blocks. -/
theorem runLUSt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : RunLUSt (S := S) (Map := Map) env snd nm := by
  intro nex g1 x g2 e1 e2
  have P := runOK_runLCH env snd true nm Option.none _ _ _ _ _ e1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx)⟩
  obtain ⟨R2, -, -⟩ := (hr_kerf (T := fun _ => True) (A := fun _ => False) nex).run g1 x g2 P.rg ⟨P.jf, trivial⟩ e2
  exact R2.rawSt

/-- **`StInv` of the whole-subject straight with hints**: `finishLUCH_stInv` without its premise. -/
theorem stInv_finishLUCH {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {c : Straight Map}
    (h : finishLUCH (S := S) env snd nm = some c) : ∃ ρ, Compiler.StInv ρ (HoonMapKeys.keys c.blocks) c.blocks :=
  finishLUCH_stInv h (runLUSt env snd nm)

#check @hr_collapseLazyAtomL
#check @colOK_M
#check @OSt.emitP
#check @o_monoTryLoop
#check @o_monoBlocks
#check @o_folTail
#check @post_dropCall
#check @post_callPathL
#check @post_callPathDM
#check @post_callL
#check @post_callDM
#check @post_callLM
#check @post_meanH
#check @runOK_runLCH
#check @runLUSt
#check @stInv_finishLUCH
#print axioms runOK_runLCH
#print axioms runLUSt
#print axioms stInv_finishLUCH

end Raw
end SkaModel
end Formalization
