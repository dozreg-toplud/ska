import lemmas.RunS.RunTenN
import lemmas.RunS.RunConsLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of the edit `[%10 [a v] q]`

Track RN1, round of 2026-12-17 (Fable), SPEC-CASES section 7.4.  Hoon lines 4254 to 4266.

`law_ten`: the edit has `LawA` in every class of needs with (PIECE), from the laws of its two parts, at
`mono` `|` (`runLCS2`), whatever soft calls are open.

* toward `[%next laz th]`: `ten_next` (`RunTenN.lean`), entries at blocks and at soft labels;
* toward `%done` and `%pick`: the edit begins with `+simple-next` (Hoon line 4256), which makes the block that
  returns or branches on one new register, and goes on toward the need of that register: `flat_of_simple`.

`law_ten_H`: the same at `mono` `&` (`runH`), from a state with no soft call open, in every class of needs given
entry by entry.  There the edit calls `+into` without `sofp.gen` (`intoL`): in a state with no soft label that is
`intoLS` (`intoLS_lift`), and (PIECE) holds for nothing.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- **(RUN) for the edit `[%10 [a v] q]` toward `[%next laz th]`, `mono` `|`** (`runLCS2`), whatever soft calls
are open, in every class of needs with (PIECE): from the laws of `v` and `q` toward a goal with a need. -/
theorem ten_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (a : Nat) (v q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hv : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup v) env code sup v)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n10 a v q)) env code sup (Nomm.n10 a v q) := by
  intro laz th region sa sb nex h hps hok G gE hst
  rw [runLCS2] at h
  obtain ⟨nx, s0, hg, h⟩ := bind_some h
  have hg' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hg
  cases hg'
  obtain ⟨⟨don, rcp, o⟩, s2, h1, h⟩ := bind_some h
  obtain ⟨nexh, s3, h2, h⟩ := bind_some h
  obtain ⟨nexFol0, s4, h3, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h4, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h5, h6⟩ := bind_some h
  exact ten_next (gul := gul) env code PreOK.envIf hE (fun s q _ _ h => hEP s q h) _ _ a v q hv hq region hok hps G gE hst h1 h2
    h3 h4 h5
    ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h6)

/-- **The law of the edit `[%10 [a v] q]`, `mono` `|`**, whatever soft calls are open, in every class of needs
with (PIECE), from the laws of `v` and `q`. -/
theorem law_ten (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (a : Nat) (v q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hv : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup v) env code sup v)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n10 a v q)) env code sup (Nomm.n10 a v q) := by
  have hn := ten_nextS (gul := gul) env snd code sup a v q hE hEP hv.next hq.next
  -- the run begins with `+simple-next` and goes on as the run toward what it handed back
  have hrun : ∀ (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) r,
      runLCS2 env snd sup (Nomm.n10 a v q) goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
        runLCS2 env snd sup (Nomm.n10 a v q) (CGoalL.next nz.laz nz.th) region s1 = some r := by
    intro goal region sa r h
    rw [runLCS2] at h
    obtain ⟨nz, s1, hg, h'⟩ := bind_some h
    refine ⟨nz, s1, hg, ?_⟩
    rw [runLCS2]
    exact h'
  exact ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf hrun hn, hn⟩

/-! ## The edit at `mono` `&` -/

/-- At an entry that is no soft label the gate of `+into` reading `sofp.gen` is the plain gate. -/
theorem intoEntS_lift (axe : Nat) (e : LazyEnt LS) (s : GenSf TM) (hs : ∀ l, HoonMap.get s.sofp l = none) :
    intoEntS axe e s = liftS (intoEnt axe e) s := by
  have h1 : sofpGet e.o s = some (none, s) := by
    show some (HoonMap.get s.sofp e.o, s) = _
    rw [hs e.o]
  unfold intoEntS
  rw [cms_bind_some _ h1]

theorem spinInto_lift (axe : Nat) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), (∀ l, HoonMap.get s.sofp l = none) →
    spinSplit (intoEntS axe) es s = liftS (spinSplit (intoEnt axe) es) s
  | [], _, _ => rfl
  | e :: rest, s, hs => by
    simp only [spinSplit]
    exact liftP_bind (intoEntS_lift axe e) (fun ⟨b, c⟩ s hs =>
      liftP_bind (spinInto_lift axe rest) (fun ⟨bs, cs⟩ _ _ => rfl) s hs) s hs

/-- **`+into` reading `sofp.gen` is `+into` without it, in a state with no soft label.** -/
theorem intoLS_lift (nex : NextL LS) (axe : Nat) (s : GenSf TM) (hs : ∀ l, HoonMap.get s.sofp l = none) :
    intoLS nex axe s = liftS (intoL nex axe) s := by
  unfold intoLS intoL
  refine liftP_bind (fun _ _ => rfl) (fun o s hs => liftP_bind (fun s hs => ?_) (fun ⟨h, t⟩ _ _ => rfl) s hs) s hs
  unfold intoLoopLS intoLoopL
  refine liftP_bind (fun _ _ => rfl) (fun ⟨sh, st⟩ s hs => ?_) s hs
  by_cases hc : nex.laz.ents.isEmpty = true
  · simp only [hc, if_true]; rfl
  · simp only [hc, if_false]
    exact liftP_bind (spinInto_lift axe nex.laz.ents) (fun ⟨hd, tl⟩ _ _ => rfl) s hs

/-- **(RUN) for the edit `[%10 [a v] q]` toward `[%next laz th]`, `mono` `&`** (`runH`), from a state with no
soft call open, in every class of needs given entry by entry. -/
theorem ten_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (a : Nat) (v q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hv : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup v) env code sup v)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n10 a v q)) env code sup (Nomm.n10 a v q) := by
  intro laz th region sa sb nex h hps hok G gE hst
  have h : liftS (runLCHR env snd true sup (Nomm.n10 a v q) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨nx, s0, hg, h⟩ := liftS_bind_some h
  have hg' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hg
  cases hg'
  obtain ⟨⟨don, rcp, o⟩, s2, h1, h⟩ := liftS_bind_some h
  obtain ⟨nexh, s3, h2, h⟩ := liftS_bind_some h
  obtain ⟨nexFol0, s4, h3, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h5, h6⟩ := liftS_bind_some h
  have hnl : ∀ l, HoonMap.get sa.sofp l = none := fun l => by
    cases hl : HoonMap.get sa.sofp l with
    | none => rfl
    | some p0 =>
      have h0 := hok.sofp l p0 hl
      rw [hps p0.o] at h0; cases h0
  have h1' : intoLS ⟨laz, th⟩ a sa = some ((don, rcp, o), s2) := by rw [intoLS_lift _ _ sa hnl]; exact h1
  exact ten_next (gul := gul) env code PreOK.none hE
    (fun s q (hs : SoftNone s) _ _ p0 _ c hc => by rw [hs p0.o] at hc; cases hc)
    (runH env snd sup v) (runH env snd sup q) a v q hv hq region hok hps G gE hst h1' h2 h3 h4 h5 h6

/-- **The law of the edit `[%10 [a v] q]`, `mono` `&`**, from a state with no soft call open, in every class of
needs given entry by entry, from the laws of `v` and `q`. -/
theorem law_ten_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (a : Nat) (v q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hv : LawA ans gul (Ents E) SoftNone (runH env snd sup v) env code sup v)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n10 a v q)) env code sup (Nomm.n10 a v q) := by
  have hn := ten_nextH (gul := gul) env snd code sup a v q hE hv.next hq.next
  have hrun : ∀ (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) r,
      runH env snd sup (Nomm.n10 a v q) goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
        runH env snd sup (Nomm.n10 a v q) (CGoalL.next nz.laz nz.th) region s1 = some r := by
    intro goal region sa r h
    have h' : liftS (runLCHR env snd true sup (Nomm.n10 a v q) goal region) sa = some r := h
    simp only [runLCHR, runLCHG, runLCX] at h'
    obtain ⟨nz, s1, hg, h'⟩ := liftS_bind_some h'
    refine ⟨nz, s1, hg, ?_⟩
    show liftS (runLCHR env snd true sup (Nomm.n10 a v q) (CGoalL.next nz.laz nz.th) region) s1 = some r
    simp only [runLCHR, runLCHG, runLCX]
    exact h'
  exact ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none hrun hn, hn⟩

end Formalization.SkaModel.RunSpec
