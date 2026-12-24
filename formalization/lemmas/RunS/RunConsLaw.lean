import lemmas.RunS.RunConsN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of the cons `[p q]`

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 7.4.  Hoon lines 3900 to 3929.

`law_cons`: the cons has `LawA` in every class of needs with (PIECE), from the laws of its two parts.

* toward `[%next laz th]`: `cons_next` (`RunConsN.lean`), entries at blocks and at soft labels;
* toward `%pick`: `cons_pickS` (`RunCons.lean`);
* toward `%done`: the cons emits the block that returns one new register and goes on toward the need of that
  register (Hoon lines 3902 to 3906), which is what `+simple-next` does toward `%done`: `flat_of_simple`.

`law_cons_H`: the same at `mono` `&` (`runH`), from a state with no soft call open, in every class of needs
given entry by entry.  There the cons toward a goal with a need calls `+split` without `sofp.gen` (`splitL`):
in a state with no soft label that is `splitLS` (`splitLS_lift`), and (PIECE) holds for nothing.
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

/-- **(RUN) for the cons `[p q]` toward `[%next laz th]`, `mono` `|`** (`runLCS2`), whatever soft calls are open,
in every class of needs with (PIECE): from the laws of `p` and `q` toward a goal with a need. -/
theorem cons_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.cons p q)) env code sup (Nomm.cons p q) := by
  intro laz th region sa sb nex h hps hok G gE hst
  rw [runLCS2] at h
  rotate_left
  · intro e; cases e
  obtain ⟨g, s0, hg, h⟩ := bind_some h
  have hg' : some (CGoalL.next laz th, sa) = some (g, s0) := hg
  cases hg'
  obtain ⟨⟨hed, tel, o⟩, s2, h1, h⟩ := bind_some h
  obtain ⟨nexh, s3, h2, h⟩ := bind_some h
  obtain ⟨nexFol0, s4, h3, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h4, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h5, h6⟩ := bind_some h
  exact cons_next (gul := gul) env code PreOK.envIf hE (fun s q _ _ h => hEP s q h) _ _ p q hp hq region hok hps G gE hst h1 h2
    h3 h4 h5
    ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h6)

/-- **The law of the cons `[p q]`, `mono` `|`**, whatever soft calls are open, in every class of needs with
(PIECE), from the laws of `p` and `q`. -/
theorem law_cons (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.cons p q)) env code sup (Nomm.cons p q) := by
  have hn := cons_nextS (gul := gul) env snd code sup p q hE hEP hp.next hq.next
  refine ⟨?_, hn⟩
  intro goal region sa sb nex hr hflat hps hok hG hst
  cases goal with
  | next laz th => exact hflat.elim
  | pick z oo => exact cons_pickS (gul := gul) env snd code sup p q hE hp.next hq.next z oo region hr hps hok
  | done =>
    -- the run toward `%done` is `+simple-next`, then the run toward the need of the new register
    let run' : CGoalL LS → List Nat → CMS TM (NextL LS) := fun g region =>
      match g with
      | CGoalL.pick _ _ => fun _ => none
      | g => runLCS2 env snd sup (Nomm.cons p q) g region
    have hn' : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) run' env code sup (Nomm.cons p q) :=
      fun laz th region sa sb nex h => hn laz th region sa sb nex h
    have hrun : ∀ goal region sa r, run' goal region sa = some r →
        ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
          run' (CGoalL.next nz.laz nz.th) region s1 = some r := by
      intro goal region sa r h
      cases goal with
      | pick z oo => cases h
      | next laz th => exact ⟨⟨laz, th⟩, sa, rfl, h⟩
      | done =>
        have h' : runLCS2 env snd sup (Nomm.cons p q) CGoalL.done region sa = some r := h
        rw [runLCS2] at h'
        obtain ⟨g, s0, hg, h'⟩ := bind_some h'
        obtain ⟨r0, sA, hr0, hg⟩ := bind_some hg
        obtain ⟨o0, sB, ho0, hg⟩ := bind_some hg
        have hg' : some (CGoalL.next (ofSure (lazyReg r0)) (jmp0 o0), sB) = some (g, s0) := hg
        cases hg'
        refine ⟨⟨ofSure (lazyReg r0), jmp0 o0⟩, s0, ?_, ?_⟩
        · simp only [simpleNextL]
          rw [liftS_bind, cms_bind_some _ hr0, liftS_bind, cms_bind_some _ ho0]
          rfl
        · show runLCS2 env snd sup (Nomm.cons p q) (CGoalL.next (ofSure (lazyReg r0)) (jmp0 o0)) region s0 =
            some r
          rw [runLCS2]
          rotate_left
          · intro e; cases e
          exact h'
    exact flat_of_simple (gul := gul) (fun s sur => Ents.ofSure E s sur) PreOK.envIf hrun hn' CGoalL.done region sa sb nex hr
      hflat hps hok hG hst

/-! ## The cons at `mono` `&` -/

/-- A step that reads `sofp.gen` and its model without it agree on the states with no soft label, and so do
their binds. -/
theorem liftP_bind {α β : Type} {x : CMS TM α} {y : CM TM α} {f : α → CMS TM β} {g : α → CM TM β}
    (hx : ∀ s : GenSf TM, (∀ l, HoonMap.get s.sofp l = none) → x s = liftS y s)
    (hf : ∀ a (s : GenSf TM), (∀ l, HoonMap.get s.sofp l = none) → f a s = liftS (g a) s)
    (s : GenSf TM) (hs : ∀ l, HoonMap.get s.sofp l = none) : (x >>= f) s = liftS (y >>= g) s := by
  rw [liftS_bind]
  show (x s).bind (fun p => f p.1 p.2) = (liftS y s).bind (fun p => liftS (g p.1) p.2)
  rw [hx s hs]
  cases h : liftS y s with
  | none => rfl
  | some r =>
    obtain ⟨a, s'⟩ := r
    show f a s' = liftS (g a) s'
    have e := liftS_sofp h
    exact hf a s' (fun l => by rw [e]; exact hs l)

/-- At an entry that is no soft label the gate of `+split` reading `sofp.gen` is the plain gate. -/
theorem splitEntS_lift (e : LazyEnt LS) (s : GenSf TM) (hs : ∀ l, HoonMap.get s.sofp l = none) :
    splitEntS e s = liftS (splitEnt e) s := by
  have h1 : sofpGet e.o s = some (none, s) := by
    show some (HoonMap.get s.sofp e.o, s) = _
    rw [hs e.o]
  unfold splitEntS
  rw [cms_bind_some _ h1]

theorem spinSplit_lift : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), (∀ l, HoonMap.get s.sofp l = none) →
    spinSplit splitEntS es s = liftS (spinSplit splitEnt es) s
  | [], _, _ => rfl
  | e :: rest, s, hs => by
    simp only [spinSplit]
    exact liftP_bind (splitEntS_lift e) (fun ⟨b, c⟩ s hs =>
      liftP_bind (spinSplit_lift rest) (fun ⟨bs, cs⟩ _ _ => rfl) s hs) s hs

/-- **`+split` reading `sofp.gen` is `+split` without it, in a state with no soft label.** -/
theorem splitLS_lift (nex : NextL LS) (s : GenSf TM) (hs : ∀ l, HoonMap.get s.sofp l = none) :
    splitLS nex s = liftS (splitL nex) s := by
  unfold splitLS splitL
  refine liftP_bind (fun _ _ => rfl) (fun o s hs => liftP_bind (fun s hs => ?_) (fun ⟨h, t⟩ _ _ => rfl) s hs) s hs
  unfold splitLoopS splitLoop
  refine liftP_bind (fun _ _ => rfl) (fun ⟨sh, st⟩ s hs => ?_) s hs
  by_cases hc : nex.laz.ents.isEmpty = true
  · simp only [hc, if_true]; rfl
  · simp only [hc, if_false]
    exact liftP_bind (spinSplit_lift nex.laz.ents) (fun ⟨hd, tl⟩ _ _ => rfl) s hs

/-- **(RUN) for the cons `[p q]` toward `[%next laz th]`, `mono` `&`** (`runH`), from a state with no soft call
open, in every class of needs given entry by entry. -/
theorem cons_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.cons p q)) env code sup (Nomm.cons p q) := by
  intro laz th region sa sb nex h hps hok G gE hst
  have h : liftS (runLCHR env snd true sup (Nomm.cons p q) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨g, s0, hg, h⟩ := liftS_bind_some h
  have hg' : some (CGoalL.next laz th, sa) = some (g, s0) := hg
  cases hg'
  obtain ⟨⟨hed, tel, o⟩, s2, h1, h⟩ := liftS_bind_some h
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
  have h1' : splitLS ⟨laz, th⟩ sa = some ((hed, tel, o), s2) := by rw [splitLS_lift _ sa hnl]; exact h1
  exact cons_next (gul := gul) env code PreOK.none hE
    (fun s q (hs : SoftNone s) _ _ p0 _ c hc => by rw [hs p0.o] at hc; cases hc)
    (runH env snd sup p) (runH env snd sup q) p q hp hq region hok hps G gE hst h1' h2 h3 h4 h5 h6

/-- **The law of the cons `[p q]`, `mono` `&`**, from a state with no soft call open, in every class of needs
given entry by entry, from the laws of `p` and `q`. -/
theorem law_cons_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.cons p q)) env code sup (Nomm.cons p q) := by
  have hn := cons_nextH (gul := gul) env snd code sup p q hE hp.next hq.next
  refine ⟨?_, hn⟩
  intro goal region sa sb nex hr hflat hps hok hG hst
  cases goal with
  | next laz th => exact hflat.elim
  | pick z oo => exact cons_pickH (gul := gul) env snd code sup p q hE hp.next hq.next z oo region hr hps hok
  | done =>
    let run' : CGoalL LS → List Nat → CMS TM (NextL LS) := fun g region =>
      match g with
      | CGoalL.pick _ _ => fun _ => none
      | g => runH env snd sup (Nomm.cons p q) g region
    have hn' : RunLawNGA ans gul (Ents E) SoftNone run' env code sup (Nomm.cons p q) :=
      fun laz th region sa sb nex h => hn laz th region sa sb nex h
    have hrun : ∀ goal region sa r, run' goal region sa = some r →
        ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
          run' (CGoalL.next nz.laz nz.th) region s1 = some r := by
      intro goal region sa r h
      cases goal with
      | pick z oo => cases h
      | next laz th => exact ⟨⟨laz, th⟩, sa, rfl, h⟩
      | done =>
        have h' : liftS (runLCHR env snd true sup (Nomm.cons p q) CGoalL.done region) sa = some r := h
        simp only [runLCHR, runLCHG, runLCX] at h'
        obtain ⟨g, s0, hg, h'⟩ := liftS_bind_some h'
        obtain ⟨r0, sA, hr0, hg⟩ := liftS_bind_some hg
        obtain ⟨o0, sB, ho0, hg⟩ := liftS_bind_some hg
        have hg' : some (CGoalL.next (ofSure (lazyReg r0)) (jmp0 o0), sB) = some (g, s0) := hg
        cases hg'
        refine ⟨⟨ofSure (lazyReg r0), jmp0 o0⟩, s0, ?_, ?_⟩
        · simp only [simpleNextL]
          rw [liftS_bind, cms_bind_some _ hr0, liftS_bind, cms_bind_some _ ho0]
          rfl
        · show liftS (runLCHR env snd true sup (Nomm.cons p q) (CGoalL.next (ofSure (lazyReg r0)) (jmp0 o0))
            region) s0 = some r
          simp only [runLCHR, runLCHG, runLCX, pure_bind]
          exact h'
    exact flat_of_simple (gul := gul) (fun s sur => Ents.ofSure E s sur) PreOK.none hrun hn' CGoalL.done region sa sb nex hr
      hflat hps hok hG hst

end Formalization.SkaModel.RunSpec
