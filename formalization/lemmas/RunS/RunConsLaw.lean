import lemmas.RunS.RunConsN

/-! # The law of the cons `[p q]`, `mono` `|`

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 7.4.  Hoon lines 3900 to 3929.

`law_cons`: the cons has `Law` in every class of needs with (PIECE), from the laws of its two parts.

* toward `[%next laz th]`: `cons_next` (`RunConsN.lean`), entries at blocks and at soft labels;
* toward `%pick`: `cons_pickS` (`RunCons.lean`);
* toward `%done`: the cons emits the block that returns one new register and goes on toward the need of that
  register (Hoon lines 3902 to 3906), which is what `+simple-next` does toward `%done`: `flat_of_simple`.

At `mono` `&` (`runH`) the cons toward a goal with a need calls `+split` without `sofp.gen` (`splitL`); the law
there needs that `splitLS` of a state with no soft label is `splitL`, which is not proved here.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- **(RUN) for the cons `[p q]` toward `[%next laz th]`, `mono` `|`** (`runLCS2`), whatever soft calls are open,
in every class of needs with (PIECE): from the laws of `p` and `q` toward a goal with a need. -/
theorem cons_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hp : RunLawNG (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNG (Ents E) AnySoft (runLCS2 env snd sup q) env code sup q) :
    RunLawNG (Ents E) AnySoft (runLCS2 env snd sup (Nomm.cons p q)) env code sup (Nomm.cons p q) := by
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
  exact cons_next env code PreOK.any hE hEP _ _ p q hp hq region hok hps G gE hst h1 h2 h3 h4 h5
    ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h6)

/-- **The law of the cons `[p q]`, `mono` `|`**, whatever soft calls are open, in every class of needs with
(PIECE), from the laws of `p` and `q`. -/
theorem law_cons (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hp : Law (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p)
    (hq : Law (Ents E) AnySoft (runLCS2 env snd sup q) env code sup q) :
    Law (Ents E) AnySoft (runLCS2 env snd sup (Nomm.cons p q)) env code sup (Nomm.cons p q) := by
  have hn := cons_nextS env snd code sup p q hE hEP hp.next hq.next
  refine ⟨?_, hn⟩
  intro goal region sa sb nex hr hflat hps hok hG hst
  cases goal with
  | next laz th => exact hflat.elim
  | pick z oo => exact cons_pickS env snd code sup p q hE hp.next hq.next z oo region hr hps hok
  | done =>
    -- the run toward `%done` is `+simple-next`, then the run toward the need of the new register
    let run' : CGoalL LS → List Nat → CMS TM (NextL LS) := fun g region =>
      match g with
      | CGoalL.pick _ _ => fun _ => none
      | g => runLCS2 env snd sup (Nomm.cons p q) g region
    have hn' : RunLawNG (Ents E) AnySoft run' env code sup (Nomm.cons p q) :=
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
    exact flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.any hrun hn' CGoalL.done region sa sb nex hr
      hflat hps hok hG hst

end Formalization.SkaModel.RunSpec
