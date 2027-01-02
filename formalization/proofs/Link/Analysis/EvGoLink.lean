import proofs.generated.Link.Ev.SecondFact.s8_ev_go_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_1
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_2
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_3
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_4
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_5
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_6
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_7
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_8
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_9
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_10
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11s
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11d
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11f
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11x
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11y
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_atom
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_cons
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_more

/-!
# The Nock of `+go:ev` computes `goF`

The generator proves a level of `+go` for each form of the formula, with what the arm returns where it calls itself
as a premise (`GoRuns`, proofs/Link/Analysis/EvGo.lean).  Here the forms are put together and the premise is
discharged by induction on the fuel.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock Hoon SkaModel SkaModel.Ana Compiler Gen.Ev

/-- The formula of `+go:ev`. -/
noncomputable abbrev evGoFol : Noun := formula33

/-- What the links of `+go:ev` ask of the door of a run. -/
structure EvCtx (D : EvDoor) (reg : Total.Regs) (ctx : Noun) : Prop where
  suk : slot? 12 ctx = some D.suk.toNoun
  regs : slot? 26 ctx = some reg.toNoun
  lib : slot? 31 ctx = some Pill.lib
  chain : D.chain = reg.chainCape
  l1 : slot? 65535 ctx = some Pill.layer1
  l2 : slot? 32767 ctx = some Pill.layer2
  sta : StaNo D
  src : slot? 222 ctx = some D.src
  kok : slot? 223 ctx = some D.kok.toNoun
  hot : slot? 54 ctx = some (A 0)
  batt : slot? 214 ctx = some reg.batt.jugNoun

theorem goTop_runs {lib : Lib} {ctx : Noun} (hctx : fits store go_1_context ctx) {D : EvDoor} {reg : Total.Regs}
    (h : EvCtx D reg ctx) {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (hk : GoKeeps g run)
    (hrun : GoRuns lib evGoFol ctx g run) : GoRuns lib evGoFol ctx (g + 1) (goTop D run) := by
  obtain ⟨hsuk, hreg, hlib, hchain, hl1, hl2, hsta, hsrc, hkok, hhot, hbatt⟩ := h
  intro s f st r e hs hst gul tr
  rcases f with a | ⟨a | ⟨p, q⟩, t⟩
  · exact «s8/ev/go@atom».link lib hctx D reg run g s a st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
  · rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · exact «s8/ev/go@0».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@1».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@2».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@3».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@4».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@5».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@6».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@7».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@8».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@9».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@10».link lib hctx D reg run g s t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · rcases t with a | ⟨b | ⟨b | ⟨p, q⟩, d⟩, c⟩
      · exact «s8/ev/go@11x».link lib hctx D reg run g s a st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
      · exact «s8/ev/go@11s».link lib hctx D reg run g s b c st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
      · by_cases hb : b = 1953718630
        · subst hb
          exact «s8/ev/go@11f».link lib hctx D reg run g s d c st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
        · exact «s8/ev/go@11d».link lib hctx D reg run g s b d c st hb hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
      · exact «s8/ev/go@11y».link lib hctx D reg run g s p q d c st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
    · exact «s8/ev/go@more».link lib hctx D reg run g s n t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr
  · exact «s8/ev/go@cons».link lib hctx D reg run g s p q t st hsuk hreg hlib hchain hl1 hl2 hsta hsrc hkok hhot hbatt hk hrun hs hst r e gul tr

/-- **The Nock of `+go:ev` returns what `goF` returns.** -/
theorem goF_runs {lib : Lib} {ctx : Noun} (hctx : fits store go_1_context ctx) {D : EvDoor} {reg : Total.Regs}
    (h : EvCtx D reg ctx) : ∀ g, GoRuns lib evGoFol ctx g (D.goF g)
  | 0 => fun s f st r e hs hst => by
    have h0 : st.fel = 0 := Nat.le_zero.1 hst.fel
    have hk : GoKeeps 0 (fun _ _ _ => (none : EvR FinMap EvVal)) := fun _ _ _ _ e => by cases e
    have hr : GoRuns lib evGoFol ctx 0 (fun _ _ _ => none) := fun _ _ _ _ e => by cases e
    refine goTop_runs hctx h hk hr s f st r ?_ hs hst.up
    rw [EvDoor.goF.eq_def] at e
    unfold goTop
    rw [ite_eq_left h0]
    exact e
  | g + 1 => fun s f st r e => by
    rw [goF_succ] at e
    exact goTop_runs hctx h (goF_keeps D g) (goF_runs hctx h g) s f st r e

end Link
end Formalization
