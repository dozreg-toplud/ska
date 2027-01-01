import proofs.Sound.Run.RunBlurTrace
import proofs.Sound.Run.RunSixLaw
import proofs.Sound.Run.RunNext
import proofs.Sound.Run.NommAWalk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The laws at the answers of the reference: the forms before the answers were a parameter

The walk of (RUN) is over `nommA` at any answers `ans` that the oracle of the code stands for (`OracleAtA`).  At
the answers of the reference itself (`CallAns.ref code (A 0)`: a direct call answered by `nommF` of the callee
with the fuel below, an indirect call by `minkF`) `nommA` IS `nommF` at every fuel (`nommA_ref`), and `OracleAt`
gives `OracleAtA` with nothing added (`OracleAtA.ofRef`: the answers grow with the fuel by `nommF_succ_le`, do
not read the content of mean frames by `nommF_blur`, and the three guarded fields are their guards).  So every
law in the form over answers gives the form it had before: `RunEqA.ref`, `RunEqNA.ref`, `RunLawGA.ref`,
`RunLawNGA.ref`, `LawA.ref`.  The roots of the walk are restated under their old names from these
(`RunClose.lean`, `RunSoftEmit.lean`); `proofs/Sound/Compile`, `proofs/Total` and `proofs/Sound/Backward` read those.

No premise.
-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {σ : Type}
variable {gul : Noun}

/-- The answer of the reference at a bell that has code. -/
theorem ref_ask {code : Bell → Option Nomm} {gul : Noun} {n : Nat} {t : Trace} {x : Noun} {b : Bell} {nm : Nomm}
    (hb : code b = some nm) : (CallAns.ref code gul).ask n t x b = nommF libT gul code n t x nm := by
  show (code b).bind (fun nb => nommF libT gul code n t x nb) = _
  rw [hb]; rfl

/-- The reference has no answer at a bell without code. -/
theorem ref_ask_none {code : Bell → Option Nomm} {gul : Noun} {n : Nat} {t : Trace} {x : Noun} {b : Bell}
    (hb : code b = none) : (CallAns.ref code gul).ask n t x b = none := by
  show (code b).bind (fun nb => nommF libT gul code n t x nb) = _
  rw [hb]; rfl

/-- An answer of the reference is at a bell that has code. -/
theorem ref_ask_some {code : Bell → Option Nomm} {gul : Noun} {n : Nat} {t : Trace} {x : Noun} {b : Bell}
    {r : Tone} (hr : (CallAns.ref code gul).ask n t x b = some r) :
    ∃ nb, code b = some nb ∧ nommF libT gul code n t x nb = some r := by
  cases hb : code b with
  | none => rw [ref_ask_none hb] at hr; cases hr
  | some nb => rw [ref_ask hb] at hr; exact ⟨nb, rfl, hr⟩

/-- **`OracleAt` is `OracleAtA` at the answers of the reference.** -/
theorem OracleAtA.ofRef {O : Oracle σ} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (h : OracleAt (gul := gul) O code env.need n k) (hR : OracleRetsAt O gul env.rets) :
    OracleAtA O (CallAns.ref code gul) gul code env n k where
  rets := hR
  args := fun st b nm x vals t r m hm hb hx hv hr _ =>
    h.args st b nm x vals t r m hm hb hx hv (by rw [← ref_ask hb]; exact hr)
  subj := fun st b nm x t r m hm hb hx hr _ => h.subj st b nm x t r m hm hb hx (by rw [← ref_ask hb]; exact hr)
  soft := fun st b nm nd x y t r m hm hb hn hx hy hr _ =>
    h.soft st b nm nd x y t r m hm hb hn hx hy (by rw [← ref_ask hb]; exact hr)
  nok := fun st u f r m hm hr => h.nok st u f r m hm hr
  trace := h.trace
  mean := MeanFrames.coarse env code
  mono := fun m t x b r hr => by
    obtain ⟨nb, hb, hr'⟩ := ref_ask_some hr
    rw [ref_ask hb]
    exact nommF_succ_le libT gul code m t x nb r hr'
  monoN := fun m t u f r hr => minkF_succ libT gul m t u f r hr
  mkTr := fun m t u f => minkF_trace libT gul m t u f
  prod := fun m t x b v hr => by
    obtain ⟨nb, hb, hr'⟩ := ref_ask_some hr
    exact ⟨nb, m, hb, hr'⟩
  prodN := fun m u f v hr => ⟨m, hr⟩
  tr := fun m b x t t' ht => by
    cases hb : code b with
    | none => rw [ref_ask_none hb, ref_ask_none hb]
    | some nb =>
      rw [ref_ask hb, ref_ask hb]
      exact nommF_blur code gul m t t' x nb ht
  frm := fun b k trap => rfl
  pure := fun hp m b nb hpb hb x hx t r hr => hp b nb hpb hb x hx m t r (by rw [← ref_ask hb]; exact hr)
  sure := fun m b ned hn hns hs nb hb x hx hp t r hr => hs nb hb x hx hp m t r (by rw [← ref_ask hb]; exact hr)
  read := fun hrd m b nb hb x hx z a hz hza t r hr =>
    hrd b nb hb x hx z a hz hza m t r (by rw [← ref_ask hb]; exact hr)

/-- **(RUN) at one call toward a goal without a need, at the answers of the reference**: the form before the
answers were a parameter. -/
theorem RunEqA.ref {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {goal : CGoalL LS}
    {sa sb : GenSf TM} {nex : NextL LS} {mine : Rets}
    (h : RunEqA (CallAns.ref code gul) gul env code nm goal sa sb nex mine) :
    RunEq (gul := gul) env code nm goal sa sb nex (mine := mine) := by
  intro σ w subj rs fuel f h1 h2 h3 h4 hO hR hF hr hs
  obtain ⟨f', he⟩ := h w subj rs fuel f h1 h2 h3 h4 (OracleAtA.ofRef hO hR) hF hr (by rw [nommA_ref]; exact hs)
  refine ⟨f', ?_⟩
  unfold eqRUNSA at he
  rw [nommA_ref] at he
  exact he

/-- **(RUN) at one call toward a goal with a need, at the answers of the reference.** -/
theorem RunEqNA.ref {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {laz : Lazy LS}
    {th : Jmp} {sa sb : GenSf TM} {nex : NextL LS}
    (h : RunEqNA (CallAns.ref code gul) gul env code nm laz th sa sb nex) :
    RunEqN (gul := gul) env code nm laz th sa sb nex := by
  intro σ w subj rs fuel f h1 h2 h3 h4 hO hR hF hr hs
  obtain ⟨f', he⟩ := h w subj rs fuel f h1 h2 h3 h4 (OracleAtA.ofRef hO hR) hF hr (by rw [nommA_ref]; exact hs)
  refine ⟨f', ?_⟩
  unfold eqRUNSA at he
  rw [nommA_ref] at he
  exact he

theorem RunLawGA.ref {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {mine : Rets}
    (h : RunLawGA (CallAns.ref code gul) gul G pre run env code nm mine) :
    RunLawG (gul := gul) G pre run env code nm (mine := mine) := by
  intro goal region sa sb nex hr hf hp hok hg hst
  obtain ⟨a, b, c, d⟩ := h goal region sa sb nex hr hf hp hok hg hst
  exact ⟨a, b, c.ref, d⟩

theorem RunLawNGA.ref {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} (h : RunLawNGA (CallAns.ref code gul) gul G pre run env code nm) :
    RunLawNG (gul := gul) G pre run env code nm := by
  intro laz th region sa sb nex hr hp hok hg hG hst
  obtain ⟨a, b, c, d⟩ := h laz th region sa sb nex hr hp hok hg hG hst
  exact ⟨a, b, c.ref, d⟩

/-- **The law of a nomm at the answers of the reference**: the form before the answers were a parameter. -/
theorem LawA.ref {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {mine : Rets}
    (h : LawA (CallAns.ref code gul) gul G pre run env code nm mine) :
    Law (gul := gul) G pre run env code nm (mine := mine) :=
  ⟨h.flat.ref, h.next.ref⟩

end Formalization.SkaModel.RunSpec
