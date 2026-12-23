import lemmas.Link.Drv.GrowK

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the links of `+run` and `+run-shape` take in the growing form (track DRV, run three)

The trap of `+run` (and the gate of `+run-shape`) is linked by the link scripts to the model's walk, a function of
an ENVIRONMENT, in track DRV's `ArmGrow` text (`Grow.lean`): the theorem is proved by the induction of the model
at the DRIVING environment `e0`, and its conjunct speaks of `fun e => walk (env e) ..` at every environment.  Two
things are needed at the sites of the walk, and both are stated here once, over an abstract order `Le` of
environments, so that the entry of the arm has ONE binder for them:

* the MONOTONY of the front part of every bind (`armGrow_bind`): for a recursive call it is the walk's own
  monotony (`runLCS2_le`, `runLCHR_le`, `runShape_le` of `lemmas/Total/WalkMono.lean`), for the read of a need
  the field `need` of the order;
* the CONGRUENCE of a branch whose condition reads the environment (`armGrow_congr`): the fields that do not
  change with the cache (`pure`, `ring`, `cod`, `konst`; `jet` for the shape walk) are those of `e0` in every
  environment above the environment `E c` of a cache `c` with `P c`; the sure need and the test `sof` at a callee
  `b` are those of `e0` in every environment above `E c1`, where `c1` is the cache BEHIND the read of the need of
  `b` (`+callee-need`): there the environment has the need, which is all that `CallLe.sure` / `CallLe.sof` ask.
  `ArmGrow.tight` hands that fact to the rest of the branch (`armGrow_bind` passes `run1 c1` on).

`RunLaws`, `RunLawsM`, `ShapeLaws` are the binders (for `+run` at mono `|`, at mono `&`, for `+run-shape`).
No model of the compiler is opened.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

variable {ε σ α κ ι : Type}

/-- **The TIGHT half of an arm's theorem, handed to what follows**: the model returns under the environment of
the end cache.  (`armGrow_bind` gives the rest of a branch `P c1` and `run1 c1`; with this the rest knows what
the front part read.) -/
theorem ArmGrow.tight {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → StateT σ Option α} {g : σ} {c : κ} {r : α × σ} {run : κ → Prop} (h : ArmGrow R P E B M g c r run) :
    ArmGrow R P E B M g c r (fun c' => run c' ∧ M (E c') g = some r) := by
  obtain ⟨c', a, hR, hP, hG, hr⟩ := h
  exact ⟨c', a, hR, hP, hG, hr, hG.1⟩

/-- The same for a part `ε → σ → Option ρ`. -/
theorem ArmGrowK.tight {ρ : Type} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} {M : ε → σ → Option ρ} {g : σ} {c : κ} {r : ρ} {run : κ → Prop}
    (h : ArmGrowK R P E B M g c r run) : ArmGrowK R P E B M g c r (fun c' => run c' ∧ M (E c') g = some r) := by
  obtain ⟨c', a, hR, hP, hG, hr⟩ := h
  exact ⟨c', a, hR, hP, hG, hr, hG.1⟩

/-- The read of a need, lifted into the walk (track PIL's `readM`, written out). -/
theorem need_read {f : ε → Option α} {e : ε} {g : σ} {a : α}
    (h : (fun s => (f e).map fun v => (v, s) : StateT σ Option α) g = some (a, g)) : f e = some a := by
  cases hf : f e with
  | none =>
    have h' : (f e).map (fun v => (v, g)) = some (a, g) := h
    rw [hf] at h'
    cases h'
  | some v =>
    have h' : (f e).map (fun v => (v, g)) = some (a, g) := h
    rw [hf] at h'
    cases h'
    rfl

/-! ## `+run` at mono `|` -/

/-- **The environment `a` of a cache reads as the driving environment `d`**: the fields that the cache does not
change are equal; the sure need and the test `sof` agree at a bell where both have the same need. -/
structure CallAgree (a d : CallEnv) : Prop where
  pure : a.pure = d.pure
  ring : a.ring = d.ring
  cod : a.cod = d.cod
  konst : a.konst = d.konst
  sure : ∀ b nd, a.need b = some nd → d.need b = some nd → a.sure b = d.sure b
  sof : ∀ m p q b nd nd', a.need b = some nd' → d.need b = some nd' → a.sof m p q b nd = d.sof m p q b nd
  sofThis : ∀ m p q b, d.sof m p q b NeedOrd.this = false

/-- **What the link of `+run` at mono `|` takes of the environments** (one binder of its entry): the order of
the laws is below `CallLe`, and the environment of a cache with `P` reads as the driving environment `e0`. -/
structure RunLaws (Le : ε → ε → Prop) (P : κ → Prop) (E : κ → ε) (env : ε → CallEnv) (e0 : ε) : Prop where
  le : ∀ e e', Le e e' → CallLe (env e) (env e')
  drv : ∀ c, P c → CallAgree (env (E c)) (env e0)

section Run

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]
variable {Le : ε → ε → Prop} {P : κ → Prop} {E : κ → ε} {env : ε → CallEnv} {e0 : ε}

/-- The monotony of a recursive call of the walk (the premise `hm` of `armGrow_bind`). -/
theorem RunLaws.mono (W : RunLaws Le P E env e0) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (sup : Option Nomm)
    (goal : CGoalL S) (region : List Nat) :
    ∀ e e', Le e e' → SLe (runLCS2 (Map := Map) (env e) snd sup nm goal region)
      (runLCS2 (env e') snd sup nm goal region) :=
  fun e e' h => runLCS2_le (W.le e e' h) snd nm sup goal region

/-- The monotony of the read of a need (the leaf `+callee-need`). -/
theorem RunLaws.monoNeed (W : RunLaws Le P E env e0) (b : Bell) :
    ∀ e e', Le e e' → SLe (fun s => ((env e).need b).map fun v => (v, s) : StateT σ Option NeedOrd)
      (fun s => ((env e').need b).map fun v => (v, s)) := by
  intro e e' h s r hr
  cases hn : (env e).need b with
  | none =>
    have hr' : ((env e).need b).map (fun v => (v, s)) = some r := hr
    rw [hn] at hr'
    cases hr'
  | some nd =>
    have hr' : ((env e).need b).map (fun v => (v, s)) = some r := hr
    show ((env e').need b).map (fun v => (v, s)) = some r
    rw [(W.le e e' h).need b nd hn]
    rw [hn] at hr'
    exact hr'

theorem RunLaws.pure (W : RunLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).pure = (env e0).pure := (W.le _ _ hl).pure.trans (W.drv c hP).pure

theorem RunLaws.ring (W : RunLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).ring = (env e0).ring := (W.le _ _ hl).ring.trans (W.drv c hP).ring

theorem RunLaws.cod (W : RunLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).cod = (env e0).cod := (W.le _ _ hl).cod.trans (W.drv c hP).cod

theorem RunLaws.konst (W : RunLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).konst = (env e0).konst := (W.le _ _ hl).konst.trans (W.drv c hP).konst

/-- **The sure need of a callee whose need was read**: `c1` is the cache behind the read (`h1`: its environment
has the need, the TIGHT half of the leaf; `h0`: the branch the model took at `e0`). -/
theorem RunLaws.sure (W : RunLaws Le P E env e0) {c1 : κ} (hP : P c1) {b : Bell} {nd : NeedOrd}
    (h1 : (env (E c1)).need b = some nd) (h0 : (env e0).need b = some nd) {e : ε} (hl : Le (E c1) e) :
    (env e).sure b = (env e0).sure b :=
  ((W.le _ _ hl).sure b nd h1).trans ((W.drv c1 hP).sure b nd h1 h0)

/-- **The test `sof` at a callee whose need was read.** -/
theorem RunLaws.sof (W : RunLaws Le P E env e0) {c1 : κ} (hP : P c1) {b : Bell} {nd : NeedOrd}
    (h1 : (env (E c1)).need b = some nd) (h0 : (env e0).need b = some nd) {e : ε} (hl : Le (E c1) e)
    (m p q : Nomm) (nd' : NeedOrd) : (env e).sof m p q b nd' = (env e0).sof m p q b nd' :=
  ((W.le _ _ hl).sof m p q b nd' nd h1).trans ((W.drv c1 hP).sof m p q b nd' nd h1 h0)

/-- **The test `sof` at the need `this`** (a call with a cell key, Hoon 4003: no need is read): false in every
environment in play. -/
theorem RunLaws.sofThis (W : RunLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e)
    (m p q : Nomm) (b : Bell) : (env e).sof m p q b NeedOrd.this = (env e0).sof m p q b NeedOrd.this :=
  ((W.le _ _ hl).sofThis' m p q b).trans ((W.drv c hP).sofThis m p q b).symm

end Run

/-! ## `+run` at mono `&` -/

/-- The fields that the walk at mono `&` reads beside the needs. -/
structure CallAgreeM (a d : CallEnv) : Prop where
  pure : a.pure = d.pure
  ring : a.ring = d.ring
  cod : a.cod = d.cod
  konst : a.konst = d.konst

/-- **What the link of `+run` at mono `&` takes of the environments.** -/
structure RunLawsM (Le : ε → ε → Prop) (P : κ → Prop) (E : κ → ε) (env : ε → CallEnv) (e0 : ε) : Prop where
  le : ∀ e e', Le e e' → CallLeM (env e) (env e')
  drv : ∀ c, P c → CallAgreeM (env (E c)) (env e0)

theorem RunLaws.toM {Le : ε → ε → Prop} {P : κ → Prop} {E : κ → ε} {env : ε → CallEnv} {e0 : ε}
    (W : RunLaws Le P E env e0) : RunLawsM Le P E env e0 :=
  ⟨fun e e' h => (W.le e e' h).toCallLeM, fun c hP =>
    ⟨(W.drv c hP).pure, (W.drv c hP).ring, (W.drv c hP).cod, (W.drv c hP).konst⟩⟩

section RunM

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]
variable {Le : ε → ε → Prop} {P : κ → Prop} {E : κ → ε} {env : ε → CallEnv} {e0 : ε}

theorem RunLawsM.mono (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (sup : Option Nomm)
    (goal : CGoalL S) (region : List Nat) :
    ∀ e e', Le e e' → SLe (runLCHR (Map := Map) (env e) snd true sup nm goal region)
      (runLCHR (env e') snd true sup nm goal region) :=
  fun e e' h => runLCHR_le (W.le e e' h) snd nm sup goal region

theorem RunLawsM.monoNeed (W : RunLawsM Le P E env e0) (b : Bell) :
    ∀ e e', Le e e' → SLe (fun s => ((env e).need b).map fun v => (v, s) : StateT σ Option NeedOrd)
      (fun s => ((env e').need b).map fun v => (v, s)) := by
  intro e e' h s r hr
  cases hn : (env e).need b with
  | none =>
    have hr' : ((env e).need b).map (fun v => (v, s)) = some r := hr
    rw [hn] at hr'
    cases hr'
  | some nd =>
    have hr' : ((env e).need b).map (fun v => (v, s)) = some r := hr
    show ((env e').need b).map (fun v => (v, s)) = some r
    rw [(W.le e e' h).need b nd hn]
    rw [hn] at hr'
    exact hr'

theorem RunLawsM.pure (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).pure = (env e0).pure := (W.le _ _ hl).pure.trans (W.drv c hP).pure

theorem RunLawsM.ring (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).ring = (env e0).ring := (W.le _ _ hl).ring.trans (W.drv c hP).ring

theorem RunLawsM.cod (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).cod = (env e0).cod := (W.le _ _ hl).cod.trans (W.drv c hP).cod

theorem RunLawsM.konst (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).konst = (env e0).konst := (W.le _ _ hl).konst.trans (W.drv c hP).konst

end RunM

/-! ## `+run-shape` -/

/-- **The shape environment `a` of a cache reads as the driving environment `d`.** -/
structure ShapeAgree (a d : ShapeEnv) : Prop where
  jet : a.jet = d.jet
  pure : a.pure = d.pure
  cod : a.cod = d.cod
  konst : a.konst = d.konst
  sure : ∀ b nd, a.need b = some nd → d.need b = some nd → a.jet b = false → a.sure b = d.sure b

/-- **What the link of `+run-shape` takes of the environments.** -/
structure ShapeLaws (Le : ε → ε → Prop) (P : κ → Prop) (E : κ → ε) (env : ε → ShapeEnv) (e0 : ε) : Prop where
  le : ∀ e e', Le e e' → ShapeLe (env e) (env e')
  drv : ∀ c, P c → ShapeAgree (env (E c)) (env e0)

section Shape

variable {S : Type} [HoonSet S]
variable {Le : ε → ε → Prop} {P : κ → Prop} {E : κ → ε} {env : ε → ShapeEnv} {e0 : ε}

theorem ShapeLaws.mono (W : ShapeLaws Le P E env e0) (nm : Nomm) (sup : Option Nomm) (goal : GoalS S) :
    ∀ e e', Le e e' → SLe (runShape (S := S) (env e) sup nm goal) (runShape (env e') sup nm goal) :=
  fun e e' h => runShape_le (W.le e e' h) nm sup goal

theorem ShapeLaws.monoNeed (W : ShapeLaws Le P E env e0) (b : Bell) :
    ∀ e e', Le e e' → SLe (fun s => ((env e).need b).map fun v => (v, s) : StateT σ Option NeedOrd)
      (fun s => ((env e').need b).map fun v => (v, s)) := by
  intro e e' h s r hr
  cases hn : (env e).need b with
  | none =>
    have hr' : ((env e).need b).map (fun v => (v, s)) = some r := hr
    rw [hn] at hr'
    cases hr'
  | some nd =>
    have hr' : ((env e).need b).map (fun v => (v, s)) = some r := hr
    show ((env e').need b).map (fun v => (v, s)) = some r
    rw [(W.le e e' h).need b nd hn]
    rw [hn] at hr'
    exact hr'

theorem ShapeLaws.jet (W : ShapeLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).jet = (env e0).jet := (W.le _ _ hl).jet.trans (W.drv c hP).jet

theorem ShapeLaws.pure (W : ShapeLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).pure = (env e0).pure := (W.le _ _ hl).pure.trans (W.drv c hP).pure

theorem ShapeLaws.cod (W : ShapeLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).cod = (env e0).cod := (W.le _ _ hl).cod.trans (W.drv c hP).cod

theorem ShapeLaws.konst (W : ShapeLaws Le P E env e0) {c : κ} (hP : P c) {e : ε} (hl : Le (E c) e) :
    (env e).konst = (env e0).konst := (W.le _ _ hl).konst.trans (W.drv c hP).konst

/-- **The sure need of a callee whose need was read and that is no jet.** -/
theorem ShapeLaws.sure (W : ShapeLaws Le P E env e0) {c1 : κ} (hP : P c1) {b : Bell} {nd : NeedOrd}
    (h1 : (env (E c1)).need b = some nd) (h0 : (env e0).need b = some nd) (hj : (env e0).jet b = false)
    {e : ε} (hl : Le (E c1) e) : (env e).sure b = (env e0).sure b := by
  have hj1 : (env (E c1)).jet b = false := by rw [(W.drv c1 hP).jet]; exact hj
  exact ((W.le _ _ hl).sure b nd h1 hj1).trans ((W.drv c1 hP).sure b nd h1 h0 hj1)

end Shape

end Formalization.Link

#print axioms Formalization.Link.ArmGrow.tight
#print axioms Formalization.Link.RunLaws.mono
#print axioms Formalization.Link.RunLaws.sure
#print axioms Formalization.Link.RunLaws.sof
#print axioms Formalization.Link.RunLaws.sofThis
#print axioms Formalization.Link.RunLawsM.mono
#print axioms Formalization.Link.ShapeLaws.mono
#print axioms Formalization.Link.ShapeLaws.sure
