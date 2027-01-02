import proofs.Link.Run.RunSM
import proofs.Link.Run.RunSMDrop
import proofs.Link.Support.GrowFormSoft
import proofs.Link.Compile.RunForm
import proofs.Total.RetRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The trap of `+run` over a run `RR`: what the two values of `mono` hand to the generic case

The case lemmas of the trap of `+run` that do not read `mono` are generated ONCE (`proofs/generated/tools/linkgen/spec-38.txt`, the
entries `..$@both..`): the model is `stepS (env e0) snd M lay (RR e0)` (`proofs/Total/RetRun.lean`), the text of the
walk with every call of `$` replaced by a run `RR e0`; the flag `mono` is a binder, `M` is the shape of the product at
that flag and `lay` is `+lay-of` at it.  A case takes

* `W : RunLawsM Le P E env e0` (the fields of the environment that do not change with the cache),
* `hRR`: the monotony of the run `RR` in the environment,

and concludes with `Grow (fun e => stepS (env e) snd M lay (RR e) ..)`.  Here are the two instances:

* mono `|`: `RR := fun e => runLCS2 (env e) snd`, `M := mine`, `lay := layOfR (env e0).rets`; `hRR` is `RunLaws.monoRR`, the laws are `W.toM`, and the
  conclusion is the walk's by `Grow.stepS2` (`runLCS2_step`);
* mono `&`: `RR := fun e => runSM (env e) snd` (`proofs/Link/Run/RunSM.lean`), `M := Rets.one`, `lay := layOf`; `hRR` is `RunLawsM.monoSM`, and the
  conclusion is the run's by `Grow.stepSM` (`runSM_step`: every nomm but the direct call and `%mean`).

No model of the compiler is opened.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

variable {ε κ : Type}
variable {Le : ε → ε → Prop} {P : κ → Prop} {E : κ → ε} {env : ε → CallEnv} {e0 : ε}

/-- **`hRR` at mono `|`**: the walk `runLCS2` grows with the environment. -/
theorem RunLaws.monoRR (W : RunLaws Le P E env e0) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (e e' : ε), Le e e' →
      SLe (runLCS2 (Map := TM) (env e) snd nm goal region) (runLCS2 (env e') snd nm goal region) :=
  fun nm goal region e e' h => runLCS2_le (W.le e e' h) snd nm goal region

/-- **`hRR` at mono `&`**: the run `runSM` grows with the environment. -/
theorem RunLawsM.monoSM (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (e e' : ε), Le e e' →
      SLe (runSM (env e) snd nm goal region) (runSM (env e') snd nm goal region) :=
  fun nm goal region e e' h => runSM_le (W.le e e' h) snd nm goal region

/-- `mine` and `rets` at the environments a case's conclusion speaks of are those at `e0`. -/
theorem RunLawsM.shape_ans {ι : Type} {R : κ → List ι → κ → Prop} {B : List ι → κ → ε → Prop}
    (W : RunLawsM Le P E env e0) (L : GrowLaws Le R E B) {c c' : κ} {asks : List ι} (hP : P c) (hP' : P c')
    (hR : R c asks c') :
    ((env (E c')).mine = (env e0).mine ∧ (env (E c')).rets = (env e0).rets) ∧
      ∀ e2, B asks c' e2 → (env e2).mine = (env e0).mine ∧ (env e2).rets = (env e0).rets :=
  ⟨⟨(W.drv c' hP').mine, (W.drv c' hP').rets⟩, fun e2 h2 =>
    ⟨((W.le _ _ (L.leB c asks c' e2 hR h2)).mine).trans (W.drv c hP).mine,
      ((W.le _ _ (L.leB c asks c' e2 hR h2)).rets).trans (W.drv c hP).rets⟩⟩

/-- The generic case's model at mono `&` is the run `runSM`, in every environment (not the direct call, not
`%mean`). -/
theorem stepS_funM (env : ε → CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat)
    (h2 : ∀ p q b key a, nm ≠ Nomm.n2 p q (some (b, key, a))) (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k) :
    (fun e => stepS (env e) snd Rets.one layOf (runSM (env e) snd) nm goal region) =
      (fun e => runSM (env e) snd nm goal region) :=
  funext fun e => (runSM_step nm goal region h2 hm).symm

/-- **The conclusion of a generic case, at mono `|`.**  The case is taken at one shape `mine` and one `+lay-of`; they are
those of the environment of the answer and of the environments of `B` (`hS`: `RunLawsM.shape_ans`). -/
theorem Grow.stepS2 {env : ε → CallEnv} {e0 : ε} {mine : Rets} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop} {r : NextL LS × GenSf TM}
    (hS : ((env t).mine = (env e0).mine ∧ (env t).rets = (env e0).rets) ∧
      ∀ e2, B e2 → (env e2).mine = (env e0).mine ∧ (env e2).rets = (env e0).rets)
    (hm : (env e0).mine = mine)
    (h : Grow (fun e => stepS (env e) snd mine (layOfR (env e0).rets) (runLCS2 (env e) snd) nm goal region) g t B r) :
    Grow (fun e => runLCS2 (env e) snd nm goal region) g t B r := by
  subst hm
  have key : ∀ e, (env e).mine = (env e0).mine ∧ (env e).rets = (env e0).rets →
      runLCS2 (env e) snd nm goal region =
        stepS (env e) snd (env e0).mine (layOfR (env e0).rets) (runLCS2 (env e) snd) nm goal region := fun e he => by
    rw [← he.1, ← he.2]; exact runLCS2_step (env e) snd nm goal region
  exact ⟨(congrFun (key t hS.1) g).trans h.1, fun e2 h2 => (congrFun (key e2 (hS.2 e2 h2)) g).trans (h.2 e2 h2)⟩

/-- **The conclusion of a generic case, at mono `&`.** -/
theorem Grow.stepSM {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop} {r : NextL LS × GenSf TM}
    (h2 : ∀ p q b key a, nm ≠ Nomm.n2 p q (some (b, key, a))) (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k)
    (h : Grow (fun e => stepS (env e) snd Rets.one layOf (runSM (env e) snd) nm goal region) g t B r) :
    Grow (fun e => runSM (env e) snd nm goal region) g t B r := by
  rw [stepS_funM env snd nm goal region h2 hm] at h
  exact h

/-- **The pure callee at mono `&`** (Hoon 4662 to 4671, read before the test of `mono`): at a direct call of a pure
callee under a `%next` goal that needs nothing, `runSM` is `stepS` of itself (the two texts are the same four
lines: `callLS` of `stepS`, `callDMS` of `runSM`). -/
theorem runSM_n2p (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (b : Bell)
    (key : Option Noun) (m : SiteK) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (hp : env.pure b = true) (hl : Lazy.noneEquivalentL laz = true) :
    runSM env snd (Nomm.n2 p q (some (b, key, m))) (CGoalL.next laz th) region =
      stepS env snd Rets.one layOf (runSM env snd) (Nomm.n2 p q (some (b, key, m))) (CGoalL.next laz th) region := by
  have hp' : (env.withMine Rets.one).pure b = true := hp
  simp only [runSM, stepS, callDMS, callLS, hp, hp', hl, Bool.and_self, ite_true]
  rfl

/-- **The conclusion of the generic case of the pure callee, at mono `&`.**  `pure` is read at the environment
of the answer and at the environments of `B` (`RunLawsM.pure_ans` below gives both from `pure` at `e0`). -/
theorem Grow.stepSMp {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell}
    {key : Option Noun} {m : SiteK} {laz : Lazy LS} {th : Jmp} {region : List Nat} {g : GenSf TM} {t : ε}
    {B : ε → Prop}
    {r : NextL LS × GenSf TM}
    (hl : Lazy.noneEquivalentL laz = true) (ht : (env t).pure b = true) (hB : ∀ e2, B e2 → (env e2).pure b = true)
    (h : Grow (fun e => stepS (env e) snd Rets.one layOf (runSM (env e) snd) (Nomm.n2 p q (some (b, key, m)))
      (CGoalL.next laz th) region) g t B r) :
    Grow (fun e => runSM (env e) snd (Nomm.n2 p q (some (b, key, m))) (CGoalL.next laz th) region) g t B r :=
  ⟨(congrFun (runSM_n2p (env t) snd p q b key m laz th region ht hl) g).trans h.1,
   fun e2 h2 => (congrFun (runSM_n2p (env e2) snd p q b key m laz th region (hB e2 h2) hl) g).trans (h.2 e2 h2)⟩

/-- `pure` at the environments a case's conclusion speaks of is `pure` at `e0`. -/
theorem RunLawsM.pure_ans {ι : Type} {R : κ → List ι → κ → Prop} {B : List ι → κ → ε → Prop}
    (W : RunLawsM Le P E env e0) (L : GrowLaws Le R E B) {c c' : κ} {asks : List ι} (hP : P c) (hP' : P c')
    (hR : R c asks c') :
    (env (E c')).pure = (env e0).pure ∧ ∀ e2, B asks c' e2 → (env e2).pure = (env e0).pure :=
  ⟨(W.drv c' hP').pure, fun e2 h2 => ((W.le _ _ (L.leB c asks c' e2 hR h2)).pure).trans (W.drv c hP).pure⟩

/-- `konst` at the environments a case's conclusion speaks of is `konst` at `e0` (the counterpart of `pure_ans`). -/
theorem RunLawsM.konst_ans {ι : Type} {R : κ → List ι → κ → Prop} {B : List ι → κ → ε → Prop}
    (W : RunLawsM Le P E env e0) (L : GrowLaws Le R E B) {c c' : κ} {asks : List ι} (hP : P c) (hP' : P c')
    (hR : R c asks c') :
    (env (E c')).konst = (env e0).konst ∧ ∀ e2, B asks c' e2 → (env e2).konst = (env e0).konst :=
  ⟨(W.drv c' hP').konst, fun e2 h2 => ((W.le _ _ (L.leB c asks c' e2 hR h2)).konst).trans (W.drv c hP).konst⟩

/-- **The conclusion of the generic case of `%mean` at a constant, at mono `&`** (`runSM_meanK`): the constant is
read at the environment of the answer and at the environments of `B` (`RunLawsM.konst_ans`). -/
theorem Grow.stepSMk {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun} {n : Noun} {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε}
    {B : ε → Prop} {r : NextL LS × GenSf TM}
    (ht : meanKonst (env t) b = some n) (hB : ∀ e2, B e2 → meanKonst (env e2) b = some n)
    (h : Grow (fun e => stepS (env e) snd Rets.one layOf (runSM (env e) snd) (Nomm.mean p b q body k) goal region) g t B r) :
    Grow (fun e => runSM (env e) snd (Nomm.mean p b q body k) goal region) g t B r :=
  ⟨(congrFun (runSM_meanK p q b body k ht goal region) g).trans h.1,
   fun e2 h2 => (congrFun (runSM_meanK p q b body k (hB e2 h2) goal region) g).trans (h.2 e2 h2)⟩

/-- **`%mean` with no constant at mono `&` is the run at the dynamic hint with the tag `%mean`** (Hoon 5001:
`$(nomm [%11 [%mean p.nomm] q.nomm body.nomm])`): `runSM_meanD`, then `runSM_step` backwards. -/
theorem runSM_meanD' (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (b : Bell)
    (body : Noun) (k : Option Noun) (hk : meanKonst env b = Option.none) (goal : CGoalL LS) (region : List Nat) :
    runSM env snd (Nomm.mean p b q body k) goal region =
      runSM env snd (Nomm.n11d Tag.mean p q body) goal region := by
  rw [runSM_meanD p q b body k hk goal region]
  exact (runSM_step (Nomm.n11d Tag.mean p q body) goal region (by intro _ _ _ _ _ h; cases h)
    (by intro _ _ _ _ _ h; cases h)).symm

/-- **The conclusion of `%mean` with no constant, at mono `&`**: the answer of the run at the dynamic hint. -/
theorem Grow.stepSMd {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun} {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε}
    {B : ε → Prop} {r : NextL LS × GenSf TM}
    (ht : meanKonst (env t) b = Option.none) (hB : ∀ e2, B e2 → meanKonst (env e2) b = Option.none)
    (h : Grow (fun e => runSM (env e) snd (Nomm.n11d Tag.mean p q body) goal region) g t B r) :
    Grow (fun e => runSM (env e) snd (Nomm.mean p b q body k) goal region) g t B r :=
  ⟨(congrFun (runSM_meanD' (env t) snd p q b body k ht goal region) g).trans h.1,
   fun e2 h2 => (congrFun (runSM_meanD' (env e2) snd p q b body k (hB e2 h2) goal region) g).trans (h.2 e2 h2)⟩

/-- The constant of a `%mean` at the environments of a conclusion, from the tie `hkonst` of the trap at `e0`. -/
theorem RunLawsM.meanKonst_ans {ι : Type} {R : κ → List ι → κ → Prop} {B : List ι → κ → ε → Prop}
    (W : RunLawsM Le P E env e0) (L : GrowLaws Le R E B) {c c' : κ} {asks : List ι} (hP : P c) (hP' : P c')
    (hR : R c asks c') {b : Bell} {v : Option Noun} (h0 : (env e0).konst b = v) :
    meanKonst (env (E c')) b = v ∧ ∀ e2, B asks c' e2 → meanKonst (env e2) b = v := by
  obtain ⟨h1, h2⟩ := W.konst_ans L hP hP' hR
  exact ⟨by unfold meanKonst; rw [h1]; exact h0, fun e2 he2 => by unfold meanKonst; rw [h2 e2 he2]; exact h0⟩

/-- **`$` of `+run` at mono `&`, re-entered at a nomm that the trap built itself** (Hoon 5001: `$(nomm [%11 [%mean
p.nomm] q.nomm body.nomm])`): the run `runSM` under a name of its own.  It is the model of the generated entry
`..$@mono-mean-open` (`proofs/generated/tools/linkgen/spec-38.txt`), which opens this name and leaves `runSM` closed: the run at the new
nomm is the entry's induction hypothesis. -/
def runSMre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (goal : CGoalL LS)
    (region : List Nat) : CMS TM (NextL LS) :=
  runSM env snd nm goal region

end Formalization.Link
