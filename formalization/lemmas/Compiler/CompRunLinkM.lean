import lemmas.Compiler.CompRunLink

/-! # The run link on a run state, and `%7` of `+run` stated once on it (track M23)

The run link on a run state `M : RunSt` (`CompRunStDef.lean`) sits here, directly above
`CompRunLink.lean` (the Nock of `+run`'s dispatch), so that every case of `+run` linked below the
towers can be an instance of a lemma stated once.  Moved here unchanged by track M23 from
`CompRunStTen.lean`: `LinkM`, `linkM_congr`, `YOkM`, `YOkM.step`, `yOkM_eq`.

**`linkM_seven`**: the case `%7` of `+run` on ANY run state, against any two models `R0`, `R1` in its
monad (`R1`: the model with `sup` set to `p`, the Hoon's `$(nomm q.nomm, sup `p.nomm)`) whose case is
`q` against `R1`, then `p` against `R0` at the goal `q` returned (`hR`, the model's equation of the
case).  Its instances: `linkT_seven` (at `MT`, moved here from `CompRunStSeven.lean`, which is gone),
`comp_run_n7` (against `runL`, moved here from `CompRunLink.lean`), `comp_run_n7C` (`runLC`,
`CompRunCall.lean`), `comp_run_n7TQ` (`MQ`, `CompRunSoftClass.lean`), `comp_run_n7TS` and
`comp_run_n7TS2` (`MS`, `CompRunSoftDefs.lean`, `CompRunSoftChain2.lean`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The run link on a run state (moved here from `CompRunStTen.lean` by track M23) -/

/-- **The run link against a model with the state `M`.** -/
def LinkM (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (s : M.σ) : Prop :=
  ∀ (x : GenRest) (mono sup : Noun), M.pre s x → X x mono sup → ∃ x', Y x x' ∧
    nock (crSubj mono n.toNoun goal.toNoun (listNoun A region) sup (compCore (M.g s) x ctx)) crDol
      = (R n goal region s).map fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))

/-- The link depends on the model only at its state. -/
theorem linkM_congr {M : RunSt} {ctx : Noun} {R R' : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {s : M.σ} (he : R n goal region s = R' n goal region s)
    (h : LinkM M R ctx X Y n goal region s) : LinkM M R' ctx X Y n goal region s := by
  intro x mono sup hs hX
  obtain ⟨x', hy, hr⟩ := h x mono sup hs hX
  exact ⟨x', hy, by rw [hr, he]⟩

/-- **What the threading asks of `X` and `Y` at the state `M`**: `YOk` at `MT`, `YOkS` at `MS`. -/
structure YOkM (M : RunSt) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) : Prop where
  refl : ∀ x, Y x x
  trans : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z
  pres : ∀ {x y : GenRest} {mono sup : Noun}, X x mono sup → Y x y → X y mono sup
  keep : ∀ {s : M.σ} {x y : GenRest} (s' : M.σ), M.pre s x → Y x y → M.pre s' (M.out s' y)
  outY : ∀ {x y : GenRest} (s : M.σ), Y x y → Y x (M.out s y)
  outX : ∀ {x : GenRest} {mono sup : Noun} (s : M.σ), X x mono sup → X (M.out s x) mono sup

/-- After a sub-run that left the state `s'` and the rest `y`: the rest the next step starts from
is `M.out s' y`, which `pre` and `X` admit and `Y` relates to the start. -/
theorem YOkM.step {M : RunSt} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkM M X Y)
    {s : M.σ} {x y : GenRest} {mono sup : Noun} (s' : M.σ) (hx : M.pre s x) (hX : X x mono sup) (hy : Y x y) :
    M.pre s' (M.out s' y) ∧ X (M.out s' y) mono sup ∧ Y x (M.out s' y) :=
  ⟨h.keep s' hx hy, h.outX s' (h.pres hX hy), h.outY s' hy⟩

/-- With the rest unchanged (`Y` is `=`) the threading asks nothing at `MT`. -/
theorem yOkM_eq : YOkM MT X (· = ·) := by
  refine ⟨fun _ => rfl, fun h h' => h.trans h', fun hX h => h ▸ hX, ?_, fun _ h => h, fun _ hX => hX⟩
  intro _ _ _ _ hx h
  subst h
  exact hx

/-! ## `%7` of `+run` stated once (track M23) -/

/-- **The case `%7` of `+run` on any run state, against any two models, threaded**: `q` against `R1`
at the rest `x`, giving `x1`, then `p` against `R0` at the state and rest `q` left, with the goal `q`
returned. -/
theorem linkM_seven (M : RunSt) (hYk : YOkM M X Y) (R0 R1 : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (goal : CGoalL CSet) (region : List Nat) (s : M.σ)
    (hR : R0 (Nomm.n7 p q) goal region s = (R1 q goal region >>= fun nex => R0 p nex.goal region) s)
    {Xq : GenRest → Noun → Noun → Prop}
    (hq : LinkM M R1 ctx Xq Y q goal region s)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex s1, R1 q goal region s = some (nex, s1) → LinkM M R0 ctx X Y p nex.goal region s1) :
    LinkM M R0 ctx X Y (Nomm.n7 p q) goal region s := by
  intro x mono sup hx hX
  obtain ⟨x1, hy1, h1⟩ := hq x mono (C (A 0) p.toNoun) hx (hXq x mono sup hX)
  simp only [crSubj, compCore] at h1
  simp only [Nomm.toNoun]
  rw [cr_disp_n7]
  cases e : R1 q goal region s with
  | none =>
    rw [e] at h1
    refine ⟨x1, hy1, ?_⟩
    simp only [compCore]
    generalize comp.door = Dr at h1 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, h1, hR, e, bind, StateT.bind]
  | some r =>
    obtain ⟨nex, s1⟩ := r
    rw [e] at h1
    obtain ⟨hk, hX1, hY1⟩ := hYk.step s1 hx hX hy1
    obtain ⟨x2, hy2, h2⟩ := hp nex s1 e (M.out s1 x1) mono sup hk hX1
    refine ⟨x2, hYk.trans hY1 hy2, ?_⟩
    simp only [crSubj, compCore] at h2 h1
    simp only [compCore]
    generalize comp.door = Dr at h1 h2 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, h1, h2, hR, e, bind, StateT.bind]

/-- **The case `%7` of `+run` against any two models in `CM`, threaded** (track M19, moved here from
`CompRunStSeven.lean` by track M23): `linkM_seven` at `MT`. -/
theorem linkT_seven {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MT X Y)
    (R0 R1 : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (g : Gen (TreapMap mugF))
    (hR : R0 (Nomm.n7 p q) goal region g = (R1 q goal region >>= fun nex => R0 p nex.goal region) g)
    {Xq : GenRest → Noun → Noun → Prop}
    (hq : LinkM MT R1 ctx Xq Y q goal region g)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex g1, R1 q goal region g = some (nex, g1) → LinkM MT R0 ctx X Y p nex.goal region g1) :
    LinkM MT R0 ctx X Y (Nomm.n7 p q) goal region g :=
  linkM_seven MT hYk R0 R1 p q goal region g hR hq hXq hp

/-- **The case `%7` of `+run`**: `q` with the goal, then `p` with the goal
that `q` returns, given both recursive calls (the first with `sup` set to
`` `p ``, which the model does not read).  The instance of `linkM_seven` at `MT` against `runL`
(track M23; moved here from `CompRunLink.lean`). -/
theorem comp_run_n7 (p q : Nomm) (goal : CGoalL CSet) (region : List Nat) (g : Gen (TreapMap mugF))
    (hq : CompRunAt ctx q goal region g)
    (hp : ∀ nex g1, runL q goal region g = some (nex, g1) → CompRunAt ctx p nex.goal region g1) :
    CompRunAt ctx (Nomm.n7 p q) goal region g := fun x mono sup hx => by
  obtain ⟨_, rfl, e⟩ := linkM_seven MT (X := fun _ _ _ => True) (Xq := fun _ _ _ => True) yOkM_eq (fun n => runL n)
    (fun n => runL n) p q goal region g (by simp only [runL]) (fun x mono sup hx _ => ⟨x, rfl, hq x mono sup hx⟩) (fun _ _ _ _ => trivial)
    (fun nex g1 e x mono sup hx _ => ⟨x, rfl, hp nex g1 e x mono sup hx⟩) x mono sup hx trivial
  exact e

end Compiler
end Formalization
