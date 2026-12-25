import proofs.Link.Support.SecondFactBase
import proofs.Link.Compile.GrowK
import proofs.Link.Compile.Callee

/-!
# The final-cache form with a recursive model: what the generated scripts use

An arm of the door through which `cache.gen` can grow is stated in the continuation form (`NAME.link_continuation`, the key
`cache` of `proofs/generated/tools/linkgen/spec.txt`).  With the key `grow` its conjunct is `Grow` (`proofs/Link/Compile/
Grow.lean`) and the arm may be a TRAP with a recursive model: the theorem is by the induction of the model, the
cache `c` and the fact `P c` are quantified INSIDE (an induction hypothesis serves at the cache an earlier call
returned), and the run collects one PIECE per callee: a cache `c1`, its asks, `R`, `P` and the callee's `Grow`.

What stands here:

* `link_box`: a hypothesis that ends in `Q (minkR ..)` or `Q (some ..)` (the induction hypotheses, the continuation)
  is boxed in `PLift`, so that no `simp .. at *` rewrites it and no `simp [*]` reads it as a rewrite rule.
* `link_continuation_rec`: the step at a recursive call (`link_continuation` with a boxed induction hypothesis).
* `link_continuation_end`, `link_end_grow`: the end of a branch: the boxed continuation applied to an `ArmGrow` whose Nock side is
  "the product is the encoding at the cache of the end".
* `armGrow_piece`, `armGrow_bind_at`, `armGrow_bind_const`: the pieces in the text of `armGrow_bind` /
  `armGrow_const` (corollaries of them, no second version), and `link_grow`: the composition ONCE per branch, along
  the binds of the model's text.

No model of the compiler is opened.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel
open Formalization.SkaModel.Total (SLe)

variable {ε σ α β κ ι : Type}

/-- **The end of a branch in the growing form**: the continuation at the cache and the asks of a composed
`ArmGrow` whose Nock side says that the product of the run is the encoding at that cache. -/
theorem link_end_grow {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → StateT σ Option α} {g : σ} {c : κ} {r : α × σ} {Q : Option Tone → Prop} {out : κ → Noun} {n : Noun}
    (hk : ∀ c' asks, R c asks c' → P c' → Grow M g (E c') (B asks c') r → Q (some (Tone.zero (out c'))))
    (h : ArmGrow R P E B M g c r (fun c' => n = out c')) : Q (some (Tone.zero n)) := by
  obtain ⟨c', asks, hR, hP, hG, rfl⟩ := h
  exact hk c' asks hR hP hG

/-- A piece (what a callee in the form left in the context) is an `ArmGrow` from the cache it was called at. -/
theorem armGrow_piece {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → StateT σ Option α} {g : σ} {c c1 : κ} {a1 : List ι} {r : α × σ} {run : κ → Prop}
    (hG : Grow M g (E c1) (B a1 c1) r) (hR : R c a1 c1) (hP : P c1) (hr : run c1) :
    ArmGrow R P E B M g c r run :=
  ⟨c1, a1, hR, hP, hG, hr⟩

/-- **A bind whose front part is a piece** (`armGrow_bind` at the cache of the piece). -/
theorem armGrow_bind_at {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {p : ε → StateT σ Option α}
    {q : ε → α → StateT σ Option β} {g g1 : σ} {c c1 : κ} {a1 : List ι} {x : α} {r : β × σ} {run : κ → Prop}
    (hG : Grow p g (E c1) (B a1 c1) (x, g1)) (hR : R c a1 c1) (hP : P c1)
    (hm : ∀ e e', Le e e' → SLe (p e) (p e'))
    (hq : ArmGrow R P E B (fun e => q e x) g1 c1 r run) :
    ArmGrow R P E B (fun e => p e >>= q e) g c r run :=
  armGrow_bind L hm (armGrow_piece (run := fun c' => c' = c1) hG hR hP rfl) (fun c' _ h => by subst h; exact hq)

/-- **A bind whose front part does not read the environment and keeps the cache** (a callee with a plain link). -/
theorem armGrow_bind_const {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {m : StateT σ Option α}
    {q : ε → α → StateT σ Option β} {g g1 : σ} {c : κ} {x : α} {r : β × σ} {run : κ → Prop}
    (he : m g = some (x, g1)) (hP : P c)
    (hq : ArmGrow R P E B (fun e => q e x) g1 c r run) :
    ArmGrow R P E B (fun e => m >>= q e) g c r run :=
  armGrow_bind L (p := fun _ => m) (fun _ _ _ => SLe.refl _)
    (armGrow_const (run := fun c' => c' = c) L hP he rfl) (fun c' _ h => by subst h; exact hq)

open Lean Elab Tactic Meta in
/-- Box every hypothesis that ends in `Q (minkR ..)` or `Q (some ..)`, `Q` a variable: the induction hypotheses of
a trap in the continuation form and the continuation itself.  A boxed hypothesis is no proposition: `simp .. at *`
does not rewrite it, `simp [*]` does not read it as a rewrite rule (its left side `?Q (minkR ..)` matches every
proposition, and the unifier would run the Nock), `link_hyps` does not take it apart. -/
elab "link_box" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let mut did := false
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ht := (← instantiateMVars h.type).consumeMData.headBeta.consumeMData
    unless ht.isForall do continue
    let b := ht.getForallBody.consumeMData
    unless b.isApp && (b.appFn!.isBVar || b.appFn!.isFVar) do continue
    let a := b.appArg!
    unless a.isAppOf ``Formalization.SkaModel.minkR || a.isAppOf ``Option.some do continue
    let v ← mkAppM ``PLift.up #[h.toExpr]
    let g1 ← goal.assert h.userName (← mkAppM ``PLift #[ht]) v
    let (_, g2) ← g1.intro1P
    goal ← g2.clear h.fvarId
    did := true
  unless did do throwError "link_box: no hypothesis in the continuation form"
  replaceMainGoal [goal]

open Lean Elab Tactic Meta in
/-- **A recursive call of a trap in the final-cache form**: `link_continuation` with a boxed induction hypothesis (the first
whose call is the call the run stands at). -/
elab "link_continuation_rec " "(" tac:tacticSeq ")" : tactic => withMainContext do
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ht := (← instantiateMVars h.type).consumeMData
    unless ht.isAppOfArity ``PLift 1 do continue
    let b := (ht.getArg! 0).getForallBody.consumeMData
    unless b.isApp && b.appFn!.isBVar do continue
    let s ← saveState
    try
      linkKontCore (← mkAppM ``PLift.down #[h.toExpr]) tac
      return
    catch _ => s.restore
  throwError "link_continuation_rec: no boxed induction hypothesis continues the run at this call"

open Lean Elab Tactic Meta in
/-- **The end of a branch**: the goal is `Q (some (Tone.zero n))`; the boxed continuation of `Q` is applied, and
the goal left is the `ArmGrow` of the whole model at the entry, its Nock side `n = (the product at the cache)`. -/
elab "link_continuation_end" : tactic => withMainContext do
  let goal ← getMainGoal
  let gt := (← instantiateMVars (← goal.getType)).consumeMData
  unless gt.isApp && gt.appFn!.isFVar && gt.appArg!.isAppOf ``Option.some do
    throwError "link_continuation_end: the run has not ended"
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ht := (← instantiateMVars h.type).consumeMData
    unless ht.isAppOfArity ``PLift 1 do continue
    let b := (ht.getArg! 0).getForallBody.consumeMData
    unless b.isApp && b.appFn! == gt.appFn! do continue
    let stx ← Term.exprToSyntax (← mkAppM ``PLift.down #[h.toExpr])
    evalTactic (← `(tactic| refine link_end_grow $stx ?_))
    return
  throwError "link_continuation_end: no boxed continuation of this run"

/-- **The composition of a branch, once, along the binds of the model's text** (`armGrow_bind`,
`armGrow_const`).  The goal is `ArmGrow R P E B (fun e => BODY e) g c r run`; in the context are the pieces of the
callees in the form (`Grow`, `R`, `P` at their caches) and the model's hypothesis split along the branch (one
equation `callee args g = some (x, g')` per callee with a plain link).  In this order: a bind whose front part is
a piece; a bind whose front part keeps the cache; the last piece; a part that keeps the cache.  `L` is the
`GrowLaws`, `mono` the tactic for the monotony of a front part that is a piece.  The goal left is `run` at the
cache of the end. -/
syntax "link_grow " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| link_grow ($L) ($mono)) => `(tactic|
      ((try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           link_grow ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | rfl) (by assumption) ?_;
           link_grow ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | rfl) ?_)))

end Link
end Formalization
