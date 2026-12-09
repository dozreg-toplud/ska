import lemmas.Compiler.CompRunFiveL
import lemmas.Compiler.CompRunStTen

/-!
# `%10` of `+run` on lazy goals, with lazy results

`[10 [a v] q]` with `a ≠ 0`: `+simple-next` of the goal, `+into` on the
axis (`comp_into_all`, on any lazy need), then the tail `cr10Tail`: `+past`
of `[%next rec ~ o]` over `v`, `v` into the donor need, `+past` over `q`,
`q` into the first `+past`'s need, `+copy`.  Both `v` and `q` may call.
The halves of `+into` are apart (`intoL_inv`), so the `+copy` meets
`CopyH` (`tail_copyH` with `v` first and `q` second).

Since track M15 the case is proved once (`linkT_ten`, `CompRunStTen.lean`) and
`comp_run_n10L` is its instance at `runLC env msup` under the model equation
`runLC_n10`, with the parts as `PartM` (`PartL.partM`: the rest predicate `True`
and `Y = (· = ·)`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

theorem runLC_n10 (env : CallEnv) (msup : Option Nomm) (a : Nat) (v q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) :
    (runLC env msup (Nomm.n10 a v q) goal region : CM (TreapMap mugF) (NextL CSet)) = (do
      let next ← simpleNextL goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
      let nexD ← runLC env msup v (CGoalL.next don nexR.th) region
      let nexD ← pastL env.cod nexD q region
      let nexQ ← runLC env msup q (CGoalL.next nexR.laz nexD.th) region
      copyL nexQ nexD.laz) := by
  conv => lhs; unfold runLC

/-- The link with `Y = (· = ·)` and the rest predicate `True` is `CompRunAtR`. -/
theorem crR_of_linkM {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {n : Nomm}
    {goal : CGoalL CSet} {region : List Nat} {g : Gen (TreapMap mugF)}
    (h : LinkM MT R ctx (fun _ _ _ => True) (· = ·) n goal region g) : CompRunAtR R ctx n goal region g := by
  intro x mono sup hx
  obtain ⟨_, rfl, e⟩ := h x mono sup hx trivial
  exact e

/-- **A part of the plain class is a part on `MT`** (the rest predicate `True`, `Y = (· = ·)`;
`+past` over a nomm with no direct call is `pastL env.cod`). -/
theorem PartL.partM (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) {env : CallEnv}
    {msup : Option Nomm} {n : Nomm} {region : List Nat} (P : PartL env msup ctx n region) :
    PartM MT (runLC env msup n) ctx env.cod (fun _ _ _ => True) (· = ·) n region :=
  .ofT (fun goal g hi x mono sup hx _ => ⟨x, rfl, P.link goal g hi x mono sup hx⟩) P.res fun x g nex region => by
    rw [pastL_cod (hinted_nd env.cod P.nd).1]
    exact comp_past h7 hcode x g nex n region (hinted_nd env.cod P.nd).2

/-- **The case `%10` of `+run` on every goal with the invariant**, for an
axis not `0`, `v` and `q` of the plain class (`PartL`): the instance of
`linkT_ten` at the model and its equation `runLC_n10`. -/
theorem comp_run_n10L (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (a : Nat) (ha : a ≠ 0) (v q : Nomm) (V : PartL env msup ctx v region)
    (Q : PartL env msup ctx q region) (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.n10 a v q) goal region g :=
  crR_of_linkM <| linkT_ten yOkM_eq h7 hcode env.cod (runLC env msup) a ha v q region
    (fun goal => by rw [runLC_n10]; simp only [tenM, consTailM, lift_T])
    (V.partM h7 hcode) (Q.partM h7 hcode) goal g hinv

end Compiler
end Formalization
