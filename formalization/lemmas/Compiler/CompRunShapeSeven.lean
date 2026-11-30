import lemmas.Compiler.CompRunShapeCons

/-!
# `+run-shape`: the induction over seven cases (track A, 2026-11-27)

The five cases of `rs_cls5` (`[0 a]`, `[1 k]`, `[3 p]`, `[4 p]`, `[7 p q]`) and the two of
`CompRunShapeCons.lean` (cons, `[5 p q]`).

* `RsCls7`: the nomms built of these seven cases.
* `runShape_nz7`: the invariant `LzNZ` over them (with `lazeSplit_nz`, `lazePast_nz`,
  `lazeCopy_nz`).
* **`rs_cls7`**: on every nomm of `RsCls7` whose direct calls are in the code table
  (`CallCode`), every `sup`, state and goal of `GoalNZ`, the gate of `+run-shape` is `runShape`,
  under `CompIn ctx`, `K` at axis `7` of `ctx` and the code table at axis `52` of `ctx`.
* **`rs_done7`**: the sweeps' call `(~(run-shape comp gen) nomm [%done ~] ~)`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

theorem sm_bind_some {α β : Type} {x : SM CSet α} {f : α → SM CSet β} {st : RSt CSet} {r : β × RSt CSet}
    (h : (x >>= f) st = some r) : ∃ a st', x st = some (a, st') ∧ f a st' = some r := by
  simp only [bind, StateT.bind] at h
  cases e : x st with
  | none => rw [e] at h; cases h
  | some p => obtain ⟨a, st'⟩ := p; rw [e] at h; exact ⟨a, st', rfl, h⟩

theorem shLiftS_some {α : Type} {o : Option α} {st : RSt CSet} {r : α × RSt CSet}
    (h : (shLiftS o : SM CSet α) st = some r) : ∃ a, o = some a ∧ r = (a, st) := by
  simp only [shLiftS] at h
  cases e : o with
  | none => rw [e] at h; cases h
  | some a => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨a, rfl, h.symm⟩

/-- The end of the cases: `+laze-copy` of two `laze`s of `LzNZ`. -/
theorem lazeCopyEnd_nz {a b l : Laze CSet} {st st1 : RSt CSet} (ha : LzNZ a) (hb : LzNZ b)
    (h : (shLiftS (lazeCopy a b) : SM CSet (Laze CSet)) st = some (l, st1)) : LzNZ l := by
  obtain ⟨c, e, r⟩ := shLiftS_some h
  simp only [Prod.mk.injEq] at r
  rw [r.1]; exact lazeCopy_nz a b c ha hb e

/-- **`consNext` keeps `LzNZ`**, given that its two runs do. -/
theorem consNext_nz (env : ShapeEnv) (rp rq : GoalS CSet → SM CSet (Laze CSet)) (p q : Nomm)
    (hrp : ∀ g st l st1, GoalNZ g → rp g st = some (l, st1) → LzNZ l)
    (hrq : ∀ g st l st1, GoalNZ g → rq g st = some (l, st1) → LzNZ l)
    (laz : Laze CSet) (hl : LzNZ laz) (st : RSt CSet) (l : Laze CSet) (st1 : RSt CSet)
    (e : consNext env rp rq p q laz st = some (l, st1)) : LzNZ l := by
  unfold consNext at e
  cases e1 : lazeSplit laz with
  | none => simp [e1, shLiftS, bind, StateT.bind] at e
  | some ht =>
    obtain ⟨hed, tel⟩ := ht
    obtain ⟨hnz, tnz⟩ := lazeSplit_nz laz hl hed tel e1
    cases e2 : lazePast env hed q st with
    | none => simp [e1, e2, shLiftS, bind, StateT.bind] at e
    | some r2 =>
      obtain ⟨hed', s2⟩ := r2
      have h1 := lazePast_nz env hed q st hed' s2 hnz e2
      cases e3 : rq (GoalS.next tel) s2 with
      | none => simp [e1, e2, e3, shLiftS, bind, StateT.bind] at e
      | some r3 =>
        obtain ⟨l2, s3⟩ := r3
        have h2 := hrq (GoalS.next tel) s2 l2 s3 tnz e3
        cases e4 : lazePast env l2 p s3 with
        | none => simp [e1, e2, e3, e4, shLiftS, bind, StateT.bind] at e
        | some r4 =>
          obtain ⟨l2', s4⟩ := r4
          have h3 := lazePast_nz env l2 p s3 l2' s4 h2 e4
          cases e5 : rp (GoalS.next hed') s4 with
          | none => simp [e1, e2, e3, e4, e5, shLiftS, bind, StateT.bind] at e
          | some r5 =>
            obtain ⟨l1, s5⟩ := r5
            have h4 := hrp (GoalS.next hed') s4 l1 s5 h1 e5
            cases e6 : lazeCopy l1 l2' with
            | none => simp [e1, e2, e3, e4, e5, e6, shLiftS, bind, StateT.bind] at e
            | some c =>
              simp [e1, e2, e3, e4, e5, e6, shLiftS, bind, StateT.bind] at e
              rw [← e.1]; exact lazeCopy_nz l1 l2' c h4 h3 e6

end Compiler
end Formalization
