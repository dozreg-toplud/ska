import lemmas.Ska.CompCall
import lemmas.Ska.GenUp
import lemmas.Run.Model.Ska.CompDirectM

/-!
# The whole-subject version of a direct call: `+mono-try-call`

README Gaps 18 (track J, 2026-11-27).  The case `%2` of `+run` with `mono`
`&`, which `+compile-unary` runs (the version of a function of its whole
subject, what `%full` runs).  `callL` (`CompCall.lean`) is the case for
`mono` `|`; nothing here changes it.

## The Hoon (`desk/lib/nock-compilation.hoon`)

The direct call `[2 p q]` with `info = [b key]`, past the drop test (lines
3924 to 3942), no memo key, no ring: `b-ned` from `+callee-need`, `sub-ned`
its registers (`+need-ord-alloc-regs`), `sub-v` their list.  With `mono`
`&` the soft-call machinery is never entered: `sof` is computed but read only
by the `?.  mono` branches (`+soft-new`), and the call block that
`+mono-try-call` returns is fresh, so `(~(has by soft.gen) call-block)` is
false and `+soft-bond` is not reached.  So no `sof` condition here.

* Under `%done` (lines 4002 to 4011): a register `sub-pes`, the block `opt`
  `[~ ~ [%jmp b sub-v]]`, the block `pes` `[~ ~ [%jsp b sub-pes]]`.
* Otherwise (lines 4012 to 4031): `+simple-next`, `+kerf` (`out`, `pro`),
  registers `merged`, `sub-pes`, the block `merge` `[~[merged] [%mov merged
  pro]~ %hop ~ out]`, registers `pro-opt`, `pro-pes`, the block `opt`
  `[~ [%cal b sub-v pro-opt]~ %hop ~[`pro-opt] merge]` and the block `pes`
  `[~ [%csl b sub-pes pro-pes]~ %hop ~[`pro-pes] merge]`.
* Then (line 4038) `(mono-try-call sub-ned [opt sub-pes pes])` gives the
  call block, and the need of the call becomes `this+sub-pes`: the subject
  of the callee is taken whole.
* The rest as for `mono` `|`: `q` for a need that asks nothing (skipped by
  `+safe-fol-fol`), `+past` over `p`, `p` for `%next (this sub-pes)
  call-block`, `+copy`.

`+mono-try-call` (line 7267) walks `sub-ned` from the register `r = sub-pes`
with the success block `o = opt` and the failure block `fail = pes`:
`%none` gives `o`; `%this` a block `[%mov r r.ned]`, `%hop o` (asserting
`r ≠ r.ned`); a cell `[h t]` two fresh registers `r-t`, `r-h` (in that
order), the tail's walk from `r-t` into `o`, the head's from `r-h` into the
tail's block, a block `[%hed r r-h] [%tal r r-t]`, `%hop` into the head's
block, and a block `[%clq r split fail]`; `%both` the same with `[%mov r
r.ned]` after the split ops.

## Contents

* `monoTryLoop`, `monoTryCall`: `+mono-try-call`.
* `callDM`: the direct call with `mono` `&` (drop test, then the two call
  blocks and `+mono-try-call`), for no memo key and no ring.
* `callLM env mono`: the case `%2` with `mono`: `callDM` for a direct call
  when `mono`, `callL` otherwise.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]



/-- **`+mono-try-call`** goes up the order (`GenUp.lean`; track M50 moved it here from
`Compiler/CompRunDirectMonoP.lean`; its copies at `RB` in `RawInvCLKURunM.lean` and at `KD` in
`CompHintSixRegS2.lean` are deleted). -/
theorem up_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat), UpM (monoTryLoop fail ned r o : CM Map Nat)
  | Need.none, _, o => by unfold monoTryLoop; exact UpM.pure' _
  | Need.this rn, r, o => by
      unfold monoTryLoop; exact UpM.ite' _ UpM.fail (UpM.emit' _)
  | Need.pair h t, r, o => by
      unfold monoTryLoop
      exact UpM.bind' UpM.re' fun rt => UpM.bind' UpM.re' fun rh =>
        UpM.bind' (up_monoTryLoop fail t rt o) fun ot => UpM.bind' (up_monoTryLoop fail h rh ot) fun _ =>
          UpM.bind' (UpM.emit' _) fun _ => UpM.emit' _
  | Need.both rn h t, r, o => by
      unfold monoTryLoop
      exact UpM.bind' UpM.re' fun rt => UpM.bind' UpM.re' fun rh =>
        UpM.bind' (up_monoTryLoop fail t rt o) fun ot => UpM.bind' (up_monoTryLoop fail h rh ot) fun _ =>
          UpM.ite' _ UpM.fail (UpM.bind' (UpM.emit' _) fun _ => UpM.emit' _)

theorem up_monoTryCall (ned : Need) (opt sub pes : Nat) : UpM (monoTryCall ned opt sub pes : CM Map Nat) :=
  up_monoTryLoop pes ned sub opt

/-! ## `+mono-try-call`, opened once (track M60)

Every opener of `monoTryLoop` reads its steps off these: `%none` gives `o` (`monoTryLoop_none`), `%this` the
block `[%mov r rn]` into `o` (`monoTryLoop_this`), a cell the tail's loop from the fresh register `re` into `o`,
the head's from `re + 1` into the tail's block, the block of the split ops into the head's block and the block
`%clq` (`monoTryLoop_pair`; `monoTryLoop_both` with `[%mov r rn]` after the split ops), crashing where `r = rn`. -/

theorem monoTryLoop_none {fail r o o' : Nat} {g g' : Gen Map}
    (h : monoTryLoop fail Need.none r o g = some (o', g')) : o = o' ∧ g = g' := by
  simpa only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] using h

theorem monoTryLoop_this {fail rn r o o' : Nat} {g g' : Gen Map}
    (h : monoTryLoop fail (Need.this rn) r o g = some (o', g')) :
    r ≠ rn ∧ g.bo = o' ∧ g.emitted ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩ = g' := by
  simp only [monoTryLoop] at h
  split at h
  · cases h
  rw [emit_apply] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨by assumption, rfl, rfl⟩

theorem monoTryLoop_pair {fail r o o' : Nat} {hn tn : Need} {g g' : Gen Map}
    (h : monoTryLoop fail (Need.pair hn tn) r o g = some (o', g')) :
    ∃ ot g1 oh g2, monoTryLoop fail tn g.re o { g with re := g.re + 1 + 1 } = some (ot, g1) ∧
      monoTryLoop fail hn (g.re + 1) ot g1 = some (oh, g2) ∧
      (g2.emitted ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re], Termin.hop (jmp0 oh)⟩).bo = o' ∧
      (g2.emitted ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re], Termin.hop (jmp0 oh)⟩).emitted
        ⟨[], [], Termin.clq r (jmp0 g2.bo) (jmp0 fail)⟩ = g' := by
  simp only [monoTryLoop] at h
  obtain ⟨_, _, h1, h⟩ := bind_some h
  rw [re_apply] at h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  obtain ⟨_, _, h1, h⟩ := bind_some h
  rw [re_apply] at h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  obtain ⟨ot, g1, ht, h⟩ := bind_some h
  obtain ⟨oh, g2, hh, h⟩ := bind_some h
  obtain ⟨_, _, he, h⟩ := bind_some h
  rw [emit_apply] at he h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨ot, g1, oh, g2, ht, hh, rfl, rfl⟩

theorem monoTryLoop_both {fail rn r o o' : Nat} {hn tn : Need} {g g' : Gen Map}
    (h : monoTryLoop fail (Need.both rn hn tn) r o g = some (o', g')) :
    r ≠ rn ∧ ∃ ot g1 oh g2, monoTryLoop fail tn g.re o { g with re := g.re + 1 + 1 } = some (ot, g1) ∧
      monoTryLoop fail hn (g.re + 1) ot g1 = some (oh, g2) ∧
      (g2.emitted ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩).bo = o' ∧
      (g2.emitted ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩).emitted
        ⟨[], [], Termin.clq r (jmp0 g2.bo) (jmp0 fail)⟩ = g' := by
  simp only [monoTryLoop] at h
  obtain ⟨_, _, h1, h⟩ := bind_some h
  rw [re_apply] at h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  obtain ⟨_, _, h1, h⟩ := bind_some h
  rw [re_apply] at h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  obtain ⟨ot, g1, ht, h⟩ := bind_some h
  obtain ⟨oh, g2, hh, h⟩ := bind_some h
  split at h
  · cases h
  obtain ⟨_, _, he, h⟩ := bind_some h
  rw [emit_apply] at he h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨by assumption, ot, g1, oh, g2, ht, hh, rfl, rfl⟩




/-- **A direct call with `mono` `&` that is not dropped runs `callPathDM`**, at its key and
some need: the one case split of `callDM` past the drop. -/
theorem callDM_direct {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm}
    {b : Bell} {key : Option Noun} {goal : CGoalL S} {region : List Nat}
    {g0 : Gen Map} {r : NextL S × Gen Map}
    (hnd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false)
    (h : callDM env rp rq p q b key goal region g0 = some r) :
    ∃ bNed, memoNeed key (env.need b) = some bNed ∧ callPathDM env rp rq p q b key bNed goal region g0 = some r := by
  cases goal <;> simp only [callDM] at h
  all_goals (try simp only [hnd _ _ rfl, Bool.false_eq_true, if_false] at h)
  all_goals
    rcases key with _ | k
    · cases hr : env.ring b
      · cases hn : env.need b
        · simp only [hr, hn] at h; cases h
        · simp only [hr, hn] at h; exact ⟨_, rfl, h⟩
      · simp only [hr] at h; cases h
    · cases hm : memoNeed (some k) (env.need b)
      · simp only [hm] at h; cases h
      · simp only [hm] at h; exact ⟨_, rfl, h⟩


theorem callLM_false (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLM env false rp rq p q info sup goal region : CM Map (NextL S)) = callL env rp rq p q info sup goal region :=
  rfl

theorem callLM_none (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLM env mono rp rq p q Option.none sup goal region : CM Map (NextL S)) =
      callL env rp rq p q Option.none sup goal region := by
  cases mono <;> rfl

end Comp
end SkaModel
end Formalization
