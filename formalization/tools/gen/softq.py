#!/usr/bin/env python3
"""Write lemmas/Compiler/CompRunSoftQ.lean: the cons and `%10` cases of `+run` at `mono` `|` with
the rest predicate `x.NoSoft` replaced by any `Q x` (README Gaps 19 (g)).

Since track K24 (2026-12-04) the text is fixed: the two cases are the instances of `linkM_cons` /
`linkM_ten` (`CompRunStCons.lean`) at the run state `MQ Q`, not copies of `CompRunTNCons.lean` and
`CompRunTNTen.lean`.  Do not edit the output."""
import os
here = os.path.dirname(os.path.abspath(__file__))
C = os.path.join(here, '..', '..', 'lemmas', 'Compiler')

head = '''import lemmas.Compiler.CompRunStCons

/-!
# The cons and `%10` cases at any rest predicate (README Gaps 19 (g))

Written by `tools/gen/softq.py`; do not edit.  Since track K24 (2026-12-04) the two cases are
NOT copies of `CompRunTNCons.lean` / `CompRunTNTen.lean` any more: they are the instances of
`linkM_cons` / `linkM_ten` (`CompRunStCons.lean`, the cases stated once on `M : RunSt`) at the run
state `MQ Q` (the `Gen`, the rest predicate `Q`, the rest as it is), and their tails
(`crc_ntailLRTQ`, `crc_nextLRTQ`, `crc_pickLRTQ`, `cr10_tailLRTQ`) are gone.

* `CompRunAtXQ Q`: `CompRunAtXT` with `Q x` for `x.NoSoft`; `YOkQ`, `xq_trans`, `PartRTQ`;
* `MQ`, `lift_Q`, `yOkM_Q`, `PartRTQ.partM`, `runLCM_cons_Q`, `runLCM_n10_Q` (`runLCM` at `mono` `|` is
  `consM` / `tenM` at `MQ Q`);
* **`comp_run_consLRTQ`**, **`comp_run_n10LRTQ`**.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The threaded run link at the rest predicate `Q`**. -/
def CompRunAtXQ (Q : GenRest → Prop) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (ctx : Noun) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (g : Gen (TreapMap mugF)) : Prop :=
  ∀ (x : GenRest) (mono sup : Noun), Q x → X x mono sup → ∃ x', Y x x' ∧
    nock (crSubj mono n.toNoun goal.toNoun (listNoun A region) sup (compCore g x ctx)) crDol
      = (R n goal region g).map fun p => C p.1.goal.toNoun (genNoun p.2 x')

/-- `YOk` with `Q` for `NoSoft`. -/
structure YOkQ (Q : GenRest → Prop) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) : Prop where
  refl : ∀ x, Y x x
  trans : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z
  soft : ∀ {x y : GenRest}, Q x → Y x y → Q y
  pres : ∀ {x y : GenRest} {mono sup : Noun}, X x mono sup → Y x y → X y mono sup

theorem xq_trans {Q : GenRest → Prop} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}
    (hYk : YOkQ Q X Y) {x0 x : GenRest} (h0 : Y x0 x) {P : GenRest → Prop} (h : ∃ x', Y x x' ∧ P x') :
    ∃ x', Y x0 x' ∧ P x' := by
  obtain ⟨x', hy, hp⟩ := h
  exact ⟨x', hYk.trans h0 hy, hp⟩

/-- `PartRTN` at the rest predicate `Q`. -/
structure PartRTQ (Q : GenRest → Prop) (env : CallEnv) (msup : Option Nomm) (ctx : Noun)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (region : List Nat) : Prop where
  link : ∀ (goal : CGoalL CSet) (g : Gen (TreapMap mugF)), GInv g goal →
    CompRunAtXQ Q (runLCM env false msup) ctx X Y n goal region g
  res : ResForR (runLCM env false msup) n region
  past : PastAt ctx env.cod n

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {Qs : GenRest → Prop}
  {region : List Nat}

/-- The run state of `CompRunAtXQ Q`: the `Gen`, the rest predicate `Q`, the rest as it is. -/
abbrev MQ (Q : GenRest → Prop) : RunSt := ⟨Gen (TreapMap mugF), id, fun _ g => g, fun _ x => Q x, fun _ x => x,
  fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem lift_Q {Q : GenRest → Prop} {α : Type} (n : CM (TreapMap mugF) α) : (MQ Q).lift n = n := by
  funext s; show Option.map _ (n s) = n s; cases n s <;> rfl

theorem yOkM_Q (h : YOkQ Qs X Y) : YOkM (MQ Qs) X Y :=
  ⟨h.refl, h.trans, h.pres, fun _ hx hy => h.soft hx hy, fun _ hy => hy, fun _ hX => hX⟩

/-- A part at the rest predicate `Q` is a part on the run state `MQ Q`. -/
theorem PartRTQ.partM {env : CallEnv} {msup : Option Nomm} {n : Nomm} (P : PartRTQ Qs env msup ctx X Y n region) :
    PartM (MQ Qs) (runLCM env false msup n) ctx env.cod X Y n region :=
  ⟨fun goal g hi => P.link goal g hi, fun goal g nex g' hi h => P.res goal g g' nex hi h, P.past⟩

/-- **The cons case of `runLCM` at `mono` `|` is `consM` at `MQ Q`.** -/
theorem runLCM_cons_Q (Q : GenRest → Prop) (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) :
    (runLCM env false msup (Nomm.cons p q) goal region : CM (TreapMap mugF) (NextL CSet))
      = consM (MQ Q) env.cod (runLCM env false msup p) (runLCM env false msup q) p q goal region := by
  cases goal <;> simp only [runLCM, runLCG, runLCX, consM, consNextM, consTailM, consPickM, lift_Q, bind_assoc, pure_bind]

/-- **The case `%10` of `runLCM` at `mono` `|` is `tenM` at `MQ Q`.** -/
theorem runLCM_n10_Q (Q : GenRest → Prop) (env : CallEnv) (msup : Option Nomm) (a : Nat) (v q : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    (runLCM env false msup (Nomm.n10 a v q) goal region : CM (TreapMap mugF) (NextL CSet))
      = tenM (MQ Q) env.cod (runLCM env false msup v) (runLCM env false msup q) a v q goal region := by
  rw [runLC_n10RN]; simp only [tenM, consTailM, lift_Q]

/-- **The cons case of `+run` on every goal with the invariant, at the rest predicate `Q`**: the
instance of `linkM_cons` at `MQ Q`. -/
theorem comp_run_consLRTQ (hYk : YOkQ Qs X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (P : PartRTQ Qs env msup ctx X Y p region) (Q : PartRTQ Qs env msup ctx X Y q region)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtXQ Qs (runLCM env false msup) ctx X Y (Nomm.cons p q) goal region g :=
  linkM_congr (M := MQ Qs) (R := fun _ => consM (MQ Qs) env.cod _ _ p q) (by rw [runLCM_cons_Q Qs])
    (linkM_cons (MQ Qs) (yOkM_Q hYk) h7 hcode env.cod _ _ p q region P.partM Q.partM goal g hinv)

/-- **The case `%10` of `+run` on every goal with the invariant, at the rest predicate `Q`**, for
an axis not `0`: the instance of `linkM_ten` at `MQ Q`. -/
theorem comp_run_n10LRTQ (hYk : YOkQ Qs X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (a : Nat) (ha : a ≠ 0) (v q : Nomm) (V : PartRTQ Qs env msup ctx X Y v region)
    (Q : PartRTQ Qs env msup ctx X Y q region) (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtXQ Qs (runLCM env false msup) ctx X Y (Nomm.n10 a v q) goal region g :=
  linkM_congr (M := MQ Qs) (R := fun _ => tenM (MQ Qs) env.cod _ _ a v q) (by rw [runLCM_n10_Q Qs])
    (linkM_ten (MQ Qs) (yOkM_Q hYk) h7 hcode env.cod _ _ a ha v q region V.partM Q.partM goal g hinv)

'''
s = head + 'end Compiler\nend Formalization\n'
open(os.path.join(C, 'CompRunSoftQ.lean'), 'w').write(s)
print('ok', len(s))
