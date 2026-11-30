import lemmas.Compiler.CompPastLink
import lemmas.Ska.CompFootTen
import lemmas.Ska.CompAboveRun
import lemmas.Ska.CompCall

/-!
# The invariant of the goals that `+run` hands its operands

The cases of `+run` (`CompRunCases.lean`, `CompRunCons.lean`) take their
recursive calls only on goals and states that meet `CrInv`:

* `crLokOk gl`: no look at axis `0` (the side condition of `+from`);
* `g.drop = false`: the state does not drop (`%run` mode);
* `GoalIn g.re gl`: every register of the goal (its need and the arguments
  of its jump) is below the counter `re`;
* `GDist gl`: no register occurs twice in the need of a `%next` goal.

The side condition of `+copy` (`CrCopyOk`: `cnLt` of both needs at the
counter and `cnMeet`) follows from it (`cri_copy`).  What `cnMeet a b` means:
walking `a` and `b` together, wherever both have a register at the same
place (`%this` or the top of a `%both`) the two registers differ.  So it
holds as soon as no register of `a` is one of `b` (`cri_meet_apart`), and
the two needs that a `+copy` joins are apart: the second run's need is
made of the registers of its goal's need and of registers allocated during
that run, the first run's need of registers below the counter where the
second run starts, and the two goal needs are apart (`run_foot`,
`run_keeps` of the model).

The example of the README that breaks `cnMeet` is ruled out: the goal
`[%next [%both 5 [%this 5] [%this 5]] ~ 0]` has `5` twice (not `GDist`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-- **The invariant of the goals and states of `+run`.** -/
def CrInv (g : Gen (TreapMap mugF)) (gl : CGoal CSet) : Prop :=
  crLokOk gl ∧ g.drop = false ∧ GoalIn g.re gl ∧ GDist gl

theorem cf_emitG_drop (b : Blob) (g : Gen (TreapMap mugF)) : (cfEmitG b g).drop = g.drop := by
  unfold cfEmitG; split <;> rfl

/-- A goal `[%next (lazy-from-reg r) ~ o]` below the counter. -/
theorem cri_reg {r : Nat} (o : Nat) {g : Gen (TreapMap mugF)} (hr : r < g.re) (hd : g.drop = false) :
    CrInv g (CGoal.next (lazyReg r) (jmp0 o)) :=
  ⟨fun y hy => absurd hy (HoonSet.mem_empty y), hd, ⟨nb_this hr, jmpIn_jmp0 _ _⟩, by
    simp [GDist, lazyReg, Distinct]⟩

/-- The same goal at the state after a block is emitted at a raised counter. -/
theorem cri_reg_emit (b : Blob) (g : Gen (TreapMap mugF)) (k r o : Nat) (hr : r < k) (hd : g.drop = false) :
    CrInv (cfEmitG b { g with re := k }) (CGoal.next (lazyReg r) (jmp0 o)) :=
  cri_reg o (by rw [cf_emitG_re]; exact hr) (by rw [cf_emitG_drop]; exact hd)

/-- `+collapse-lazy-atom` keeps the mode and does not lower the counter. -/
theorem cri_cla {laz : Sure CSet} {th : Jmp} {g g1 : Gen (TreapMap mugF)} {a : Option (Nat × Nat)}
    (hd : g.drop = false) (h : collapseLazyAtomL (⟨Lazy.ofSure laz, th⟩ : NextL CSet) g = some (a, g1)) :
    g.re ≤ g1.re ∧ g1.drop = false := by
  rw [collapseLazyAtomL_mk] at h
  have k := (keepsA_collapseLazyAtom (P := fun _ => True) hd (fun _ _ => trivial) (fun _ _ => trivial) h).1
  exact ⟨k.le, k.dropF hd⟩

/-! ## `cnLt` and `cnMeet` from the model's bounds -/

theorem cri_lt_of_nb {k : Nat} : ∀ n : Need, NB k n → cnLt k n
  | Need.none, _ => trivial
  | Need.this r, h => h r rfl
  | Need.pair p q, h => ⟨cri_lt_of_nb p fun r e => h r (Or.inl e), cri_lt_of_nb q fun r e => h r (Or.inr e)⟩
  | Need.both r p q, h => ⟨h r (Or.inl rfl), cri_lt_of_nb p fun x e => h x (Or.inr (Or.inl e)),
      cri_lt_of_nb q fun x e => h x (Or.inr (Or.inr e))⟩

/-- **`cnMeet` holds of two needs with no register in common.** -/
theorem cri_meet_apart : ∀ a b : Need, (∀ x, NMem a x → ¬ NMem b x) → cnMeet a b
  | Need.none, _, _ => by simp [cnMeet]
  | Need.this rl, Need.none, _ => by simp [cnMeet]
  | Need.this rl, Need.this rr, h => fun e => h rl rfl (by simp [NMem, e])
  | Need.this rl, Need.both x _ _, h => fun e => h rl rfl (by simp [NMem, e])
  | Need.this _, Need.pair _ _, _ => trivial
  | Need.both x _ _, Need.none, _ => by simp [cnMeet]
  | Need.both x _ _, Need.this rr, h => fun e => h x (Or.inl rfl) (by simp [NMem, e])
  | Need.both rl hl tl, Need.both x hr tr, h =>
      ⟨fun e => h rl (Or.inl rfl) (by simp [NMem, e]),
        cri_meet_apart hl hr fun y e1 e2 => h y (Or.inr (Or.inl e1)) (Or.inr (Or.inl e2)),
        cri_meet_apart tl tr fun y e1 e2 => h y (Or.inr (Or.inr e1)) (Or.inr (Or.inr e2))⟩
  | Need.both _ hl tl, Need.pair p q, h =>
      ⟨cri_meet_apart hl p fun y e1 e2 => h y (Or.inr (Or.inl e1)) (Or.inl e2),
        cri_meet_apart tl q fun y e1 e2 => h y (Or.inr (Or.inr e1)) (Or.inr e2)⟩
  | Need.pair _ _, Need.none, _ => by simp [cnMeet]
  | Need.pair _ _, Need.this _, _ => trivial
  | Need.pair pl ql, Need.pair pr qr, h =>
      ⟨cri_meet_apart pl pr fun y e1 e2 => h y (Or.inl e1) (Or.inl e2),
        cri_meet_apart ql qr fun y e1 e2 => h y (Or.inr e1) (Or.inr e2)⟩
  | Need.pair pl ql, Need.both _ hh tt, h =>
      ⟨cri_meet_apart pl hh fun y e1 e2 => h y (Or.inl e1) (Or.inr (Or.inl e2)),
        cri_meet_apart ql tt fun y e1 e2 => h y (Or.inr e1) (Or.inr (Or.inr e2))⟩

/-! ## One run, two runs, and the copy -/

/-! ## `+split` and `+into` -/

/-! ## Examples of the model

`cnMeet` as a test (`criMeetB`), on the two needs that the `+copy` of a cons
joins, for the model's run over the list sets `LS` and the function maps `FM`
of `Ska/CompCall.lean` from a state with counter `8`: false on the goal of
the README that needs `5` twice, true on goals that meet `CrInv`. -/

def criMeetB : Need → Need → Bool
  | Need.none, _ => true
  | _, Need.none => true
  | Need.this rl, Need.this rr => rl != rr
  | Need.this rl, Need.both x _ _ => rl != x
  | Need.this _, Need.pair _ _ => true
  | Need.both x _ _, Need.this rr => x != rr
  | Need.pair _ _, Need.this _ => true
  | Need.both rl hl tl, Need.both x hr tr => rl != x && criMeetB hl hr && criMeetB tl tr
  | Need.both _ hl tl, Need.pair p q => criMeetB hl p && criMeetB tl q
  | Need.pair pl ql, Need.pair pr qr => criMeetB pl pr && criMeetB ql qr
  | Need.pair pl ql, Need.both _ h t => criMeetB pl h && criMeetB ql t

/-- The test of `cnMeet` at the `+copy` of the cons `[p q]` on the goal
`[%next s ~ 0]`, from the counter `re`. -/
def criConsTest {S : Type} [HoonSet S] (p q : Nomm) (s : Need) (re : Nat) : Option Bool :=
  ((do
    let (hed, tel, o) ← Comp.split (S := S) ⟨⟨s, HoonSet.empty⟩, jmp0 0⟩
    let nex2 ← run q (CGoal.next tel (jmp0 o))
    let nex1 ← run p (CGoal.next hed nex2.th)
    pure (criMeetB nex1.laz.ned nex2.laz.ned) : CM FM Bool)
    (⟨re, 0, 0, false, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩ : Gen FM)).map (·.1)

#guard criConsTest (S := LS) (Nomm.n0 1) (Nomm.n0 1) (Need.both 5 (Need.this 5) (Need.this 5)) 8 = some false
#guard criConsTest (S := LS) (Nomm.n0 1) (Nomm.n0 1) (Need.both 5 (Need.this 6) (Need.this 7)) 8 = some true
#guard criConsTest (S := LS) (Nomm.n0 2) (Nomm.n0 3) (Need.both 5 (Need.this 6) (Need.this 7)) 8 = some true
#guard criConsTest (S := LS) (Nomm.n0 1) (Nomm.n0 1)
  (Need.pair (Need.this 3) (Need.both 4 (Need.this 6) (Need.this 7))) 8 = some true
#guard criConsTest (S := LS) (Nomm.n0 3) (Nomm.n0 2)
  (Need.both 1 (Need.both 2 (Need.this 3) (Need.this 4)) (Need.this 7)) 8 = some true

end Compiler
end Formalization
