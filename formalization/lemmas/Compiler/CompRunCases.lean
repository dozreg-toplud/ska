import lemmas.Compiler.CompRunInv

/-!
# More cases of `+run`: `%4`, ...

Each case is a theorem `comp_run_nK` of the form of `comp_run_n7`:
`CompRunAt` of the case from `CompRunAt` of its recursive calls.  The goal of
a recursive call is a fork-free `%next` goal, so the hypotheses quantify over
its registers and labels and over the state.

`lazy-from-reg` (arm `92` of the types core `compTypes`, axis `15` of `ctx`)
is `lazyNoun (lazyReg r)`: `[[[%this r] ~] ~ ~]` (`ct_lfr_gate`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-! ## `lazy-from-reg` -/

def lfrBat : Noun :=
  C (C (C (C (A 1) (A 0x73696874)) (C (A 0) (A 6))) (C (A 1) (A 0))) (C (A 1) (C (A 0) (A 0)))

def lfrArm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) lfrBat) (C (A 0) (A 1))))

theorem ct_lfr_at : slot? 92 compTypes = some lfrArm := by kernel_rfl

theorem ct_lfr_arm (d : Noun) : nock d lfrArm = some (C lfrBat (C (A 0) d)) := by
  unfold lfrArm; simp only [nock_exec]

theorem ct_lfr_gate (r d : Noun) :
    nock (C lfrBat (C r d)) lfrBat = some (C (C (C (A 0x73696874) r) (A 0)) (C (A 0) (A 0))) := by
  nock_open lfrBat; simp only [nock_exec]

variable {ctx : Noun}

theorem cr_ctx15 (h7 : slot? 7 ctx = some compK) : slot? 15 ctx = some compTypes := by
  have h1 : slot? 7 ctx = slot? 1 compK := h7
  have := slot_spine (by omega) (by omega) h1 1
  simp only [show 2 ^ 1 * (7 + 1) - 1 = 15 from rfl, show 2 ^ 1 * (1 + 1) - 1 = 3 from rfl] at this
  rw [this]; rfl

/-! ## The case `%4` -/

/-- The arm `+collapse-lazy-atom` builds its gate. -/
theorem cr_cla_arm (d : Noun) : nock d claArm = some (C claBat (C (C (A 0x7478656e)
    (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) d)) := by
  unfold claArm; simp only [nock_exec]

/-- The block `[~ [%inc a b]~ %hop ~ t]`. -/
theorem cr_blob_inc_hop (a b t : Nat) : Blob.toNoun ⟨[], [Pole.inc a b], Termin.hop (jmp0 t)⟩
    = C (A 0) (C (C (C (A 0x636e69) (C (A a) (A b))) (A 0)) (C (A 0x706f68) (C (A 0) (A t)))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.inc, Jmp.toNoun, jmp0]

/-- The noun of the goal `[%next (lazy-from-reg r) ~ o]`. -/
theorem cr_goal_reg (r o : Nat) : (CGoal.toL (CGoal.next (lazyReg r) (jmp0 o)) : CGoalL CSet).toNoun
    = C (A 0x7478656e) (C (C (C (C (A 0x73696874) (A r)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A o))) := by
  simp [CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, lazyNoun, lazyReg, Sure.toNoun, Need.toNoun,
    HoonSet.toNoun_empty, Jmp.toNoun, jmp0, listNoun, Tag.this]

theorem cr_disp_n4 (t mono goal region sup D : Noun) :
    nock (crSubj mono (C (A 4) t) goal region sup D) crDol
      = nock (crSubj mono (C (A 4) t) goal region sup D) crK4 := by
  nock_open crDol
  simp [nock_exec, crSubj, crTc, crT]

/-! ## `lazy-from-need` and the case `%3` -/

def lfnBat : Noun :=
  C (C (C (A 0) (A 6)) (C (A 1) (A 0))) (C (A 1) (C (A 0) (A 0)))

def lfnArm : Noun := C (A 8) (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (C (A 1) lfnBat) (C (A 0) (A 1))))

/-- `lazy-from-need` is arm `94` of the types core: `[[ned ~] ~ ~]`. -/
theorem ct_lfn_at : slot? 94 compTypes = some lfnArm := by kernel_rfl

theorem ct_lfn_arm (d : Noun) : nock d lfnArm = some (C lfnBat (C (C (A 0x656e6f6e) (A 0)) d)) := by
  unfold lfnArm; simp only [nock_exec]

theorem ct_lfn_gate (n d : Noun) :
    nock (C lfnBat (C n d)) lfnBat = some (C (C n (A 0)) (C (A 0) (A 0))) := by
  nock_open lfnBat; simp only [nock_exec]

/-- The block `[~ ~ %clq r z o]`. -/
theorem cr_blob_clq (r : Nat) (z o : Jmp) : Blob.toNoun ⟨[], [], Termin.clq r z o⟩
    = C (A 0) (C (A 0) (C (A 0x716c63) (C (A r) (C z.toNoun o.toNoun)))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Tag.clq]

/-- The block `[~ ~ %clq r [~ z] [~ o]]`. -/
theorem cr_blob_clq0 (r z o : Nat) : Blob.toNoun ⟨[], [], Termin.clq r (jmp0 z) (jmp0 o)⟩
    = C (A 0) (C (A 0) (C (A 0x716c63) (C (A r) (C (C (A 0) (A z)) (C (A 0) (A o)))))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Tag.clq, Jmp.toNoun, jmp0]

/-- The block `[~ [%imm k r]~ %don r]`. -/
theorem cr_blob_imm_don (k : Noun) (r : Nat) : Blob.toNoun ⟨[], [Pole.imm k r], Termin.don r⟩
    = C (A 0) (C (C (C (A 0x6d6d69) (C k (A r))) (A 0)) (C (A 0x6e6f64) (A r))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.don, Tag.imm]

theorem cr_disp_n3 (t mono goal region sup D : Noun) :
    nock (crSubj mono (C (A 3) t) goal region sup D) crDol
      = nock (crSubj mono (C (A 3) t) goal region sup D) crK3 := by
  nock_open crDol
  simp [nock_exec, crSubj, crTc, crT]


/-! ## The case `%5`

The body `crK5` is cut into named parts (`cr5_eq`): the two fresh registers,
the branch over the goal `cr5Br` that returns the block `o` of the
comparison, and the tail `cr5Tail` = the run of `q` (`cr5Tail`), `+past`
(`cr5T2`), the run of `p` and `+copy` (`cr5T3`). -/

def cr5Br : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6b636970)) (C (A 0) (A 1004)))) (C (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x717165)) (C (C (A 0) (A 6)) (C (C (A 0) (A 2)) (C (A 7) (C (C (A 0) (A 502)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f64)) (C (A 0) (A 1004)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x6e6f64)))) (C (A 0) (A 14)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x6e6f64)))) (C (A 0) (A 14)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x717165)) (C (C (A 0) (A 126)) (C (C (A 0) (A 62)) (C (C (C (A 1) (A 0)) (C (A 0) (A 6))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))))))))))))))))))))))))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x7478656e)) (C (A 0) (A 1004))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x55fe) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1014))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 8118)))) (C (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x757165)) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x706f68)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 0x3fb7))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 0))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xabffa) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x717165)) (C (C (A 0) (A 30)) (C (C (A 0) (A 14)) (C (C (C (A 1) (A 0)) (C (A 0) (A 4))) (C (C (A 1) (A 0)) (C (A 0) (A 5)))))))))))) (C (A 0) (A 2)))))))))))))))))))))))))))))))))))

def cr5T3 : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 8) (C (C (A 9) (C (A 94) (C (A 0) (A 0x3fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 62)))))) (C (A 0) (A 2)))))))) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 8170))) (C (A 0) (A 63)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0x55dae) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))))))))

def cr5T2 : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 8170)) (C (A 0) (A 8174))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr5T3))))))))

def cr5Tail : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 8) (C (C (A 9) (C (A 94) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 6)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))) (C (A 10) (C (C (A 58) (C (A 0) (A 2027))) (C (A 0) (A 15)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr5T2))))))))

def cr5Head : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 31)))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) cr5Br)) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr5Tail))))))))))))))))))))))))

theorem cr5_eq : crK5 = cr5Head := by kernel_rfl

theorem cr_disp_n5 (t mono goal region sup D : Noun) :
    nock (crSubj mono (C (A 5) t) goal region sup D) crDol
      = nock (crSubj mono (C (A 5) t) goal region sup D) crK5 := by
  nock_open crDol
  simp [nock_exec, crSubj, crTc, crT]


/-- The noun of the goal `[%next (lazy-from-reg r) th]`. -/
theorem cr_goal_reg' (r : Nat) (th : Jmp) : (CGoal.toL (CGoal.next (lazyReg r) th) : CGoalL CSet).toNoun
    = C (A 0x7478656e) (C (C (C (C (A 0x73696874) (A r)) (A 0)) (C (A 0) (A 0))) th.toNoun) := by
  simp [CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, lazyNoun, lazyReg, Sure.toNoun, Need.toNoun,
    HoonSet.toNoun_empty, Tag.this]

theorem cr_past_at : slot? 7166 comp.door = some paArm := comp_past_at

theorem cr_past_arm (d : Noun) : nock d paArm = some (C paBat (C (C (C (A 0x7478656e)
    (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (C (C (A 0) (A 0)) (A 0))) d)) := by
  unfold paArm; simp only [nock_exec]

theorem cr_cp_arm (d : Noun) : nock d cpArm = some (C cpBat (C (C (C (A 0x7478656e)
    (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0))))
    (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))) d)) := by
  unfold cpArm; simp only [nock_exec]


/-- The branch of `%5` over the goal: the block `o` that compares `rp` with
`rq`. -/
noncomputable def cr5BrM (rp rq : Nat) : CGoal CSet → CM (TreapMap mugF) Nat
  | CGoal.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
  | CGoal.done => do
      let (o0, o1) ← doneBlocks
      emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
  | CGoal.next laz th => do
      let a ← collapseLazyAtom ⟨laz, th⟩
      match a with
      | Option.none =>
          if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
          else fun _ => Option.none
      | some (r, o) => do
          let (z, o') ← forl r o
          emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩

theorem cr_blob_eqq (l r : Nat) (z o : Jmp) : Blob.toNoun ⟨[], [], Termin.eqq l r z o⟩
    = C (A 0) (C (A 0) (C (A 0x717165) (C (A l) (C (A r) (C z.toNoun o.toNoun))))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Tag.eqq]

theorem cr_blob_eqq0 (l r z o : Nat) : Blob.toNoun ⟨[], [], Termin.eqq l r (jmp0 z) (jmp0 o)⟩
    = C (A 0) (C (A 0) (C (A 0x717165) (C (A l) (C (A r) (C (C (A 0) (A z)) (C (A 0) (A o))))))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Tag.eqq, Jmp.toNoun, jmp0]

theorem cr_blob_equ (l r t : Nat) : Blob.toNoun ⟨[], [Pole.equ l r], Termin.hop (jmp0 t)⟩
    = C (A 0) (C (C (C (A 0x757165) (C (A l) (A r))) (A 0)) (C (A 0x706f68) (C (A 0) (A t)))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.equ, Jmp.toNoun, jmp0]

/-- **The branch of `%5`** is `cr5BrM`, on a fork-free goal with no look at
`0` (`+collapse-lazy-atom` and `+forl` for a `%next` goal). -/
theorem cr5_br (h7 : slot? 7 ctx = some compK) (x : GenRest) (hx : x.NoSoft) (gl : CGoal CSet)
    (hlok : crLokOk gl) (mono nomm region sup : Noun) (rp rq : Nat) (g : Gen (TreapMap mugF)) :
    nock (C (A rq) (C (A rp) (crSubj mono nomm (CGoal.toL gl).toNoun region sup (compCore g x ctx)))) cr5Br
      = (cr5BrM rp rq gl g).map fun p => C (A p.1) (genNoun p.2 x) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hD1 := comp_re_at
  have hD2 := comp_emit_at
  cases gl with
  | pick z o =>
    have he := cf_emit (x := x) hc g ⟨[], [], Termin.eqq rp rq z o⟩
    rw [cr_blob_eqq] at he
    simp only [compCore]
    generalize comp.door = Dr at hD1 hD2 he ⊢
    nock_open cr5Br
    simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hD2, comp_emit_arm, he, cr5BrM, cf_emit_g]
  | done =>
    have hre0 := comp_re' ctx x g
    have hre1 := comp_re' ctx x { g with re := g.re + 1 }
    have he0 := cf_emit (x := x) hc { g with re := g.re + 1 + 1 } ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩
    rw [cr_blob_imm_don] at he0
    have he1 := cf_emit (x := x) hc (cfEmitG ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩
      { g with re := g.re + 1 + 1 }) ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩
    rw [cr_blob_imm_don] at he1
    generalize hgC : cfEmitG ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩
      (cfEmitG ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩ { g with re := g.re + 1 + 1 }) = gC at he1
    have he2 := cf_emit (x := x) hc gC ⟨[], [], Termin.eqq rp rq (jmp0 g.bo) (jmp0 (g.bo + 1))⟩
    rw [cr_blob_eqq0] at he2
    simp only [compCore, cf_emitG_bo] at hre0 hre1 he1 ⊢
    have hm : cr5BrM rp rq CGoal.done g = some (gC.bo, cfEmitG ⟨[], [], Termin.eqq rp rq (jmp0 g.bo)
        (jmp0 (g.bo + 1))⟩ gC) := by
      rw [← hgC]
      simp [cr5BrM, doneBlocks, re, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo, cf_emitG_re]
    rw [hm]
    generalize comp.door = Dr at hD1 hD2 he0 he1 he2 hre0 hre1 ⊢
    nock_open cr5Br
    simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hre0, hre1, hD1, hD2, comp_emit_arm, he0, he1,
      he2, cf_emitG_bo]
  | next laz th =>
    obtain ⟨args, there⟩ := th
    have hcl := comp_collapse_lazy_atom h7 x g laz ⟨args, there⟩ hlok (hx there) (fun _ g' _ => hx g'.bo)
    rw [collapseLazyAtomL_mk] at hcl
    have hDc := comp_cla_at
    have hDf := comp_fl_at
    simp only [compCore, Jmp.toNoun] at hcl ⊢
    rcases ecl : collapseLazyAtom (⟨laz, ⟨args, there⟩⟩ : Next CSet) g with _ | ⟨a, g1⟩
    · rw [ecl] at hcl
      generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
      nock_open cr5Br
      simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, hDc, cr_cla_arm, hcl, cr5BrM,
        ecl, bind, StateT.bind, Jmp.toNoun]
    · rw [ecl] at hcl
      rcases a with _ | ⟨r, o⟩
      · cases args with
        | cons a0 rest =>
          simp only [listNoun, unitNoun, Option.map_some] at hcl
          generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
          nock_open cr5Br
          simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, hDc, cr_cla_arm, hcl,
            cr5BrM, ecl, bind, StateT.bind, Jmp.toNoun, unitNoun, listNoun]
        | nil =>
          simp only [listNoun] at hcl
          have he := cf_emit (x := x) hc g1 ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 there)⟩
          rw [cr_blob_equ] at he
          generalize comp.door = Dr at hDc hD1 hD2 hDf hcl he ⊢
          nock_open cr5Br
          simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, hDc, cr_cla_arm, hcl,
            cr5BrM, ecl, bind, StateT.bind, Jmp.toNoun, unitNoun, listNoun, hD2, comp_emit_arm, he, cf_emit_g]
      · have hfl := comp_forl (x := x) hc g1 r o
        rw [fl_forl_eq] at hfl
        simp only [cf_emitG_bo, Option.map_some] at hfl
        generalize hg2 : cfEmitG (flB3 (g1.re + 1) g1.bo) (cfEmitG (flB2 g1.re g1.bo)
          (cfEmitG (flB1 r o) { g1 with re := g1.re + 1 + 1 })) = g2 at hfl
        have he := cf_emit (x := x) hc g2 ⟨[], [], Termin.eqq rp rq (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩
        rw [cr_blob_eqq0] at he
        simp only [compCore] at hfl
        have hm : cr5BrM rp rq (CGoal.next laz ⟨args, there⟩) g = some (g2.bo,
            cfEmitG ⟨[], [], Termin.eqq rp rq (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩ g2) := by
          rw [← hg2]
          simp [cr5BrM, ecl, fl_forl_eq, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo]
        rw [hm]
        generalize comp.door = Dr at hDc hD1 hD2 hDf hcl he hfl ⊢
        nock_open cr5Br
        simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, hDc, cr_cla_arm, hcl,
          Jmp.toNoun, unitNoun, hDf, comp_fl_arm, hfl, hD2, comp_emit_arm, he]



/-! ## The case `%10`

`crK10` is `+simple-next`, `+into` on the axis, then the tail `cr10Tail`:
`+past` of `[%next rec ~ o]` with `v`, the run of `v` into the donor need,
`+past` with `q`, the run of `q` into the recipient need, and `+copy`. -/

def cr10Tail : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x7478656e)) (C (C (A 0) (A 10)) (C (C (A 1) (A 0)) (C (A 0) (A 11))))))) (C (C (A 0) (A 4053)) (C (A 0) (A 2030))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 0) (A 12)) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 4053))) (C (A 0) (A 15)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 8171)) (C (A 0) (A 8174))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 0) (A 58)) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 8171))) (C (A 0) (A 63)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0x55dae) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))))))))))))))))))))))))))))))))

def cr10Head : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1372) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 2004)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr10Tail))))))))))))))))

theorem cr10_eq : crK10 = cr10Head := by kernel_rfl

theorem cr_disp_n10 (t mono goal region sup D : Noun) :
    nock (crSubj mono (C (A 10) t) goal region sup D) crDol
      = nock (crSubj mono (C (A 10) t) goal region sup D) crK10 := by
  nock_open crDol
  simp [nock_exec, crSubj, crTc, crT]

theorem cr_jmp0 (o : Nat) : (jmp0 o).toNoun = C (A 0) (A o) := by
  simp [Jmp.toNoun, jmp0, listNoun]

theorem cr_int_arm (d : Noun) : nock d intArm = some (C intBat (C (C (C (A 0x7478656e)
    (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (A 0)) d)) := by
  unfold intArm; simp only [nock_exec]



/-! ## The cons case (in part)

`crKc` is the `=>` that turns a `%done` goal into `[%next (lazy-from-reg r)
~ o]` (a block `[%don r]`), then the `?-`: `crcPick` for `%pick` (a `%bom`
block, `q`, `+past`, `p`, `+copy`) and, behind a `%toss` hint, `+split` and
the tail `crcNTail` for `%next`.  The tail is linked (`crc_ntail`); the
branch `%pick` and the head are not. -/

def crcNTail : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x7478656e)) (C (C (A 0) (A 4)) (C (C (A 1) (A 0)) (C (A 0) (A 11))))))) (C (C (A 0) (A 501)) (C (A 0) (A 1006))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 0) (A 26)) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 501))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 2036)) (C (A 0) (A 4078))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 0) (A 58)) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 2036))) (C (A 0) (A 31)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0x55dae) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))))))))))))))))))))))))))))))))

def crcPick : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0x6d6f62) (A 0)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 1) (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))) (C (A 10) (C (C (A 58) (C (A 0) (A 245))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 1012)) (C (A 0) (A 2030))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 1) (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 1012))) (C (A 0) (A 15)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0x55dae) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))))))))))))))))))))))))))))))))

def crcHead : Noun :=
  (C (A 7) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f64)) (C (A 0) (A 236)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x6e6f64)) (C (A 0) (A 2)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))) (C (A 0) (A 7)))))))))))))))))))) (C (A 0) (A 1))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6b636970)) (C (A 0) (A 236)))) (C crcPick (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x7478656e)) (C (A 0) (A 236))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2aaefa) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 246))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) crcNTail)))))))))))))))

theorem crc_eq : crKc = crcHead := by kernel_rfl

theorem cr_split_at : slot? 1748730 comp.door = some comp.split.arm := by kernel_rfl


end Compiler
end Formalization
