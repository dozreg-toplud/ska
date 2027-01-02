import proofs.Link.Analysis.SkaJointConv

/-!
# `+ska-callgraph` against `Ana.skaCallgraph`

The gate `+ska-callgraph` (arm `682` of `ana`, `ska_cg.arm`, battery
`ska_cg.battery`) on the sample `[[bus fol] memo-final reg hot eva sta]` with the context
`ana`.  Its battery is split by the kernel (`cg_battery_eq`):
`[8 [1 st-bunt] [7 [10 [1534 [0 59]] [0 1]] [8 [1 K_bat] [8 cgA cgT]]]]`,
the bunt of `ska-state` with `regs` edited, the core `K` (`cgK`), the call
`cgA` of `+analyze` on the root, which `analyze_runs` gives, and the print
`cgT`: the gate `print-ska` at axis `254` of `ana` (`cg_ps_at`), whose battery
`[9 97710 [0 255]]` pulls the arm `same` of layer 2 (`same_at`), because
`ska-verb` is not defined, so the trap of the print (`cgTrap`, kept whole: it
quotes the type of the result) never runs, and `same` returns
`[g.st.res regs.st.res]`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

set_option linter.unusedSimpArgs false

/-! ## The pieces of the battery -/

/-- The trap `|.` of the print of `+ska-callgraph`, kept whole. -/
noncomputable def cgTrap : Noun := (slot? 8589930429 ska_cg.battery).getD (A 0)

/-- The bunt of `ska-state`. -/
def cgStBunt : Noun :=
  (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))))))))))))))))))))))

/-- The call of `+analyze` on `[[bus fol] st]`. -/
def cgA : Noun :=
  C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 1))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 120)) (C (A 0) (A 121)))))
      (C (A 0) (A 14)))) (C (A 0) (A 2)))))))

/-- **A print** `%-  (print-ska n |.(..))  gen`: the gate `print-ska` (at axis `X` of the
subject) slammed with `[n trap]`, and what it returns slammed with the product of `g`, for any
trap `t` (`ps_run`; `proofs/generated/tools/gen/rfcut.py` writes the prints of `+register-fast` so). -/
def psF (X n : Nat) (t g : Noun) : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 0) (A X)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6)
      (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A n)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) t) (C (A 0) (A 1)))))))
      (C (A 0) (A 2))))))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) g) (C (A 0) (A 2)))))))

/-- The print: `print-ska` slammed with `[0 trap]`, and what it returns
slammed with `[g.st.res regs.st.res]`, for any trap `t`. -/
def cgTF (t : Noun) : Noun :=
  psF 8190 0 t (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 10)) (C (A 0) (A 12286)))))

/-- The print of `+ska-callgraph`. -/
noncomputable def cgT : Noun := cgTF cgTrap

/-- One `=.` of the state: `X` computed and put at axis `a`, then `F`. -/
def cgEd (a : Nat) (X F : Noun) : Noun :=
  C (A 7) (C (C (A 10) (C (C (A a) X) (C (A 0) (A 1)))) F)

/-- `(~(put by kith.st) [bus fol] [~ 0 [[fol [bus fol]] ~ ~] 0])`. -/
def cgKith : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 65535)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 446))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 56)) (C (A 0) (A 57))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (C (A 0) (A 57)) (C (C (A 0) (A 56)) (C (A 0) (A 57)))) (C (A 1) (C (A 0) (A 0)))) (C (A 1) (A 0))))))))) (C (A 0) (A 2)))))))

/-- The six `=.` of `+ska-callgraph` on the bunt of the state: `regs`, `hot`,
`eva`, `bud`, `sta`, `kith`. -/
def cgEds (F : Noun) : Noun :=
  cgEd 6142 (C (A 0) (A 118)) (cgEd 12286 (C (A 0) (A 238)) (cgEd 49150 (C (A 0) (A 478))
    (cgEd 0x17ffe (C (A 9) (C (A 1526) (C (A 0) (A 15)))) (cgEd 24574 (C (A 0) (A 479)) (cgEd 190 cgKith F)))))

theorem cg_battery_eq : ska_cg.battery =
    C (A 8) (C (C (A 1) cgStBunt) (cgEds
      (C (A 8) (C (C (A 1) ska_cg.k_bat) (C (A 8) (C cgA cgT)))))) := by kernel_rfl

/-- The arm `+ev-tries`, a constant. -/
theorem ev_tries_at : slot? 1526 ana = some (C (A 1) (A 1048576)) := by kernel_rfl

/-! ## `print-ska` and `same` -/

/-- The sample of the gate `print-ska`. -/
noncomputable def psSam : Noun := (slot? 1018 ana).getD (A 0)

/-- The context of the gate `print-ska`. -/
noncomputable def psCtx : Noun := (slot? 1019 ana).getD (A 0)

theorem cg_ps_at : slot? 254 ana = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C psSam psCtx)) := by kernel_rfl

theorem ps_ctx_layer2 : slot? 63 psCtx = some layer2 := by kernel_rfl

/-- The arm `same` of layer 2, `|*(* +<)`. -/
def sameArm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 0) (A 6))) (C (A 0) (A 1))))

theorem same_at : slot? 97710 layer2 = some sameArm := by kernel_rfl

/-- **A print returns what `g` returns**, whatever the trap, for a gate `print-ska` (at axis
`X`) whose battery pulls `same` from its context: `g` runs on the subject with the gate `same`
pushed. -/
theorem ps_run (S sam ctx l2 t g : Noun) (X n : Nat)
    (h : slot? X S = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C sam ctx)))
    (hc : slot? 63 ctx = some l2) (hs : slot? 97710 l2 = some sameArm) :
    nock S (psF X n t g) = nock (C (C (C (A 0) (A 6)) (C (A 0) l2)) S) g := by
  unfold psF
  simp only [nock_exec, h, Option.bind_some, hc, hs]
  unfold sameArm
  simp only [nock_exec, Option.bind_some]
  cases hg : nock (C (C (C (A 0) (A 6)) (C (A 0) l2)) S) g <;> simp [nock_exec]

/-- **The print** returns `[g.st.res regs.st.res]`, whatever the trap, for a
gate `print-ska` whose battery pulls `same` from its context. -/
theorem cg_print (S sam ctx l2 t : Noun)
    (h : slot? 8190 S = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C sam ctx)))
    (hc : slot? 63 ctx = some l2) (hs : slot? 97710 l2 = some sameArm) :
    nock S (cgTF t) = (slot? 10 S).bind fun a => (slot? 12286 S).bind fun b => some (C a b) := by
  unfold cgTF
  rw [ps_run S sam ctx l2 t _ 8190 0 h hc hs]
  cases h10 : slot? 10 S <;> cases h12286 : slot? 12286 S <;> simp [nock_exec, h10, h12286]

theorem slot8190 (a b c d e X : Noun) :
    slot? 8190 (C a (C b (C c (C d (C e X))))) = slot? 254 X := by
  simp only [nock_exec]

/-! ## The core `K` and the run -/

/-- The sample of `+ska-callgraph`: `[[bus fol] memo-final reg hot eva sta]`. -/
noncomputable def cgSam (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R) : Noun :=
  C (identNoun root) (C (memoNoun memoF) (C (regsNoun reg) (C (A 0) (C (A env.eva) (A 1)))))

/-- The core `K` that the gate builds. -/
noncomputable def cgK (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R) : Noun :=
  C ska_cg.k_bat (C ((SkaState.init (M := FinMap) env root reg).toNoun regsNoun)
    (C ska_cg.battery (C (cgSam regsNoun env root memoF reg) ana)))

/-- The map with one entry. -/
theorem put_empty_toNoun {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) (k : κ) (v : ν) :
    Treap.toNoun f (Treap.put (Treap.empty : FinMap κ ν) k v) = C (C (TKey.enc k) (f v)) (C (A 0) (A 0)) := by
  have h := FinMap.putF_toNoun f (Treap.empty : FinMap κ ν) k v
  rw [show FinMap.toNoun f (Treap.empty : FinMap κ ν) = A 0 from FinMap.toNoun_empty f] at h
  have h2 : putF mugF (TKey.enc k) (f v) (A 0) = some (C (C (TKey.enc k) (f v)) (C (A 0) (A 0))) := by
    simp [putF]
  rw [h2] at h
  exact (Option.some.inj h).symm

/-- `kith` of the state at the start: the root, found by nothing. -/
noncomputable def rootKith (root : Ident) : Kith FinMap := ⟨none, 0, Treap.put Treap.empty root.2 root, 0⟩

theorem rootKith_toNoun (root : Ident) : (rootKith root).toNoun
    = C (A 0) (C (A 0) (C (C (C root.2 (identNoun root)) (C (A 0) (A 0))) (A 0))) := by
  unfold rootKith Kith.toNoun
  rw [put_empty_toNoun]; rfl

theorem init_toNoun (regsNoun : R → Noun) (env : Env R) (root : Ident) (reg : R) :
    (SkaState.init (M := FinMap) env root reg).toNoun regsNoun =
      C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (Treap.toNoun Kith.toNoun (Treap.put (Treap.empty : FinMap Ident (Kith FinMap)) root (rootKith root)))
        (C (A 0) (C (A 0) (C (A 0) (C (A 0)
        (C (regsNoun reg) (C (A 0) (C (A 1) (C (A env.eva) (C (A evTries) (C (A 0) (C (A 0) (C (A 0)
          (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))))))))))))))))))))) := by
  simp only [SkaState.toNoun, SkaState.init, memoNoun, Stats.toNoun, empty_toNoun, rootKith, listNoun, flag,
    show Treap.setNoun (Treap.empty : FinMap Ident Unit) = A 0 from FinMap.setNoun_empty,
    show Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 from FinMap.setNoun_empty, Bool.false_eq_true, ite_false]

theorem cgK_31 (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R) :
    slot? 31 (cgK regsNoun env root memoF reg) = some ana := rfl

theorem cgK_2 (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R) :
    slot? 2 (cgK regsNoun env root memoF reg) = some ska_cg.k_bat := rfl

theorem cgK_122 (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R) :
    slot? 122 (cgK regsNoun env root memoF reg) = some (memoNoun memoF) := by
  unfold cgK cgSam; simp only [nock_exec]

/-- The battery of `+ska-callgraph` is the call of `+analyze` on the root and
the initial state in the core `cgK`, then the print. -/
theorem cg_run (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R) :
    nock (C ska_cg.battery (C (cgSam regsNoun env root memoF reg) ana)) ska_cg.battery =
      (nock (anaSubj regsNoun (cgK regsNoun env root memoF reg) root (SkaState.init env root reg)) ska_analyze.battery).bind
        fun x => nock (C x (cgK regsNoun env root memoF reg)) cgT := by
  conv => lhs; arg 2; rw [cg_battery_eq]
  have hl2 : slot? 8191 ana = some layer2 := by kernel_rfl
  have hk : nock (C by.put.battery (C (C (C root.1.toNoun root.2) (C (A 0) (C (A 0) (C (C (C root.2
      (C root.1.toNoun root.2)) (C (A 0) (A 0))) (A 0))))) (C by.battery (C (A 0) layer2)))) by.put.battery
      = some (Treap.toNoun Kith.toNoun (Treap.put (Treap.empty : FinMap Ident (Kith FinMap)) root (rootKith root))) := by
    have h := FinMap.putF_toNoun Kith.toNoun (Treap.empty : FinMap Ident (Kith FinMap)) root (rootKith root)
    rw [rootKith_toNoun, show FinMap.toNoun Kith.toNoun (Treap.empty : FinMap Ident (Kith FinMap)) = A 0 from
      FinMap.toNoun_empty _] at h
    exact put_gate layer2 gorIn_morIn_layer2 _ _ _ _ h
  unfold cgK anaSubj cgA cgEds cgEd cgKith
  rw [init_toNoun]
  unfold cgSam identNoun cgStBunt evTries
  simp [nock_exec, kc_analyze_at, ska_analyze_arm, ev_tries_at, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hk]

/-- The print on a result of `+analyze`. -/
theorem cg_print_ana (regsNoun : R → Noun) (env : Env R) (root : Ident) (memoF : Memo FinMap) (reg : R)
    (r : Nat × SkaState FinMap R) :
    nock (C (anaNoun regsNoun r) (cgK regsNoun env root memoF reg)) cgT =
      some (C (Treap.toNoun FDatum.toNoun r.2.g) (regsNoun r.2.regs)) := by
  unfold cgT
  rw [cg_print _ psSam psCtx layer2 _ (by unfold cgK; rw [slot8190, cg_ps_at]) ps_ctx_layer2 same_at]
  unfold anaNoun SkaState.toNoun
  simp only [nock_exec, Option.bind_some]

section
variable (o : Noun → Option Noun) (ho : ∀ s, Below? (o s) (nock s evEvalBat)) (regsNoun : R → Noun) (env : Env R)
  (hmug : env.mug = mugF) (hhe : env.he = heSock) (hth : env.threshold = 32) (hsoft : env.softSpot = softSpotF)
  (hreg : RegisterFastIs regsNoun env) (hev : EvRuns (fun s _ => o s) regsNoun env.ev)
include ho hmug hhe hth hsoft hreg hev

/-- **`+ska-callgraph`**: the pill's gate on the sample
`[[bus fol] memo-final reg hot eva sta]` in its context `ana` returns
`[g regs]` of what `Ana.skaCallgraph` returns at any fuel. -/
theorem ska_callgraph_runs (root : Ident) (memoF : Memo FinMap) (reg : R) {r : Callgraph FinMap × R} {m : Nat}
    (hr : Ana.skaCallgraph env m root memoF reg = some r) :
    nock (C ska_cg.battery (C (cgSam regsNoun env root memoF reg) ana)) ska_cg.battery
      = some (C (Treap.toNoun FDatum.toNoun r.1) (regsNoun r.2)) := by
  unfold Ana.skaCallgraph at hr
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hr
  rw [cg_run, analyze_runs o ho regsNoun env memoF (cgK regsNoun env root memoF reg) (cgK_31 _ _ _ _ _) (cgK_2 _ _ _ _ _)
    (cgK_122 _ _ _ _ _) hmug hhe hth hsoft hreg hev root (SkaState.init env root reg) ha, Option.bind_some, cg_print_ana]

end

end Compiler
end Formalization
