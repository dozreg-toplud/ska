import lemmas.Compiler.CompSccCallGate
import lemmas.Compiler.CompRunAllSix
import lemmas.Compiler.CompKernGen
import lemmas.Compiler.CompStraightN
import lemmas.Ska.DatFacts

/-!
# The gate of `+compile-unary` on an SCC of one bell, on the class with `%6`

The chain of `CompSccCallGate.lean` (`cu_gate_scc_one_f_c`, on `indOk`)
restated on `SixOk` (the plain class with `%6`) with `Bake.NoAx0`.  What the
old chain read of `indOk` (README Gaps 9) and what takes its place here:

1. the run at the entry (`comp_run_entry_c`): `comp_run_entry_six`, from
   `comp_run_all_l6`;
2. `+inlined` is the identity (`inl_gate_ind`): `indPure_of_sixOk`;
3. `args.then` empty (`args_frag_c`): not needed, the final pass splits on
   it and both sides crash;
4. a fork-free result of the final pass (`scc_sur_frag_c`, for
   `+shape-collapse` and `+coerce-lazy`): a named hypothesis, `FinSure`.
   It is false on `SixOk` in general (a `%6` under `%done` leaves a fork
   in the result), and `+shape-collapse` on forks has no model.  `+sure-of`
   succeeds by `GRes` (`scc_sur_six`).  `FinSure` holds of `[7 [1 k] c]`
   for every `c` (`finSure_n7_n1`);
5. `cond` empty at `+to-straight` (`mem_cond_frag_c`, `crx_run`): the
   named hypothesis `TsOn Q` with `Q` of the `cond` that the passes reach.
   `TsMapAt` (`Q` true: `+to-straight` on every `cond`, the map branch
   that track I is proving) closes it with no hypothesis on the run;
   `TsOn` of an empty `cond` is proved (`tsOn_empty`, by `tsn_at`);
6. `+kerf` of the unary pass on a fork-free result (`comp_kerf`):
   `comp_kerf_all`.

`Bake.NoAx0` of the two nomms comes from `+fol-loop` (`folLoop_noAx0`):
`FolMade` (`cu_gate_scc_one_six_fol`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-! ## The named hypotheses -/

/-- **`+to-straight` on the sample `[%next [[ned ~] ~ ~] ~ o]`** of a final
pass, on every state whose `cond` meets `Q`: the noun of `toStraightF`. -/
def TsOn (Q : TreapMap mugF (Nat × List Nat) → Prop) : Prop :=
  ∀ (ctx : Noun), slot? 7 ctx = some compK → ∀ (g : Gen (TreapMap mugF)) (x : GenRest) (o : Nat) (ned : Need),
    Q g.cond → isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0 = true →
    nock (C tsBat (C (tsSampleN (A o) ned.toNoun) (compCore g x ctx))) tsBat
      = (toStraightF g.cond g.blocks ned o).map Straight.toNoun

/-- **The map branch of `+to-straight`** (README Gaps 9, track I):
`tsn_at` on every `cond`, the one hypothesis of `cu_gate_scc_one_six`
that is not on the state nouns or the run. -/
def TsMapAt : Prop := TsOn fun _ => True

/-- **The final pass of `nm` returns a fork-free `laz`.** -/
def FinSure (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ nex g1, runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1) →
    nex.laz = Lazy.ofSure nex.laz.sure

/-- `[7 [1 k] c]` returns `[*sure ~ ~]` on every goal, so its final pass is
fork-free for every `c`. -/
theorem finSure_n7_n1 (env : CallEnv) (k : Noun) (c : Nomm) : FinSure env (Nomm.n7 (Nomm.n1 k) c) := by
  intro nex g1 h
  simp only [runLC] at h
  obtain ⟨n1, g2, -, h⟩ := bind_some h
  simp only [NextL.goal] at h
  obtain ⟨o, g3, -, h⟩ := bind_some h
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-! ## The facts of the class -/

theorem indPure_of_sixOk : ∀ (n : Nomm), SixOk n = true → indPure n = true
  | Nomm.cons p q, h => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [indPure, Bool.and_eq_true]; exact ⟨indPure_of_sixOk p h.1, indPure_of_sixOk q h.2⟩
  | Nomm.n0 _, _ => rfl
  | Nomm.n1 _, _ => rfl
  | Nomm.n2 p q Option.none, h => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [indPure, Bool.and_eq_true]; exact ⟨indPure_of_sixOk p h.1, indPure_of_sixOk q h.2⟩
  | Nomm.n3 p, h => by simp only [SixOk] at h; simp only [indPure]; exact indPure_of_sixOk p h
  | Nomm.n4 p, h => by simp only [SixOk] at h; simp only [indPure]; exact indPure_of_sixOk p h
  | Nomm.n5 p q, h => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [indPure, Bool.and_eq_true]; exact ⟨indPure_of_sixOk p h.1, indPure_of_sixOk q h.2⟩
  | Nomm.n6 p q r, h => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [indPure, Bool.and_eq_true]
    exact ⟨⟨indPure_of_sixOk p h.1.1, indPure_of_sixOk q h.1.2⟩, indPure_of_sixOk r h.2⟩
  | Nomm.n7 p q, h => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [indPure, Bool.and_eq_true]; exact ⟨indPure_of_sixOk p h.1, indPure_of_sixOk q h.2⟩
  | Nomm.n10 a v q, h => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [indPure, Bool.and_eq_true]; exact ⟨indPure_of_sixOk v h.1.2, indPure_of_sixOk q h.2⟩
  | Nomm.n2 _ _ (some _), h => by simp [SixOk] at h
  | Nomm.n11s _ _ _, h => by simp [SixOk] at h
  | Nomm.n11d _ _ _ _, h => by simp [SixOk] at h
  | Nomm.n12 _ _, h => by simp [SixOk] at h
  | Nomm.mean _ _ _ _ _, h => by simp [SixOk] at h

/-- **`+run` at the entry of `+comp` on the class with `%6`.** -/
theorem comp_run_entry_six (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (n : Nomm) (hn : SixOk n = true) (ha : Bake.NoAx0 n) :
    CompRunAtC env ctx n (CGoal.toL CGoal.done) [] genEntry :=
  fun msup => comp_run_all_l6 h7 hcode env n hn ha msup [] CGoalL.done genEntry rfl

theorem lall_root {Q : Sure CSet → Prop} {laz : Lazy CSet} (h : LAll Q laz) : Q laz.sure := by
  obtain ⟨s, fk, bd⟩ := laz
  exact h.1

/-- What the run at the entry returns: no look at `0` anywhere in its `laz`. -/
theorem entry_lok (env : CallEnv) {n : Nomm} (hn : SixOk n = true) (ha : Bake.NoAx0 n) {nex : NextL CSet}
    {g1 : Gen (TreapMap mugF)}
    (hrun : runLC env Option.none n (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1)) :
    LAll CrLok nex.laz := by
  obtain ⟨-, -, hG, -⟩ := res_all6 env n hn ha Option.none [] CGoalL.done gen0 g1 nex rfl hrun
  simp only [NextL.goal, GInv] at hG
  exact lall_mono (fun s h => h.1) hG.1.1

/-! ## The final pass of `+compile-scc-in` (copied from `CompFinish.lean` and `CompSccCallGate.lean`, with `TsOn Q` for `cond` empty and `comp_run_entry_six`) -/






/-! ## The unary pass -/

/-! ## The top -/

/-! ## `NoAx0` from `+fol-loop` -/

/-- **`n` is a nomm that `+fol-loop` returns** (at some fuel, on some
formula, subject, state, with some environment and memo). -/
def FolMade (n : Nomm) : Prop :=
  ∃ (M : Type → Type → Type) (_ : Ana.Treap M) (R : Type) (fenv : Ana.Env R) (memoF : Ana.Memo M) (k : Nat),
    ∃ fol sub seat mk bc df gen out gen',
    Ana.folLoop fenv memoF k fol sub seat mk bc df gen = some (out, gen') ∧ out.nomm = n

theorem folMade_noAx0 {n : Nomm} (h : FolMade n) : Bake.NoAx0 n := by
  obtain ⟨M, _, R, fenv, memoF, k, fol, sub, seat, mk, bc, df, gen, out, gen', e, rfl⟩ := h
  exact Ana.folLoop_noAx0 fenv memoF k fol sub seat mk bc df gen out gen' e

/-! ## Examples with `%6` -/

/-- `[6 [0 2] [4 0 3] [1 0]]`, the `%6` of `sixEx`. -/
example : sixEx = Nomm.n6 (Nomm.n0 2) (Nomm.n4 (Nomm.n0 3)) (Nomm.n1 (A 0)) := rfl

end Compiler
end Formalization
