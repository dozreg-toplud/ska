import lemmas.Ska.CompLeapTwiceRun
import lemmas.Compiler.CompRunSixF

/-!
# The case `%6` under `%next`: the head of phases S and L

The phases of `%6` under a `%next` goal are linked one by one (S on a
fork-free goal, K, F, L).  What is left here are the lemmas on the Nock of
the head that the case stated once on the run state (`CompRunStSixAll.lean`,
`CompRunStSixNext.lean`) reads: `next_mkg_noun`, `cr6s_head_ne` (the head
of phase S on a goal whose forks and bonds ask nothing, with `+leap` in
full: the Hoon then takes phase S, `+fork-sure` of `sure.laz.goal` dropping
the forks and bonds as the model's `sixNextSimpleC` does with `forkSure
laz.sure`, lines 4161 to 4180 of the Hoon, no departure), `cr6_head_crash`
(`+leap` crashes: both crash), `ginv_sureOnly` (`cr6s_s01_g`, `cr6s_s01` on any lazy
need, is the instance of `cr6_s01_step` in `CompRunSixInst.lean` since track M23).

Since track M23 the case itself on every `%next` goal and on every goal is
`linkM_sixNext` / `linkT_six` at `MT`, and the original lemmas
(`res_n6_nl`, **`comp_run_n6_next`**, `res_n6_next`, **`comp_run_n6_all`**,
`res_n6_all`) are its instances in `CompRunSixInst.lean`; the restatements of
`comp_run_n6_next` and `res_n6_nl` (`comp_run_n6_ne`, `res_n6_ne`, `comp_run_n6_nl`,
`comp_run_n6_l_f`, `comp_run_n6_l_ne`) are gone since track M28.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-! ## Phase S on a goal whose forks and bonds ask nothing -/

/-- The noun of a `%next` goal, its lazy need spelled out. -/
theorem next_mkg_noun (s : Sure CSet) (fk : List (Lazy.ForkE CSet)) (bd : List (Nat × Lazy CSet))
    (args : List (Option Nat)) (there : Nat) :
    (CGoalL.next (Lazy.mk s fk bd) ⟨args, there⟩ : CGoalL CSet).toNoun
      = C (A 0x7478656e) (C (C s.toNoun (C (listN (fk.map forkE)) (listN (bd.map bondE))))
          (C (listNoun (unitNoun A) args) (A there))) := by
  rw [cgl_next_noun, lazy_toNoun_mk]; rfl

/-- **The head of `%6` on the way to phase S** under a goal whose need with
the bunt sure is `+none-equivalent`: `lep` is `~` (given the Nock of
`+leap`), `?^  lep` fails, and so does the `?&`: `cr6S0` runs with `lep`
pushed. -/
theorem cr6s_head_ne (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (hLp : nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore g x ctx))) lp6Bat = some (A 0))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = true) :
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx)) crDol
      = nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
          (compCore g x ctx))) cr6S0 := by
  have hD := lp6_at
  obtain ⟨s, fk, bd⟩ := laz
  have hn := ne_all (Lazy.mk Sure.bunt fk bd)
  simp only [Lazy.fork, Lazy.bond] at hne
  rw [hne] at hn
  simp only [CGoalL.toNoun, lazy_toNoun_mk] at hn hLp ⊢
  simp only [Sure.toNoun, Sure.bunt, Need.toNoun, Tag.none, HoonSet.toNoun_empty] at hn
  rw [Nomm.toNoun, cr_disp_n6, cr6_eq]
  simp only [crSubj, compCore, Nomm.toNoun] at hLp ⊢
  generalize comp.door = Dr at hD hLp ⊢
  generalize s.toNoun = SN at hLp ⊢
  unfold cr6Head cr6NoLep cr6Lep cr6T2
  simp [nock_exec, hD, lp6_arm, hLp, h7, compK_ne, ne_arm, hn, loob]

/-- **The head of `%6` when `+leap` crashes**: the case crashes. -/
theorem cr6_head_crash (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (hLp : nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore g x ctx))) lp6Bat = Option.none) :
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx)) crDol = Option.none := by
  have hD := lp6_at
  obtain ⟨s, fk, bd⟩ := laz
  simp only [CGoalL.toNoun, lazy_toNoun_mk] at hLp ⊢
  rw [Nomm.toNoun, cr_disp_n6, cr6_eq]
  simp only [crSubj, compCore, Nomm.toNoun] at hLp ⊢
  generalize comp.door = Dr at hD hLp ⊢
  generalize s.toNoun = SN at hLp ⊢
  unfold cr6Head cr6Lep
  simp [nock_exec, hD, lp6_arm, hLp]

/-- `GInv` of a goal gives `GInv` of the goal with its sure need only. -/
theorem ginv_sureOnly {g : Gen (TreapMap mugF)} {laz : Lazy CSet} {th : Jmp} (h : GInv g (CGoalL.next laz th)) :
    GInv g (CGoalL.next (Lazy.mk laz.sure [] []) th) := by
  obtain ⟨s, fk, bd⟩ := laz
  obtain ⟨⟨hl, hn, -, -⟩, hd, hj⟩ := h
  refine ⟨⟨⟨hl.1, trivial, trivial⟩, ?_, ⟨List.nodup_nil, List.nodup_nil, trivial, trivial⟩, ?_⟩, hd, hj⟩
  · simp only [lregs, fregs, bregs, List.append_nil] at hn ⊢
    exact (List.nodup_append.1 hn).1
  · simp [llabs, flabs, blabs]

end Compiler
end Formalization
