import lemmas.Compiler.CompRunHintD
import lemmas.Compiler.CompRunHintMeanP
import lemmas.Compiler.CompRunStSixSoft

/-! # Hints on a run state, from their parts (track K43): the dropped cell-tag hint, the constant `%mean`

`[11 [tag h] q]` whose tag is not `hint-dynamic`: `+run` runs `q` under the goal of the whole and,
where the clue `h` is not `safe-nomm`, `+past`, the clue under `[%next bunt then]`, `+copy`
(lines 4354 to 4366).  The pill link on any run state is `comp_run_n11d_nd` (K14), from the links of
`q` and of the clue at the states the run reaches.

* `linkM_n11d_nd`: at ONE goal, from the link and result of `q` at that goal and the part of the
  clue (`PartM`: its link and result at every goal, `+past` over it), asked only where the clue is
  not `safe-nomm`: the link of the hint at that goal and its result (`GRes`).  The invariant at the
  clue's goal and the `CopyH` of `+copy` are `tail_pgoal`, `tail_copyH`, `tail_res` on the `Gen`s
  (`CompRunRes.lean`).

The T twin is `partH_n11d_nd` (`CompRunHintD.lean`, against `PartRTR` at every goal): the same proof
without the state.  It is kept (it is used by the hint class of the T side); this statement at `MT`
gives its link and result.

* `cmRest_of`, `res_cmFrom`: `%mean` with a constant (second section). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- **The dropped cell-tag hint at one goal, on any run state**: the link and the result of
`[11 [tag h] q]` (`tag` not `hint-dynamic`) from those of `q` at the goal and, where the clue is not
`safe-nomm`, the part of the clue. -/
theorem linkM_n11d_nd (M : RunSt) (h7 : slot? 7 ctx = some compK)
    {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} (hYk : YOkM M X Y) {cod : Bell → Option Bool}
    {tag : Nat} (hdy : hintDynamic tag = false) (h q : Nomm) (body : Noun) (region : List Nat) (goal : CGoalL CSet)
    (hR : ∀ g, R (Nomm.n11d tag h q body) goal region g = (do
        let nexFol ← R q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← M.lift (pastL cod nexFol h region)
        let nexToke ← R h (CGoalL.next (Lazy.ofSure Sure.bunt) nexFol.th) region
        M.lift (copyL nexToke nexFol.laz) : M.M (NextL CSet)) g)
    (hq : ∀ g, GInv (M.g g) goal → LinkM M R ctx X Y q goal region g) (hqr : ResAt M (R q) region goal)
    (H : safeNomm h = false → PartM M (R h) ctx cod X Y h region) :
    (∀ g, GInv (M.g g) goal → LinkM M R ctx X Y (Nomm.n11d tag h q body) goal region g) ∧
      ResAt M (R (Nomm.n11d tag h q body)) region goal := by
  have hG2 : ∀ (g g1 : M.σ) n1 n2 g2, GInv (M.g g) goal →
      R q goal region g = some (n1, g1) → pastL cod n1 h region (M.g g1) = some (n2, g2) →
      GInv g2 (CGoalL.next (Lazy.ofSure Sure.bunt) n2.th) := by
    intro g g1 n1 n2 g2 hi e1 e2
    have hG1 := (hqr g n1 g1 hi e1).2.2.1
    exact (tail_pgoal (p := h) hG1 (linv_bunt (M.g g1).re (M.g g1).bo) (gres_self hG1) e2).1
  have hap : ∀ (g1 : Gen (TreapMap mugF)) (n1 : NextL CSet), GInv g1 n1.goal →
      (lregs (Lazy.ofSure (Sure.bunt : Sure CSet)) ++ lregs n1.laz).Nodup := by
    intro g1 n1 hG1
    rw [lregs_bunt, List.nil_append]; exact hG1.1.2.1
  refine ⟨fun g hi => ?_, fun g nex g' hi he => ?_⟩
  · refine comp_run_n11d_nd M h7 hYk hdy h q body goal region g (hR g) (hq g hi) (fun hs => (H hs).past)
      (fun hs n1 g1 n2 g2 e1 e2 => (H hs).link _ (M.up g1 g2) (by rw [M.g_up]; exact hG2 g g1 n1 n2 g2 hi e1 e2))
      (fun hs n1 g1 n2 g2 n3 g3 e1 e2 e3 => ?_)
    have hG1 := (hqr g n1 g1 hi e1).2.2.1
    have R1 := (H hs).res _ (M.up g1 g2) n3 g3 (by rw [M.g_up]; exact hG2 g g1 n1 n2 g2 hi e1 e2) e3
    rw [M.g_up] at R1
    exact (tail_copyH (p := h) hG1 (linv_bunt (M.g g1).re (M.g g1).bo) (hap (M.g g1) n1 hG1) (gres_self hG1) e2 R1).1
  · rw [hR] at he
    obtain ⟨n1, g1, e1, he⟩ := RunSt.bind_some he
    have R0 := hqr g n1 g1 hi e1
    cases hs : safeNomm h with
    | true =>
      simp only [hs, if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact R0
    | false =>
      simp only [hs, Bool.false_eq_true, if_false] at he
      obtain ⟨n2, s2, e2, he⟩ := RunSt.bind_some he
      obtain ⟨n3, s3, e3, e4⟩ := RunSt.bind_some he
      have e2' := RunSt.lift_some e2
      have e4' := RunSt.lift_some e4
      have hG1 := R0.2.2.1
      have R1 := (H hs).res _ s2 n3 s3 (hG2 g g1 n1 n2 (M.g s2) hi e1 e2') e3
      obtain ⟨l, b, gi, rg⟩ := tail_res (p := h) hG1 (linv_bunt (M.g g1).re (M.g g1).bo) (hap (M.g g1) n1 hG1)
        (gres_self hG1) e2' R1 e4'
      refine ⟨Nat.le_trans R0.1 l, Nat.le_trans R0.2.1 b, gi, fun r hr => ?_⟩
      rcases rg r hr with e | e
      · rw [lregs_bunt, List.nil_append] at e
        exact R0.2.2.2 r e
      · exact Or.inl (Nat.le_trans R0.1 e)

/-! ## `%mean` with a constant, from parts (track K43)

The pill link on any run state is `comp_run_mean_no` (K31), whose premise `CmRest` asks the links of
`q` and of the trap `p` at the states the run reaches; `cm_steps` gives the invariant at those
states.  Here, as `cdRest_of` / `res_cdFrom` do for the kept `%11` (`CompRunHintKP.lean`): the
premise from the parts, and what the text returns.  The T twin is `partH_mean_no`
(`CompRunHintMeanP.lean`): the same two proofs at `MT`. -/

end Compiler
end Formalization

#check @Formalization.Compiler.linkM_n11d_nd
#print axioms Formalization.Compiler.linkM_n11d_nd
