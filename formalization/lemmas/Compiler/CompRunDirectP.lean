import lemmas.Compiler.CompRunDirectC

/-!
# The direct call of the case `%2` of `+run`: the parts and the result

README Gaps 19.  The call `crDCall` under `mono` `|` (`comp_run_n2_call`)
took the runs of `p` and `q` as hypotheses (`hpq`).  Here they come from
`PartL` of `p` and `q`, as for the dropped call (`comp_run_n2_drop`):

* `km_crdBlockM`: the blocks of step `7` keep the counters' order, `drop`
  and the tags (`emit`, `+simple-next`, `+kerf`).
* `linv_need`: the goal `[%next (lazy-from-need sub-ned) _]` of `p` meets
  `LInv` when the registers of `sub-ned` are distinct and below the counter
  (`needOrdAllocRegs_spec`).
* `crd_hpq`: `hpq` from `PartL` (`q` through `ginv_bunt_j`, `p` through
  `tail_pgoal`, `CopyH` through `tail_copyH`).
* `res_n2_call`: what the call returns meets `GRes` (`tail_res`).
* `comp_run_n2_callM`: the call as `CompRunAtM` (every `x` with `NoSoft`
  and `CallNoun`), on every goal with `GInv`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- **The blocks of step `7`** keep the counters' order, `drop` and the tags. -/
theorem km_crdBlockM (b : Bell) (subV : List Nat) (goal : CGoalL CSet) :
    KM (crdBlockM b subV goal : CM (TreapMap mugF) Nat) := by
  cases goal with
  | done => exact KM.emit' _
  | next laz th =>
    exact KM.bind' (km_simpleNextL _) fun nex => KM.bind' (km_kerf nex) fun r => by
      obtain ⟨out, pro⟩ := r; exact KM.emit' _
  | pick z o =>
    exact KM.bind' (km_simpleNextL _) fun nex => KM.bind' (km_kerf nex) fun r => by
      obtain ⟨out, pro⟩ := r; exact KM.emit' _

/-- **The goal of a need with fresh registers**: `[[ned ~] ~ ~]` meets `LInv`
when the registers of `ned` are distinct and below the counter. -/
theorem linv_need {kr kb : Nat} {ned : Need} (hn : NB kr ned) (hd : Distinct ned) :
    LInv kr kb (Lazy.ofSure (⟨ned, HoonSet.empty⟩ : Sure CSet)) :=
  ⟨⟨⟨fun y hy => absurd hy (HoonSet.mem_empty y), hn⟩, trivial, trivial⟩,
    by rw [lregs_ofSure]; exact (distinct_iff_nodup _).1 hd, lkeys_ofSure _, by simp [llabs_ofSure]⟩

/-- The goals of the call's two runs, at the state after the blocks: `q`'s
`[%next *need-lazy ~ call-block]` meets `GInv`, `p`'s need
`(lazy-from-need sub-ned)` meets `LInv`, and the counters moved up. -/
theorem crd_goals {nb : NeedOrd} {b : Bell} {goal : CGoalL CSet} {g g1 g2 : Gen (TreapMap mugF)} {subNed : Need}
    {cb : Nat} (hinv : GInv g goal) (e : needOrdAllocRegs nb g = some (subNed, g1))
    (eb : crdBlockM b (flattenNeed subNed) goal g1 = some (cb, g2)) :
    GInv g2 (CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 cb)) ∧
      LInv g2.re g2.bo (Lazy.ofSure (⟨subNed, HoonSet.empty⟩ : Sure CSet)) ∧
      g.re ≤ g2.re ∧ g.bo ≤ g2.bo ∧ ∀ r, NMem subNed r → g.re ≤ r := by
  obtain ⟨⟨k, hk⟩, hre, hdist, hmem⟩ := needOrdAllocRegs_spec nb g g1 subNed e
  have hd0 : g.drop = false := ginv_drop hinv
  subst hk
  obtain ⟨l2, b2, d2⟩ := km_drop (km_crdBlockM _ _ _) eb hd0
  refine ⟨ginv_bunt_j d2 (jmpIn_jmp0 _ _), linv_need (fun r hr => ?_) hdist, by simp at l2 hre ⊢; omega,
    by simpa using b2, fun r hr => (hmem r hr).1⟩
  have := (hmem r hr).2
  simp at l2 this
  omega

end Compiler
end Formalization
