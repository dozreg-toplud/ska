import lemmas.Compiler.CompRunSixS

/-!
# What the case `%6` returns under `%done` and `%pick`

`six_tail_res`: the tail of phase S (`sixTail`) keeps `GInv` and makes its
need of the registers of `nex-cond`, of `lazy`, and fresh ones (the register
of `+kern` when `+lazy-shut` fires).  `lyn_linv`: the fork of the two `%hop`
blocks meets `LInv`.  (What a run of `%6` under `%done` or `%pick` returns,
`res_n6_dp`, is in `CompRunSixInst.lean` since track M23: the instance of
`res_sixM`, which uses these two lemmas.)
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- **The tail of phase S keeps the invariant.** -/
theorem six_tail_res {g g' : Gen (TreapMap mugF)} {nexCond : NextL CSet} {lazy : Lazy CSet} {nex : NextL CSet}
    (hc : LInv g.re g.bo nexCond.laz) (hl : LInv g.re g.bo lazy) (ap : (lregs nexCond.laz ++ lregs lazy).Nodup)
    (hd : g.drop = false) (h : sixTail nexCond lazy g = some (nex, g')) :
    g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ GInv g' nex.goal ∧
      ∀ y ∈ lregs nex.laz, y ∈ lregs nexCond.laz ++ lregs lazy ∨ g.re ≤ y := by
  unfold sixTail at h
  rw [Lazy.softLess_noSoft] at h
  cases eb : Lazy.lazyBig lazy
  · simp only [eb, Bool.not_false, if_true] at h
    exact copyL_inv hc hl ap hd h
  · simp only [eb, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨o, g1, e1, h⟩ := bind_some h
    rw [emit_apply] at e1
    simp only [Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨lz, g2, e2, h⟩ := bind_some h
    unfold lazyShut at e2
    rw [Lazy.softLess_noSoft, eb] at e2
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at e2
    obtain ⟨rk, g3, e3, e4⟩ := bind_some e2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    obtain ⟨er, lr⟩ := kern_reg e3
    obtain ⟨-, b3, -, d3⟩ := (up_kern (S := CSet) (Map := TreapMap mugF) _ _).up _ _ _ e3
    simp only [emitted_re] at er lr
    have hb1 : (g.emitted ⟨[], [], Termin.hop nexCond.th⟩).bo = g.bo + 1 := by
      rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩; cases drop <;> rfl
    have dr1 : (g.emitted ⟨[], [], Termin.hop nexCond.th⟩).drop = false := by rw [emitted_drop]; exact hd
    have hc3 : LInv g3.re g3.bo nexCond.laz := linv_mono hc (by omega) (by omega)
    have hr3 : LInv g3.re g3.bo (Lazy.ofSure (lazyReg rk : Sure CSet)) := linv_reg (by omega)
    have ap3 : (lregs nexCond.laz ++ lregs (Lazy.ofSure (lazyReg rk : Sure CSet))).Nodup := by
      rw [lregs_reg, List.nodup_append]
      refine ⟨(List.nodup_append.1 ap).1, by simp, fun y hy z hz => ?_⟩
      simp only [List.mem_singleton] at hz
      have := lnb_regs hc.1 y hy
      omega
    obtain ⟨l4, b4, gi4, s4⟩ := copyL_inv (first := ⟨nexCond.laz, jmp0 g.bo⟩) hc3 hr3 ap3 (d3.trans dr1) h
    refine ⟨by omega, by omega, gi4, fun y hy => ?_⟩
    rcases s4 y hy with e | e
    · rw [List.mem_append, lregs_reg, List.mem_singleton] at e
      rcases e with e | e
      · exact Or.inl (List.mem_append_left _ e)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- **The fork of the two `%hop` blocks meets `LInv`**: the two needs with
`LInv` at the counters, apart, their blocks below the label counter. -/
theorem lyn_linv {kr kb yes nuh : Nat} {l0 l1 : Lazy CSet} (h0 : LInv kr kb l0) (h1 : LInv kr kb l1)
    (ap : ∀ y ∈ lregs l0, y ∉ lregs l1) (hy : yes < kb) (hn : nuh < kb) :
    LInv kr kb (Lazy.mk Sure.bunt [((yes, l0), (nuh, l1))] []) := by
  refine ⟨⟨(linv_bunt kr kb).1.1, ⟨by rw [walkP_irrel]; exact h0.1, by rw [walkP_irrel]; exact h1.1, trivial⟩,
    trivial⟩, ?_, ⟨by simp, by simp, ⟨h0.2.2.1, h1.2.2.1, trivial⟩, trivial⟩, ?_⟩
  · simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil]
    exact List.nodup_append.2 ⟨h0.2.1, h1.2.1, fun a ha b hb e => ap a ha (e ▸ hb)⟩
  · intro o ho
    simp only [llabs, flabs, blabs, List.append_nil, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl | ho | ho
    · exact hy
    · exact hn
    · exact h0.2.2.2 o ho
    · exact h1.2.2.2 o ho

end Compiler
end Formalization
