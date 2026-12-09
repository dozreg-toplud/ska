import lemmas.Compiler.CompRunSt
import lemmas.Compiler.CompRunTNCons
import lemmas.Compiler.CompRunTNTen

/-! # The results of the cons case and `%10` of `+run` on any run state `M : RunSt` (tracks K23, K24)

Neither case reads `soft.gen`: each threads the rest to the runs of its parts.  So each is stated
ONCE on `M : RunSt` (`CompRunSt.lean`), for sub-runs that may change the state (at `MS`: the soft
map), against the model text with every `CM` step under `M.lift`.

* `ResM`: what a part returns (`PartM`, a part as a run function, is in `CompRunStTen.lean`);
* `res_consTailM`, `res_consNextM`, **`res_consM`**: the result `GRes` (the proof of `res_consRNG`);
* **`res_tenM`**: the result of `%10` at an axis not `0`; its model tail IS `consTailM` (with `q`,
  `v` for `p`, `q` and `+into`'s `rec`, `don` for `hed`, `tel`), so the result of the tail is proved
  once.

The links of both cases (`consTailM`, `linkM_consTail`, `consNextM`, `linkM_consNext`, `consPickM`,
`linkM_consPick`, `consM`, `consM_done`, `linkM_cons`, `tenM`, `linkM_tenTail`, `linkM_ten`) are in
`CompRunStTen.lean` since track M15, under the first copies of the cases, so that every copy is an
instance.

Instances: `runLCS2` at `MS` (`runLCS2_cons`, `runLCS2_n10`, the class `comp_run_softChain2`),
`runLCM` at `mono` `|` at the run state `MQ Q` (`CompRunSoftQ.lean`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The result of the cons case on `M` -/

theorem RunSt.bind_some {M : RunSt} {α β : Type} {m : M.M α} {f : α → M.M β} {s : M.σ} {r : β × M.σ}
    (h : (m >>= f) s = some r) : ∃ a s', m s = some (a, s') ∧ f a s' = some r := by
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s', h1, h2⟩

/-- A lifted step that succeeds, on the `Gen`s of its two states. -/
theorem RunSt.lift_some {M : RunSt} {α : Type} {n : CM (TreapMap mugF) α} {s s' : M.σ} {a : α}
    (h : M.lift n s = some (a, s')) : n (M.g s) = some (a, M.g s') := by
  rw [RunSt.lift_apply] at h
  obtain ⟨⟨a', g⟩, e2, e3⟩ := Option.map_eq_some_iff.1 h
  cases e3
  rw [M.g_up]
  exact e2

/-- What the run function of a part returns from a goal with the invariant (`PartM.res`). -/
def ResM (M : RunSt) (r : CGoalL CSet → List Nat → M.M (NextL CSet)) (region : List Nat) : Prop :=
  ∀ goal s nex s', GInv (M.g s) goal → r goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex

/-- **The result of the tail** (`consTailM`, shared by cons and `%10`): from needs `hed`, `tel`
with the invariant and no register twice, a goal with the invariant whose registers are theirs or
fresh. -/
theorem res_consTailM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {p q : Nomm} {region : List Nat} (hP : ResM M rp region) (hQ : ResM M rq region) {hed tel : Lazy CSet} {o : Nat}
    {s s' : M.σ} {nex : NextL CSet} (ih : LInv (M.g s).re (M.g s).bo hed) (it : LInv (M.g s).re (M.g s).bo tel)
    (hd : (M.g s).drop = false) (nd : (lregs hed ++ lregs tel).Nodup)
    (h : consTailM M cd rp rq p q region hed tel o s = some (nex, s')) :
    (M.g s).re ≤ (M.g s').re ∧ (M.g s).bo ≤ (M.g s').bo ∧ GInv (M.g s') nex.goal ∧
      ∀ x ∈ lregs nex.laz, x ∈ lregs hed ++ lregs tel ∨ (M.g s).re ≤ x := by
  simp only [consTailM] at h
  obtain ⟨nexh, s2, e2, h⟩ := RunSt.bind_some h
  obtain ⟨n2, s3, e3, h⟩ := RunSt.bind_some h
  obtain ⟨n2', s4, e4, h⟩ := RunSt.bind_some h
  obtain ⟨n1, s5, e5, e6⟩ := RunSt.bind_some h
  replace e2 := RunSt.lift_some e2
  replace e4 := RunSt.lift_some e4
  replace e6 := RunSt.lift_some e6
  obtain ⟨r2, b2, d2, i2, j2, rg2⟩ := pastL_inv ih (jmpIn_jmp0 _ _) e2
  have hq : GInv (M.g s2) (CGoalL.next tel nexh.th) := ⟨linv_mono it (by omega) b2, d2.trans hd, j2⟩
  have R2 := hQ _ _ _ _ hq e3
  have R1 := hP _ _ _ _ (tail_pgoal hq i2 R2 e4).1 e5
  obtain ⟨l, b, i, sr⟩ := tail_res hq i2 (by rw [rg2]; exact nd) R2 e4 R1 e6
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sr x hx with e | e
  · rw [rg2] at e
    exact Or.inl e
  · exact Or.inr (by omega)

/-- The result of the `%next` branch of the cons case on `M`. -/
theorem res_consNextM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {p q : Nomm} {region : List Nat} (hP : ResM M rp region) (hQ : ResM M rq region) {laz : Lazy CSet} {th : Jmp}
    {s s' : M.σ} {nex : NextL CSet} (hi : GInv (M.g s) (CGoalL.next laz th))
    (h : consNextM M cd rp rq p q region laz th s = some (nex, s')) :
    GRes (M.g s) (CGoalL.next laz th) (M.g s') nex := by
  simp only [consNextM] at h
  obtain ⟨⟨hed, tel, o⟩, s1, e1, h⟩ := RunSt.bind_some h
  replace e1 := RunSt.lift_some e1
  obtain ⟨l1, b1, d1, ih, it, nd, src⟩ := splitL_inv hi e1
  obtain ⟨l, b, i, sr⟩ := res_consTailM hP hQ ih it d1 nd h
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sr x hx with e | e
  · rcases src x e with e' | e'
    · exact Or.inr e'
    · exact Or.inl e'
  · exact Or.inl (by omega)

/-- **The result of the cons case on `M`** (the proof of `res_consRNG`): from the results of the
parts, `GRes` on every goal with the invariant. -/
theorem res_consM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {p q : Nomm} {region : List Nat} (hP : ResM M rp region) (hQ : ResM M rq region) :
    ResM M (consM M cd rp rq p q) region := by
  intro goal s nex s' hi h
  cases goal with
  | next laz th => exact res_consNextM hP hQ hi h
  | pick z o =>
    simp only [consM, consPickM] at h
    obtain ⟨o', s2, e2, h⟩ := RunSt.bind_some h
    obtain ⟨n2, s3, e3, h⟩ := RunSt.bind_some h
    obtain ⟨n2', s4, e4, h⟩ := RunSt.bind_some h
    obtain ⟨n1, s5, e5, e6⟩ := RunSt.bind_some h
    replace e2 := RunSt.lift_some e2
    replace e4 := RunSt.lift_some e4
    replace e6 := RunSt.lift_some e6
    obtain ⟨l2, b2, d2⟩ := km_drop (KM.emit' _) e2 hi.1
    have hq : GInv (M.g s2) (CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 o')) := ginv_bunt_j d2 (jmpIn_jmp0 _ _)
    have R2 := hQ _ _ _ _ hq e3
    have R1 := hP _ _ _ _ (tail_pgoal hq (linv_bunt _ _) R2 e4).1 e5
    obtain ⟨l, b, i, sr⟩ := tail_res hq (linv_bunt _ _) (by simp [lregs_bunt]) R2 e4 R1 e6
    refine ⟨by omega, by omega, i, fun x hx => Or.inl ?_⟩
    rcases sr x hx with e | e
    · simp [lregs_bunt] at e
    · omega
  | done =>
    rw [consM_done] at h
    have R := res_consNextM hP hQ (s := M.up s (cfEmitG ⟨[], [], Termin.don (M.g s).re⟩ { M.g s with re := (M.g s).re + 1 }))
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; simp) (by rw [cf_emitG_drop]; exact hi)) h
    rw [M.g_up] at R
    refine gres_pre R (by rw [cf_emitG_re]; simp) (by rw [cf_emitG_bo]; simp) (fun x hx => Or.inl ?_)
    simp [gregs, lregs_ofSure, lazyReg, flattenNeed] at hx
    omega

/-- **The result of `%10` on `M`** (the proof of `res_n10RNG`). -/
theorem res_tenM {M : RunSt} {cd : Bell → Option Bool} {rv rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {a : Nat} {v q : Nomm} {region : List Nat} (ha : a ≠ 0) (hV : ResM M rv region) (hQ : ResM M rq region) :
    ResM M (tenM M cd rv rq a v q) region := by
  intro goal s nex s' hi h
  simp only [tenM] at h
  obtain ⟨nx, s1, e1, h⟩ := RunSt.bind_some h
  obtain ⟨⟨don, rec, o⟩, s2, e2, h⟩ := RunSt.bind_some h
  replace e1 := RunSt.lift_some e1
  replace e2 := RunSt.lift_some e2
  obtain ⟨sl, sb, si, ss⟩ := simpleNextL_res hi e1
  obtain ⟨l2, b2, d2, id, ir, nd, src⟩ := intoL_inv ha si e2
  have nd' : (lregs rec ++ lregs don).Nodup := by
    rw [List.nodup_append]
    obtain ⟨a1, a2, a3⟩ := List.nodup_append.1 nd
    exact ⟨a2, a1, fun x hx y hy e => a3 y hy x hx e.symm⟩
  obtain ⟨l, b, i, sr⟩ := res_consTailM hQ hV ir id d2 nd' h
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sr x hx with e | e
  · have e' : x ∈ lregs don ++ lregs rec := by
      rcases List.mem_append.1 e with e | e
      · exact List.mem_append_right _ e
      · exact List.mem_append_left _ e
    rcases src x e' with e'' | e''
    · rcases ss x e'' with f | f
      · exact Or.inl f
      · exact Or.inr f
    · exact Or.inl (by omega)
  · exact Or.inl (by omega)

end Compiler
end Formalization
