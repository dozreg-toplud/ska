import lemmas.Compiler.CompRunHintKR
import lemmas.Compiler.CompRunStCons

/-!
# The kept hints of `+run` as parts (README Gaps 25)

* `cd_steps`: the goals of `q` and of the clue `h` in the kept dynamic case
  meet `GInv`, and the `+copy` meets `CopyH`, from a goal with `GInv` and
  what `q` and `h` return (`GRes`); on any run state `M : RunSt` (track K30).
* `cdRest_of`, `res_cdFrom` (track K30): the link premise `CdRest` and the result `GRes` of the
  case from parts on `M`; `partH_n11d_kept` is their instance at `MT`, the kept clause of the soft
  class (`comp_run_softChain2`) their instance at `MS`.
* **`partH_n11d_kept`**: the threaded parts (`PartRTR .. runLCHR`, any `Y` with `YOk`, K12) of `q`
  and `h`, `SoundAt` of `q` and `+past` over the hint give that of `[11 [tag h] q]` with `tag`
  `hint-dynamic` (`PartH` by `partH_iff` at `Y = (· = ·)`).
* `ck_steps` (on any run state too, track K31), **`partH_n11s_kept`**: the same for the kept static tag.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ctx : Noun} {mo : Bool}

theorem cdG4_re (tag : Nat) (body : Noun) (th : Jmp) (g2 : Gen (TreapMap mugF)) :
    (cdG4 tag body th g2).re = g2.re + 1 := by simp [cdG4, cf_emitG_re]
theorem cdG4_bo (tag : Nat) (body : Noun) (th : Jmp) (g2 : Gen (TreapMap mugF)) :
    (cdG4 tag body th g2).bo = g2.bo + 1 := by simp [cdG4, cf_emitG_bo]
theorem cdG4_drop (tag : Nat) (body : Noun) (th : Jmp) (g2 : Gen (TreapMap mugF)) :
    (cdG4 tag body th g2).drop = g2.drop := by simp [cdG4, cf_emitG_drop]

/-- **The steps of the kept dynamic case** from a goal with `GInv`, on any run state `M`
(track K30; `MT` is the shape `CompRunAtXT`, `MS` the soft shape).  The two inner states are given
by their `Gen` (`M.g t4 = ..`, `M.g t7 = ..`), so the same lemma serves the link (states
`M.up s ..`, `cdRest_of`) and the result (states of lifted steps, `res_cdFrom`). -/
theorem cd_steps {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {tag : Nat} {h q : Nomm} {body : Noun} {region : List Nat}
    (Qr : ResM M (R q) region) (Hr : ResM M (R h) region) {goal : CGoalL CSet}
    {g g1 g2 : Gen (TreapMap mugF)} {nex0 nex1 : NextL CSet} (hi : GInv g goal)
    (e0 : simpleNextL goal g = some (nex0, g1)) (e1 : pastIfL snd nex0 q region g1 = some (nex1, g2)) :
    ∀ t4, M.g t4 = cdG4 tag body nex1.th g2 →
    GInv (M.g t4) (CGoalL.next nex1.laz (jmp0 g2.bo)) ∧
    ∀ n1 t5 n2 g6, R q (CGoalL.next nex1.laz (jmp0 g2.bo)) region t4 = some (n1, t5) →
      lazyBound n1 region (M.g t5) = some (n2, g6) →
      ∀ t7, M.g t7 = cfEmitG (cdProl tag g2.re body n2.th) g6 →
      GInv (M.g t7) (cdGoal g2.re g6.bo) ∧
      ∀ n3 t8, R h (cdGoal g2.re g6.bo) region t7 = some (n3, t8) →
        CopyH (M.g t8).re n3.laz n2.laz ∧ LInv (M.g t8).re (M.g t8).bo n3.laz ∧
        LInv (M.g t8).re (M.g t8).bo n2.laz ∧
        (lregs n3.laz ++ lregs n2.laz).Nodup ∧ (M.g t8).drop = false ∧ g.re ≤ (M.g t8).re ∧ g.bo ≤ (M.g t8).bo ∧
        ∀ r ∈ lregs n3.laz ++ lregs n2.laz, g.re ≤ r ∨ r ∈ gregs goal := by
  intro t4 ht4
  obtain ⟨l0, b0, ⟨i0, d0, j0⟩, s0⟩ := simpleNextL_res hi e0
  obtain ⟨r1, b1, d1, i1, j1, m1⟩ := pastIfL_inv i0 j0 e1
  have rr := cdG4_re tag body nex1.th g2
  have bb := cdG4_bo tag body nex1.th g2
  have dd := cdG4_drop tag body nex1.th g2
  have iq : GInv (M.g t4) (CGoalL.next nex1.laz (jmp0 g2.bo)) := by
    rw [ht4]
    exact ⟨linv_mono i1 (by omega) (by omega), by rw [dd, d1, d0], jmpIn_jmp0 _ _⟩
  refine ⟨iq, fun n1 t5 n2 g6 e3 e4 t7 ht7 => ?_⟩
  obtain ⟨l3, b3, i3, s3⟩ := Qr _ _ _ _ iq e3
  rw [ht4] at l3 b3 s3
  generalize M.g t5 = g5 at l3 b3 i3 s3 e4
  obtain ⟨rfl, r4, b4, d4⟩ := lazyBound_eq e4
  obtain ⟨i3l, d3, -⟩ := i3
  obtain ⟨L4, M4⟩ := linv_bound i3l
  have ih : GInv (M.g t7) (cdGoal g2.re g6.bo) := by
    rw [ht7]
    exact ginv_reg _ (by rw [cf_emitG_re]; omega) (by rw [cf_emitG_drop, d4, d3])
  refine ⟨ih, fun n3 t8 e5 => ?_⟩
  obtain ⟨l5, b5, ⟨i5, d5, -⟩, s5⟩ := Hr _ _ _ _ ih e5
  rw [ht7] at l5 b5 s5
  generalize M.g t8 = g8 at l5 b5 i5 d5 s5 ⊢
  rw [cf_emitG_re] at l5
  rw [cf_emitG_bo] at b5
  simp only at M4 L4 ⊢
  have hn2 : ∀ r ∈ lregs n1.laz, r < g5.re := lnb_regs i3l.1
  have hn2' : ∀ r ∈ lregs n1.laz, g2.re + 1 ≤ r ∨ r < g2.re := fun r hr => by
    rcases s3 r hr with e | e
    · left; rw [rr] at e; exact e
    · right; simp only [gregs] at e; exact lnb_regs i1.1 r e
  have hn3 : ∀ r ∈ lregs n3.laz, g6.re ≤ r ∨ r = g2.re := fun r hr => by
    rcases s5 r hr with e | e
    · left; rw [cf_emitG_re] at e; exact e
    · right; simpa [gregs, cdGoal, lregs_reg] using e
  have apart : ∀ r ∈ lregs n3.laz, r ∉ lregs n1.laz := fun r h3 h2 => by
    have := hn2 r h2
    rcases hn3 r h3 with e | e
    · omega
    · subst e; rcases hn2' _ h2 with e' | e' <;> omega
  refine ⟨copyH_of_regs (lnb_regs i5.1) (fun r hr => by rw [M4] at hr; have := hn2 r hr; omega)
      (fun r hr hr' => apart r hr (M4 ▸ hr')), i5, linv_mono L4 (by omega) (by omega),
    ?_, d5, by omega, by omega, fun r hr => ?_⟩
  · rw [List.nodup_append, M4]
    exact ⟨i5.2.1, M4 ▸ L4.2.1, fun a ha b hb e => apart a ha (e ▸ hb)⟩
  · rcases List.mem_append.1 hr with hr | hr
    · rcases hn3 r hr with e | e
      · left; omega
      · left; omega
    · rw [M4] at hr
      rcases hn2' r hr with e | e
      · left; omega
      · rcases s3 r hr with e' | e'
        · left; omega
        · simp only [gregs] at e'
          rcases s0 r ((m1 r).1 e') with e'' | e''
          · left; exact e''
          · right; exact e''

/-- **What the part from the run of `q` takes, from parts on `M`** (track K30): the links of `q`
and of the clue `h` on every goal with the invariant and what they return give `CdRest` at the
state after `+past-if`, `+re` and the epilogue (`cd_steps`).  At `MT` it is the link half of
`partH_n11d_kept`, at `MS` that of the soft class (`comp_run_softChain2`). -/
theorem cdRest_of {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {snd : Nomm → NeedOrd → Bool}
    {tag : Nat} {h q : Nomm} {body : Noun} {region : List Nat}
    (Ql : ∀ goal s, GInv (M.g s) goal → LinkM M R ctx X Y q goal region s) (Qr : ResM M (R q) region)
    (Hl : ∀ goal s, GInv (M.g s) goal → LinkM M R ctx X Y h goal region s) (Hr : ResM M (R h) region)
    {goal : CGoalL CSet} {s : M.σ} {g1 g2 : Gen (TreapMap mugF)} {nex0 nex1 : NextL CSet} (hi : GInv (M.g s) goal)
    (e0 : simpleNextL goal (M.g s) = some (nex0, g1)) (e1 : pastIfL snd nex0 q region g1 = some (nex1, g2)) :
    CdRest M R ctx X Y q h tag body region nex1.laz g2.re g2.bo (M.up s (cdG4 tag body nex1.th g2)) := by
  obtain ⟨iq, K⟩ := cd_steps (tag := tag) (body := body) Qr Hr hi e0 e1 _ (M.g_up _ _)
  exact ⟨Ql _ _ iq, fun n1 t5 n2 g6 e3 e4 => Hl _ _ (K n1 t5 n2 g6 e3 e4 _ (M.g_up _ _)).1,
    fun n1 t5 n2 g6 n3 t8 e3 e4 e5 => ((K n1 t5 n2 g6 e3 e4 _ (M.g_up _ _)).2 n3 t8 e5).1⟩

/-- **What the kept dynamic case returns, on any run state** (track K30; it was the result half of
`partH_n11d_kept`, on `CM`): the text of the case (`+simple-next`, then `cdFrom`) over run functions
`R q`, `R h` that return `GRes` returns `GRes` on every goal with the invariant. -/
theorem res_cdFrom {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {tag : Nat} {h q : Nomm} {body : Noun} {region : List Nat}
    (Qr : ResM M (R q) region) (Hr : ResM M (R h) region) :
    ResM M (fun goal region => M.lift (simpleNextL goal) >>= cdFrom M R snd q h tag body region) region := by
  intro goal s nex s' hi he
  obtain ⟨nex0, t1, e0, he⟩ := RunSt.bind_some he
  replace e0 := RunSt.lift_some e0
  simp only [cdFrom] at he
  obtain ⟨nex1, t2, e1, he⟩ := RunSt.bind_some he
  replace e1 := RunSt.lift_some e1
  obtain ⟨toke, t3, e2, he⟩ := RunSt.bind_some he
  replace e2 := RunSt.lift_some e2
  rw [re_apply] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, e2⟩ := e2
  obtain ⟨epil, t4, e3, he⟩ := RunSt.bind_some he
  replace e3 := RunSt.lift_some e3
  rw [cf_emit_g] at e3
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, e3⟩ := e3
  simp only [cdTail4] at he
  obtain ⟨n1, t5, e4, he⟩ := RunSt.bind_some he
  obtain ⟨n2, t6, e5, he⟩ := RunSt.bind_some he
  replace e5 := RunSt.lift_some e5
  obtain ⟨prol, t7, e6, he⟩ := RunSt.bind_some he
  replace e6 := RunSt.lift_some e6
  rw [cf_emit_g] at e6
  simp only [Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨rfl, e6⟩ := e6
  simp only [cdTail7] at he
  obtain ⟨n3, t8, e7, e8⟩ := RunSt.bind_some he
  replace e8 := RunSt.lift_some e8
  have hb3 : (M.g t3).bo = (M.g t2).bo := by rw [← e2]
  rw [hb3] at e4
  obtain ⟨-, K⟩ := cd_steps (tag := tag) (body := body) Qr Hr hi e0 e1 t4 (by rw [← e3, ← e2])
  obtain ⟨-, K2⟩ := K n1 t5 n2 (M.g t6) e4 e5 t7 e6.symm
  obtain ⟨-, i3, i2, nd, d8, l8, b8, rg⟩ := K2 n3 t8 e7
  obtain ⟨l, b, gi, rs⟩ := copyL_inv i3 i2 nd d8 e8
  exact ⟨by omega, by omega, gi, fun r hr => by
    rcases rs r hr with e | e
    · exact rg r e
    · left; omega⟩

/-- **The kept dynamic tag as a part**: `PartH` of `q` and of the clue `h`,
`SoundAt` of `q` and `+past` over the hint give `PartH` of `[11 [tag h] q]`
(`tag` `hint-dynamic`: `%spot`, `%slog`, `%hunk`, ...). -/
theorem partH_n11d_kept (h7 : slot? 7 ctx = some compK) {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {msup : Option Nomm} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOk X Y)
    {tag : Nat} (hdy : hintDynamic tag = true)
    {h q : Nomm} (body : Noun) {region : List Nat} (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup))
    (H : PartRTR env msup ctx X Y h region (runLCHR env snd mo msup)) (hs : SoundAt ctx snd q)
    (hpa : PastAt ctx env.cod (Nomm.n11d tag h q body)) :
    PartRTR env msup ctx X Y (Nomm.n11d tag h q body) region (runLCHR env snd mo msup) := by
  have Qr : ResM MT (runLCHR env snd mo msup q) region := fun goal g nex g' hi e => Q.res goal g g' nex hi e
  have Hr : ResM MT (runLCHR env snd mo msup h) region := fun goal g nex g' hi e => H.res goal g g' nex hi e
  refine ⟨fun goal g hi => ?_, fun goal g g' nex hi he => ?_, hpa⟩
  · exact comp_run_n11d_kept MT h7 snd (yOkM_T hYk) hdy h q body goal region g
      (by rw [runLCHR_n11d_kept env snd msup hdy]) hs
      (fun nex0 g1 nex1 g2 e0 e1 => cdRest_of (M := MT) Q.link Qr H.link Hr hi e0 e1)
  · rw [runLCHR_n11d_kept env snd msup hdy] at he
    exact res_cdFrom Qr Hr goal g nex g' hi he

/-- **The steps of the kept static case** from a goal with `GInv`, on any run state `M` (track K31,
as `cd_steps`: the inner state is given by its `Gen`). -/
theorem ck_steps {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {tag : Nat} {q : Nomm} {body : Noun} {region : List Nat}
    (Qr : ResM M (R q) region) {goal : CGoalL CSet}
    {g g1 g2 : Gen (TreapMap mugF)} {nex0 nex1 : NextL CSet} (hi : GInv g goal)
    (e0 : simpleNextL goal g = some (nex0, g1)) (e1 : pastIfL snd nex0 q region g1 = some (nex1, g2)) :
    ∀ t3, M.g t3 = cfEmitG (ckEpil tag body nex1.th) g2 →
    GInv (M.g t3) (CGoalL.next nex1.laz (jmp0 g2.bo)) ∧
    ∀ n1 t4 n2 g5, R q (CGoalL.next nex1.laz (jmp0 g2.bo)) region t3 = some (n1, t4) →
      lazyBound n1 region (M.g t4) = some (n2, g5) →
      GRes g goal (cfEmitG ⟨[], [Pole.hsp tag body], Termin.hop n2.th⟩ g5) ⟨n2.laz, jmp0 g5.bo⟩ := by
  intro t3 ht3
  obtain ⟨l0, b0, ⟨i0, d0, j0⟩, s0⟩ := simpleNextL_res hi e0
  obtain ⟨r1, b1, d1, i1, j1, m1⟩ := pastIfL_inv i0 j0 e1
  have iq : GInv (M.g t3) (CGoalL.next nex1.laz (jmp0 g2.bo)) := by
    rw [ht3]
    exact ⟨linv_mono i1 (by rw [cf_emitG_re]; exact Nat.le_refl _) (by rw [cf_emitG_bo]; omega), by rw [cf_emitG_drop, d1, d0], jmpIn_jmp0 _ _⟩
  refine ⟨iq, fun n1 t4 n2 g5 e3 e4 => ?_⟩
  obtain ⟨l3, b3, i3, s3⟩ := Qr _ _ _ _ iq e3
  rw [ht3] at l3 b3 s3
  generalize M.g t4 = g4 at l3 b3 i3 s3 e4
  obtain ⟨rfl, r4, b4, d4⟩ := lazyBound_eq e4
  obtain ⟨i3l, d3, -⟩ := i3
  obtain ⟨L4, M4⟩ := linv_bound i3l
  rw [cf_emitG_re] at l3
  rw [cf_emitG_bo] at b3
  refine ⟨by rw [cf_emitG_re]; omega, by rw [cf_emitG_bo]; omega,
    ⟨linv_mono L4 (by rw [cf_emitG_re]; omega) (by rw [cf_emitG_bo]; omega), by rw [cf_emitG_drop, d4, d3],
      jmpIn_jmp0 _ _⟩, fun r hr => ?_⟩
  simp only at hr
  rw [M4] at hr
  rcases s3 r hr with e | e
  · left; rw [cf_emitG_re] at e; omega
  · simp only [gregs] at e
    rcases s0 r ((m1 r).1 e) with e' | e'
    · left; exact e'
    · right; exact e'

/-- **What the kept static case returns, on any run state** (track K51, as `res_cdFrom`): from the
result of `q`, by `ck_steps`. -/
theorem res_ckFrom {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {tag : Nat} {q : Nomm} {body : Noun} {region : List Nat} (Qr : ResM M (R q) region) :
    ResM M (fun goal region => M.lift (simpleNextL goal) >>= ckFrom M R snd q tag body region) region := by
  intro goal s nex s' hi he
  obtain ⟨nex0, t1, e0, he⟩ := RunSt.bind_some he
  replace e0 := RunSt.lift_some e0
  simp only [ckFrom] at he
  obtain ⟨nex1, t2, e1, he⟩ := RunSt.bind_some he
  replace e1 := RunSt.lift_some e1
  obtain ⟨epil, t3, e3, he⟩ := RunSt.bind_some he
  replace e3 := RunSt.lift_some e3
  rw [cf_emit_g] at e3
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, e3⟩ := e3
  simp only [ckTail] at he
  obtain ⟨n1, t4, e4, he⟩ := RunSt.bind_some he
  obtain ⟨n2, t5, e5, he⟩ := RunSt.bind_some he
  replace e5 := RunSt.lift_some e5
  obtain ⟨prol, t6, e6, he⟩ := RunSt.bind_some he
  replace e6 := RunSt.lift_some e6
  rw [cf_emit_g] at e6
  simp only [Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨rfl, e6⟩ := e6
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [← e6]
  exact (ck_steps (M := M) (snd := snd) (tag := tag) (body := body) Qr hi e0 e1 t3 e3.symm).2 n1 t4 n2 (M.g t5) e4 e5

/-- **The kept static tag as a threaded part** (`%bout`, `%xray`; any reflexive `Y`, K12: `PartH` by
`partH_iff` at `Y = (· = ·)`). -/
theorem partH_n11s_kept (h7 : slot? 7 ctx = some compK) {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {msup : Option Nomm} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x)
    {tag : Nat} (hst : hintStatic tag = true)
    {q : Nomm} (body : Noun) {region : List Nat} (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup))
    (hs : SoundAt ctx snd q) (hpa : PastAt ctx env.cod (Nomm.n11s tag q body)) :
    PartRTR env msup ctx X Y (Nomm.n11s tag q body) region (runLCHR env snd mo msup) := by
  have Qr : ResM MT (runLCHR env snd mo msup q) region := fun goal g nex g' hi e => Q.res goal g g' nex hi e
  refine ⟨fun goal g hi => ?_, fun goal g g' nex hi he => ?_, hpa⟩
  · exact comp_run_n11s_kept MT h7 snd hYr hst q body goal region g
      (by rw [runLCHR_n11s_kept env snd mo msup hst]) hs (fun nex0 g1 nex1 g2 e0 e1 =>
      Q.link _ _ (ck_steps (M := MT) (tag := tag) (body := body) Qr hi e0 e1 _ rfl).1)
  · rw [runLCHR_n11s_kept env snd mo msup hst] at he
    exact res_ckFrom Qr goal g nex g' hi he

end Compiler
end Formalization
