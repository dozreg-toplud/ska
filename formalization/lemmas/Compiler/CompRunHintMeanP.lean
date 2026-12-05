import lemmas.Compiler.CompRunHintMeanNo
import lemmas.Compiler.CompRunHintKP

/-!
# The case `%mean` of `+run` on every goal, as a part (README Gaps 25)

* `runLCHR_mean_konst`: on a constant `n` (and `snd p [%none ~]`) the model
  at either `mono` is `+simple-next`, then `cmFrom`.
* **`comp_run_mean_no`**: the case on a constant, on every goal, at either `mono`, against any
  model `R` at any run state `M : RunSt` (K16: the soft shape is its instance at `MS`), from
  `SoundAt` of `p` and `q`, `snd p [%none ~]`, the code entry of `b`, and
  what the part from the run of `q` takes (`CmRest`).
* `cm_steps`: the goals of `q` and `p` meet `GInv` and the `+copy` meets
  `CopyH` (the proof of `cd_steps` with no `+re`, the trap's goal
  `[%next [[%none ~] ~] ~ prol]`).
* **`partH_mean_no`** (either `mono`), **`partH_mean`** (`mono` `&`): `PartH` of `p` and `q`, `SoundAt`
  of both, `snd p [%none ~]` on a constant, the code entry of `b` when `k`
  is `some`: `PartH` of `[%mean p b q body k]`, constant or not.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {ctx : Noun}

theorem cmGoal_bunt (prol : Nat) : cmGoal Need.none prol = CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 prol) := rfl

/-- On a constant the model at either `mono` is `+simple-next`, then `cmFrom`. -/
theorem runLCHR_mean_konst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mo : Bool) (msup : Option Nomm) {p q : Nomm}
    {b : Bell} {body : Noun} {k : Option Noun} {n : Noun} (hk : meanKonst env b k = some n)
    (hsp : snd p NeedOrd.none = true) (goal : CGoalL CSet) (region : List Nat) :
    (runLCHR env snd mo msup (Nomm.mean p b q body k) goal region : CM (TreapMap mugF) (NextL CSet)) =
      MT.lift (simpleNextL goal) >>= cmFrom MT (runLCHR env snd mo msup) snd p q (Pole.hcp n body) (Pole.hce n body) Need.none region := by
  simp only [runLCHR, hk, hsp, needOrdAllocRegs, Bool.not_true, Bool.false_eq_true, if_false, lift_T, pure_bind]
  refine congrArg (simpleNextL goal >>= ·) (funext fun nex => ?_)
  simp only [cmFrom, cmTail7, cmTail11, lift_T, cmEpil, cmProl, cmGoal]

/-- **The case `%mean` on a constant**, on every goal, at either `mono` (`hXm`: the flag `mono` of
the rest is a loobean; with a constant the test `&(mono ?=(~ konst))` is `|` at both), against any
model `R` that runs it as `runLCHR` does (`hR`), at any state of the model. -/
theorem comp_run_mean_no (M : RunSt) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} (snd : Nomm → NeedOrd → Bool)
    {X : GenRest → Noun → Noun → Prop} (hXm : ∀ {x mono sup}, X x mono sup → mono = A 0 ∨ mono = A 1)
    (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun) (n : Noun) (goal : CGoalL CSet) (region : List Nat)
    (g : M.σ) (hk : meanKonst env b k = some n) (hcd : CodePure cod env b)
    (hR : R (Nomm.mean p b q body k) goal region g
      = (M.lift (simpleNextL goal) >>= cmFrom M R snd p q (Pole.hcp n body) (Pole.hce n body) Need.none region) g)
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p) (hsp : snd p NeedOrd.none = true)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hC : ∀ nex4 g1 nex5 g2, simpleNextL goal (M.g g) = some (nex4, g1) → pastIfL snd nex4 q region g1 = some (nex5, g2) →
      CmRest M R ctx X Y p q (Pole.hcp n body) region Need.none nex5.laz g2.bo (M.up g (cfEmitG (cmEpil (Pole.hce n body) nex5.th) g2))) :
    LinkM M R ctx X Y (Nomm.mean p b q body k) goal region g := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  intro x mono sup hx hX
  rw [hR]
  obtain ⟨x', hy, hno⟩ := cm_no M h7 p q b body k n goal region x g hx mono sup hsq hs hsp hYk hC hX
  refine ⟨x', hy, ?_⟩
  rw [← hno]
  have hmk : nock (C mkBat (C (C b.toNoun (unitNoun id k)) (compCore (M.g g) x ctx))) mkBat = some (C (A 0) n) := by
    rw [comp_mean_konst hc hcode env b k (M.g g) x (fun _ => hcd), hk]; rfl
  simp only [Nomm.toNoun]
  rw [cr_disp_mean, cm_eq]
  have hD1 := mk_at
  simp only [crSubj, compCore] at hmk hno ⊢
  generalize comp.door = Dr at hmk hD1 hno ⊢
  unfold cmHead cmKonst cmTest
  rcases hXm hX with rfl | rfl <;> simp [nock_exec, hD1, mk_arm, hmk, Tag.mean]

/-- **The steps of the constant case** from a goal with `GInv`, on any run state `M` (track K31,
as `cd_steps`: the inner states are given by their `Gen`). -/
theorem cm_steps {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {p q : Nomm} {pop eop : Pole} {region : List Nat}
    (Qr : ResM M (R q) region) (Pr : ResM M (R p) region) {goal : CGoalL CSet}
    {g g1 g2 : Gen (TreapMap mugF)} {nex0 nex1 : NextL CSet} (hi : GInv g goal)
    (e0 : simpleNextL goal g = some (nex0, g1)) (e1 : pastIfL snd nex0 q region g1 = some (nex1, g2)) :
    ∀ t4, M.g t4 = cfEmitG (cmEpil eop nex1.th) g2 →
    GInv (M.g t4) (CGoalL.next nex1.laz (jmp0 g2.bo)) ∧
    ∀ n1 t5 n2 g6, R q (CGoalL.next nex1.laz (jmp0 g2.bo)) region t4 = some (n1, t5) →
      lazyBound n1 region (M.g t5) = some (n2, g6) →
      ∀ t7, M.g t7 = cfEmitG (cmProl pop n2.th) g6 →
      GInv (M.g t7) (cmGoal Need.none g6.bo) ∧
      ∀ n3 t8, R p (cmGoal Need.none g6.bo) region t7 = some (n3, t8) →
        CopyH (M.g t8).re n3.laz n2.laz ∧ LInv (M.g t8).re (M.g t8).bo n3.laz ∧
        LInv (M.g t8).re (M.g t8).bo n2.laz ∧
        (lregs n3.laz ++ lregs n2.laz).Nodup ∧ (M.g t8).drop = false ∧ g.re ≤ (M.g t8).re ∧ g.bo ≤ (M.g t8).bo ∧
        ∀ r ∈ lregs n3.laz ++ lregs n2.laz, g.re ≤ r ∨ r ∈ gregs goal := by
  intro t4 ht4
  obtain ⟨l0, b0, ⟨i0, d0, j0⟩, s0⟩ := simpleNextL_res hi e0
  obtain ⟨r1, b1, d1, i1, j1, m1⟩ := pastIfL_inv i0 j0 e1
  have rr : (cfEmitG (cmEpil eop nex1.th) g2).re = g2.re := cf_emitG_re _ _
  have bb : (cfEmitG (cmEpil eop nex1.th) g2).bo = g2.bo + 1 := cf_emitG_bo _ _
  have dd : (cfEmitG (cmEpil eop nex1.th) g2).drop = g2.drop := cf_emitG_drop _ _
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
  have ih : GInv (M.g t7) (cmGoal Need.none g6.bo) := by
    rw [ht7, cmGoal_bunt]
    exact ginv_bunt_j (by rw [cf_emitG_drop, d4, d3]) (jmpIn_jmp0 _ _)
  refine ⟨ih, fun n3 t8 e5 => ?_⟩
  obtain ⟨l5, b5, ⟨i5, d5, -⟩, s5⟩ := Pr _ _ _ _ ih e5
  rw [ht7] at l5 b5 s5
  generalize M.g t8 = g8 at l5 b5 i5 d5 s5 ⊢
  rw [cf_emitG_re] at l5
  rw [cf_emitG_bo] at b5
  simp only at M4 L4 ⊢
  have hn2 : ∀ r ∈ lregs n1.laz, r < g5.re := lnb_regs i3l.1
  have hn3 : ∀ r ∈ lregs n3.laz, g6.re ≤ r := fun r hr => by
    rcases s5 r hr with e | e
    · rw [cf_emitG_re] at e; exact e
    · rw [cmGoal_bunt] at e
      simp only [gregs, lregs_bunt] at e
      exact absurd e (List.not_mem_nil)
  have apart : ∀ r ∈ lregs n3.laz, r ∉ lregs n1.laz := fun r h3 h2 => by
    have := hn2 r h2
    have := hn3 r h3
    omega
  refine ⟨copyH_of_regs (lnb_regs i5.1) (fun r hr => by rw [M4] at hr; have := hn2 r hr; omega)
      (fun r hr hr' => apart r hr (M4 ▸ hr')), i5, linv_mono L4 (by omega) (by omega),
    ?_, d5, by omega, by omega, fun r hr => ?_⟩
  · rw [List.nodup_append, M4]
    exact ⟨i5.2.1, M4 ▸ L4.2.1, fun a ha b hb e => apart a ha (e ▸ hb)⟩
  · rcases List.mem_append.1 hr with hr | hr
    · have := hn3 r hr; left; omega
    · rw [M4] at hr
      rcases s3 r hr with e' | e'
      · left; rw [rr] at e'; omega
      · simp only [gregs] at e'
        rcases s0 r ((m1 r).1 e') with e'' | e''
        · left; exact e''
        · right; exact e''

/-! ## As a part -/

/-- **No constant, as a part**: through `partH_n11d_kept`. -/
theorem partH_mean_yes (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {msup : Option Nomm} {E : GenRest → Prop} {p q : Nomm}
    {Y : GenRest → GenRest → Prop} (hYk : YOk (XM E msup) Y)
    (b : Bell) (body : Noun) (k : Option Noun) {region : List Nat} (hk : meanKonst env b k = Option.none)
    (hcd : k.isSome = true → CodePure cod env b)
    (P : PartRTR env msup ctx (XM E msup) Y p region (runLCHR env snd true msup))
    (Q : PartRTR env msup ctx (XM E msup) Y q region (runLCHR env snd true msup))
    (hsq : SoundAt ctx snd q) (hcp : CallCode cod env p) (hcq : CallCode cod env q) :
    PartRTR env msup ctx (XM E msup) Y (Nomm.mean p b q body k) region (runLCHR env snd true msup) := by
  have hdy : hintDynamic Tag.mean = true := by decide
  have K := partH_n11d_kept h7 hYk hdy body Q P hsq (pastAt_code h7 hcode env ⟨hcp, hcq⟩)
  refine ⟨fun goal g hi => comp_run_mean_yes h7 hcode env snd msup p q b body k goal region g hk hcd (K.link goal g hi),
    fun goal g g' nex hi he => K.res goal g g' nex hi (by rwa [runLCHR_mean_none env snd msup hk] at he),
    pastAt_code h7 hcode env trivial⟩

/-- **A constant, as a part**, at either `mono` (`hXm`: the flag `mono` of the rest is a loobean). -/
theorem partH_mean_no (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {msup : Option Nomm}
    {X : GenRest → Noun → Noun → Prop} (hXm : ∀ {x mono sup}, X x mono sup → mono = A 0 ∨ mono = A 1) {p q : Nomm}
    (b : Bell) (body : Noun) (k : Option Noun) (n : Noun) {region : List Nat} (hk : meanKonst env b k = some n)
    (hcd : CodePure cod env b) {Y : GenRest → GenRest → Prop} (hYk : YOk X Y)
    (P : PartRTR env msup ctx X Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup))
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p) (hsp : snd p NeedOrd.none = true) :
    PartRTR env msup ctx X Y (Nomm.mean p b q body k) region (runLCHR env snd mo msup) := by
  have Qr : ResM MT (runLCHR env snd mo msup q) region := fun goal g nex g' hi e => Q.res goal g g' nex hi e
  have Pr : ResM MT (runLCHR env snd mo msup p) region := fun goal g nex g' hi e => P.res goal g g' nex hi e
  refine ⟨fun goal g hi => ?_, fun goal g g' nex hi he => ?_, pastAt_code h7 hcode env trivial⟩
  · refine comp_run_mean_no MT h7 hcode env snd hXm p q b body k n goal region g hk hcd
      (by rw [runLCHR_mean_konst env snd mo msup hk hsp]) hsq hs hsp (yOkM_T hYk) (fun nex4 g1 nex5 g2 e0 e1 => ?_)
    obtain ⟨iq, K⟩ := cm_steps (M := MT) (pop := Pole.hcp n body) (eop := Pole.hce n body) Qr Pr hi e0 e1 _ rfl
    exact ⟨Q.link _ _ iq, fun n1 g5 n2 g6 e3 e4 => P.link _ _ (K n1 g5 n2 g6 e3 e4 _ rfl).1,
      fun n1 g5 n2 g6 n3 g8 e3 e4 e5 => ((K n1 g5 n2 g6 e3 e4 _ rfl).2 n3 g8 e5).1⟩
  · rw [runLCHR_mean_konst env snd mo msup hk hsp, lift_T] at he
    obtain ⟨nex0, g1, e0, he⟩ := bind_some he
    simp only [cmFrom, lift_T] at he
    obtain ⟨nex1, g2, e1, he⟩ := bind_some he
    obtain ⟨epil, g4, e3, he⟩ := bind_some he
    rw [cf_emit_g] at e3
    simp only [Option.some.injEq, Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl⟩ := e3
    simp only [cmTail7, lift_T] at he
    obtain ⟨n1, g5, e4, he⟩ := bind_some he
    obtain ⟨n2, g6, e5, he⟩ := bind_some he
    obtain ⟨prol, g7, e6, he⟩ := bind_some he
    rw [cf_emit_g] at e6
    simp only [Option.some.injEq, Prod.mk.injEq] at e6
    obtain ⟨rfl, rfl⟩ := e6
    simp only [cmTail11, lift_T] at he
    obtain ⟨n3, g8, e7, e8⟩ := bind_some he
    obtain ⟨-, K⟩ := cm_steps (M := MT) (pop := Pole.hcp n body) (eop := Pole.hce n body) Qr Pr hi e0 e1 _ rfl
    have K2 := (K n1 g5 n2 g6 e4 e5 _ rfl).2 n3 g8 e7
    obtain ⟨-, i3, i2, nd, d8, l8, b8, rg⟩ := K2
    obtain ⟨l, b, gi, rs⟩ := copyL_inv i3 i2 nd d8 e8
    exact ⟨by omega, by omega, gi, fun r hr => by
      rcases rs r hr with e | e
      · exact rg r e
      · left; omega⟩

/-- **The case `%mean` as a threaded part**, at either `mono` (K18: one statement over `mo`), any
`Y` with `YOk` (K12; `PartH` by `partH_iff` at `Y = (· = ·)` and `&`): the threaded parts of `p` and
`q`, `SoundAt` of both, `snd p [%none ~]` on a constant, the code entry of `b` when `k` is `some`,
the code of the calls in `p`, `q`.  At `&` constant or not; at `|` ONLY with a constant (`hcd.2`:
with no constant `+run` at `mono` `|` defers the `%mean` through `soft.gen`, and `runLCHR` is
`none` there). -/
theorem partH_mean (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {msup : Option Nomm} {E : GenRest → Prop} {p q : Nomm}
    {Y : GenRest → GenRest → Prop} (hYk : YOk (XMo mo E msup) Y)
    (b : Bell) (body : Noun) (k : Option Noun) {region : List Nat}
    (hcd : (k.isSome = true → CodePure cod env b) ∧ (mo = false → (meanKonst env b k).isSome = true))
    (P : PartRTR env msup ctx (XMo mo E msup) Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx (XMo mo E msup) Y q region (runLCHR env snd mo msup))
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p)
    (hsp : (meanKonst env b k).isSome = true → snd p NeedOrd.none = true)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) :
    PartRTR env msup ctx (XMo mo E msup) Y (Nomm.mean p b q body k) region (runLCHR env snd mo msup) := by
  have hXm : ∀ {x : GenRest} {mono sup : Noun}, XMo mo E msup x mono sup → mono = A 0 ∨ mono = A 1 := fun h => by
    have hm := (xMo_iff.1 h).2.1
    cases mo
    · exact Or.inr hm
    · exact Or.inl hm
  cases hk : meanKonst env b k with
  | none =>
    cases mo with
    | true => exact partH_mean_yes h7 hcode hYk b body k hk hcd.1 P Q hsq hcp hcq
    | false => have h := hcd.2 rfl; rw [hk] at h; cases h
  | some n =>
    have hks : k.isSome = true := by
      cases k with
      | none => simp [meanKonst] at hk
      | some _ => rfl
    exact partH_mean_no h7 hcode hXm b body k n hk (hcd.1 hks) hYk P Q hsq hs (hsp (by rw [hk]; rfl))

end Compiler
end Formalization
