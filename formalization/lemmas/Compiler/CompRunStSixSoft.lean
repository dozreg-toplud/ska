import lemmas.Compiler.CompRunStSixAll
import lemmas.Compiler.CompRunStCons
import lemmas.Compiler.CompRunRClass
import lemmas.Compiler.CompKernSoft
import lemmas.Ska.SoftRunRes

/-! # The case `%6` at the soft state `MS` (tracks K37, K41, K42; moved here by track M19)

The instance of the case stated once on `M : RunSt` (`CompRunStSix.lean` under `%done` and `%pick`,
`CompRunStSixNext.lean`, `CompRunStSixFork.lean`, `CompRunStSixAll.lean` under `%next`) at the soft
state `MS`, where the parts of the text that read `soft.gen` read the model soft map.  Track M19
moved these declarations here unchanged, so that the generic files sit above the copies of the
case (the instance at `MT` is `CompRunStSixT.lean`).

* `kernS_reg`: `kernS` takes the counter as its register (`kern_reg` at a soft map);
* `comp_lazy_shutS`: `+lazy-shut` at the noun of a model soft map is `lazyShutS`;
* `sfk_snd`, `comp_softForkS`, `cr6tkS`: `+soft-fork` and the test of `+kerf` at a soft map;
* `sixTailS`, **`linkS_sixTail`**, **`sixTailS_res`**, `runLCS2_n6`: the tail, and the case under
  `%done` and `%pick` of `runLCS2` as `sixM` at `MS`;
* `sixNextSimpleCS_eq`, `sixNextForkCS_eq`: the soft model's branches as `sixNextSimpleM`,
  `sixNextForkM` at `MS`;
* `kerfS_at`, `kerfS_res`, `lazyShutS_at`, `lazyShutS_res`, `kerfTestS`, `kerfTestS_at`,
  **`sixNextLCS_eq`**, **`linkS_sixNext`**: the case under `%next` of `runLCS2` as `sixNextM` at
  `MS`, and its link. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## `+kern` and `+lazy-shut` at a model soft map -/

theorem boUpS_kernGS (r o oLaz : Nat) (sur : Sure CSet) : BoUpS (kernGS r o oLaz sur) := by
  unfold kernGS
  have h1 := up_sureRequireLook (Map := TreapMap mugF) sur
  bo_up
  all_goals first | exact up_kernLoop _ _ _ | skip

/-- `kernS` takes the counter as its register and moves the counter past it (`kern_reg` at a soft
map). -/
theorem kernS_reg {o : Nat} {laz : Lazy CSet} {s s' : GenSf (TreapMap mugF)} {r : Nat}
    (h : kernS o laz s = some (r, s')) : r = s.g.re ∧ s.g.re < s'.g.re := by
  rw [kernS_eq] at h
  obtain ⟨r0, s1, e1, h⟩ := st_bind h
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  cases e1'
  obtain ⟨s2, s3, e2, h⟩ := st_bind h
  cases e2
  split at h
  · cases st_pure h
    exact ⟨rfl, Nat.lt_succ_self _⟩
  · obtain ⟨u, s4, e4, h⟩ := st_bind h
    cases st_pure h
    have hk := ((boUpS_walkLazyS (fun o' sur => boUpS_kernGS s.g.re o o' sur) o laz).keep _ _ _ e4).1
    exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk⟩

/-- The answer of `(~(has by soft.gen) o)` at the noun of a model soft map (`crn_hasS`). -/
theorem hhas_S {x : GenRest} {sm : TreapMap mugF SoftCall} (hx : x.soft = softMapNoun sm) (o : Nat) :
    nock (C by.has.battery (C (A o) (C by.battery (C x.soft layer2)))) by.has.battery
      = some (loob (HoonMap.get sm o).isSome) := by
  rw [hx, crn_hasS]
  cases (HoonMap.get sm o).isSome <;> rfl

/-- **`+lazy-shut` at the noun of a model soft map is `lazyShutS`** (the instance of
`lazy_shut_gate` against `kernS`). -/
theorem comp_lazy_shutS (h7 : slot? 7 ctx = some compK) (x : GenRest) (gs : GenSf (TreapMap mugF)) (o : Nat)
    (laz : Lazy CSet) (hP : WalkP lok0 o laz) :
    nock (C lshBat (C (C (A o) laz.toNoun) (compCore gs.g (czSx x gs.soft) ctx))) lshBat
      = (lazyShutS o laz gs).map fun p => C p.1.toNoun (genNoun p.2.g (czSx x p.2.soft)) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  rw [lazy_shut_gate h7 (czSx x gs.soft) gs.isSoft (hhas_S rfl) gs.g o laz
    ((kernS o laz gs).map fun p => (p.1, genNoun p.2.g (czSx x p.2.soft)))
    (by rw [comp_kernS hc hl hm x gs o laz hP, Option.map_map]; rfl)]
  unfold lazyShutS withSoft
  cases eb : Lazy.lazyBig (Lazy.softLess gs.isSoft laz)
  · simp [eb, pure, StateT.pure]
  · cases ek : kernS o laz gs <;> simp [eb, bind, StateT.bind, ek, pure, StateT.pure]

/-! ## `+soft-fork` and the test of `+kerf` at the noun of a model soft map (track K41) -/

/-- **The `+need-to-ordered` and `+sound` part of the bond gate of `+soft-fork`** (`sfkSnd`:
`=/  ned  (need-to-ordered ned.sure.laz.e)  !&((sound q ned) (sound r ned))`) is the model's
`unsoundQR snd q r`, where `+sound` on `q` and on `r` is `snd` (`SoundAt`), at any rest. -/
theorem sfk_snd (h7 : slot? 7 ctx = some compK) (snd : Nomm → NeedOrd → Bool) (q r : Nomm)
    (hq : SoundAt ctx snd q) (hr : SoundAt ctx snd r) (g : Gen (TreapMap mugF)) (x : GenRest)
    (e : Nat × Lazy CSet) (Lz : Noun) :
    nock (C sfkGB (C (C (A e.1) e.2.toNoun) (C sfkBat (C (C Lz (C q.toNoun r.toNoun))
      (C comp.door (C (genNoun g x) ctx)))))) sfkSnd = some (loob (unsoundQR snd q r e.2.sure.ned)) := by
  obtain ⟨o, l⟩ := e
  obtain ⟨s, fk, bd⟩ := l
  have hl := lazy_toNoun_mk s fk bd
  have hn := nta_gate compK s.ned
  have hna := nta_at
  have hsq := hq g x (needToOrd s.ned)
  have hsr := hr g x (needToOrd s.ned)
  have hsa := comp_sound_at
  simp only [compCore] at hsq hsr
  simp only [Lazy.sure, unsoundQR]
  generalize comp.door = Dr at hsa hsq hsr ⊢
  unfold sfkSnd
  cases eq : snd q (needToOrd s.ned) <;> cases er : snd r (needToOrd s.ned) <;>
    simp [nock_exec, hl, h7, hna, ntaHint, hn, hsa, snd_arm, hsq, hsr, eq, er, loob, Sure.toNoun]

/-- **`+soft-fork` at the noun of a model soft map is the model's `softFork`** with the state's
`isSoft` and `unsoundQR snd q r` (the instance of `sfk_gate`; `+sound` on the two branches is `snd`). -/
theorem comp_softForkS (h7 : slot? 7 ctx = some compK) (snd : Nomm → NeedOrd → Bool) (q r : Nomm)
    (hq : SoundAt ctx snd q) (hr : SoundAt ctx snd r) (x : GenRest) (gs : GenSf (TreapMap mugF)) (laz : Lazy CSet) :
    nock (C sfkBat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore gs.g (czSx x gs.soft) ctx))) sfkBat
      = some (loob (softFork gs.isSoft (unsoundQR snd q r) laz)) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  exact sfk_gate hc (czSx x gs.soft) gs.g gs.isSoft (hhas_S rfl) (unsoundQR snd q r) q.toNoun r.toNoun
    (fun e Lz _ => sfk_snd h7 snd q r hq hr gs.g (czSx x gs.soft) e Lz) laz

/-- **The test of `+kerf` at the noun of a model soft map is the test of `sixNextLCS`** (the
instance of `cr6tk_gate`). -/
theorem cr6tkS (h7 : slot? 7 ctx = some compK) (snd : Nomm → NeedOrd → Bool) (p q r : Nomm)
    (hq : SoundAt ctx snd q) (hr : SoundAt ctx snd r) (laz : Lazy CSet) (th : Jmp) (region : List Nat)
    (x : GenRest) (gs : GenSf (TreapMap mugF)) (mono sup LEP : Noun) :
    nock (C LEP (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore gs.g (czSx x gs.soft) ctx))) cr6TK
      = some (loob ((whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess gs.isSoft laz) ||
          softFork gs.isSoft (unsoundQR snd q r) laz)) :=
  cr6tk_gate h7 p q r laz th region (czSx x gs.soft) gs.g gs.isSoft (hhas_S rfl) (unsoundQR snd q r)
    (fun e Lz _ => sfk_snd h7 snd q r hq hr gs.g (czSx x gs.soft) e Lz) mono sup LEP

/-! ## The case under `%done` and `%pick` at `MS` -/

/-- The tail of `%6` in the soft model (the text of `runLCS2`): the test reads `soft.gen`. -/
noncomputable def sixTailS (nexCond : NextL CSet) (lazy : Lazy CSet) : CMS (TreapMap mugF) (NextL CSet) :=
  withSoft fun sf => if !(Lazy.lazyBig (Lazy.softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

/-- **The tail of `%6` at the noun of ANY model soft map is `sixTailS`** (the instance of
`six_tail_gate` against `kernS`). -/
theorem linkS_sixTail (h7 : slot? 7 ctx = some compK) : SixTailAt MS sixTailS ctx := by
  intro x gs nexCond lazy Yn V6 V5 V4 V3 V2 V1 V0 B1 B2 SAM hx hf hs ap hl
  obtain ⟨hc, hl', hm⟩ := comp_ctx_pill ctx h7
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have hk := comp_kernS hc hl' hm x ⟨cfEmitG ⟨[], [], Termin.hop nexCond.th⟩ gs.g, gs.soft⟩ gs.g.bo lazy
    ((walkP_lok0_lall _ _).2 hl)
  rw [hxe] at hk
  have h := six_tail_gate h7 x gs.isSoft (hhas_S hx) gs.g nexCond lazy Yn V6 V5 V4 V3 V2 V1 V0 B1 B2 SAM hf hs ap
    ((kernS gs.g.bo lazy ⟨cfEmitG ⟨[], [], Termin.hop nexCond.th⟩ gs.g, gs.soft⟩).map
      fun p => (p.1, p.2.g, czSx x p.2.soft))
    (by rw [hk, Option.map_map]; rfl)
    (fun r g2 x2 e => by
      obtain ⟨⟨r', s2⟩, ek, e2⟩ := Option.map_eq_some_iff.1 e
      cases e2
      have h := kernS_reg ek
      simp only [cf_emitG_re] at h
      exact h)
  refine h.trans ?_
  have hxs : ∀ sm : TreapMap mugF SoftCall,
      ({ cache := x.cache, soft := softMapNoun sm, sofs := x.sofs } : GenRest) = czSx x sm := fun _ => rfl
  unfold sixTailS withSoft
  cases eb : Lazy.lazyBig (Lazy.softLess gs.isSoft lazy)
  · simp only [Bool.not_false, if_true]
    cases ec : copyL nexCond lazy gs.g <;> simp [eb, liftS, ec, hxs, hxe]
  · have eb' : Lazy.lazyBig (Lazy.softLess (GenSf.isSoft
        (⟨cfEmitG ⟨[], [], Termin.hop nexCond.th⟩ gs.g, gs.soft⟩ : GenSf (TreapMap mugF))) lazy) = true := eb
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    cases ek : kernS gs.g.bo lazy ⟨cfEmitG ⟨[], [], Termin.hop nexCond.th⟩ gs.g, gs.soft⟩ with
    | none => simp [eb, bind, StateT.bind, liftS, cf_emit_g, lazyShutS, withSoft, eb', ek]
    | some rk =>
      obtain ⟨r, s2⟩ := rk
      cases ec : copyL ⟨nexCond.laz, jmp0 gs.g.bo⟩ (Lazy.ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure CSet)) s2.g <;>
        simp [eb, bind, StateT.bind, liftS, cf_emit_g, lazyShutS, withSoft, eb', ek, ec, pure, StateT.pure, czSx]

/-- **What the tail of `%6` returns in the soft model** (`six_tail_res` at a soft map). -/
theorem sixTailS_res : SixTailRes MS sixTailS := by
  intro s s' nexCond lazy nex hc hl ap hd h
  change LInv s.g.re s.g.bo nexCond.laz at hc
  change LInv s.g.re s.g.bo lazy at hl
  change s.g.drop = false at hd
  change s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ GInv s'.g nex.goal ∧
    ∀ y ∈ lregs nex.laz, y ∈ lregs nexCond.laz ++ lregs lazy ∨ s.g.re ≤ y
  unfold sixTailS withSoft at h
  cases eb : Lazy.lazyBig (Lazy.softLess s.isSoft lazy)
  · simp only [eb, Bool.not_false, if_true] at h
    obtain ⟨g', e, rfl⟩ := liftS_some h
    exact copyL_inv hc hl ap hd e
  · simp only [eb, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨o, s1, e1, h⟩ := st_bind h
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    rw [emit_apply] at e1'
    simp only [Option.some.injEq, Prod.mk.injEq] at e1'
    obtain ⟨rfl, rfl⟩ := e1'
    obtain ⟨lz, s2, e2, h⟩ := st_bind h
    have eb' : Lazy.lazyBig (Lazy.softLess (GenSf.isSoft
        (⟨s.g.emitted ⟨[], [], Termin.hop nexCond.th⟩, s.soft⟩ : GenSf (TreapMap mugF))) lazy) = true := eb
    unfold lazyShutS withSoft at e2
    simp only [eb', Bool.not_true, Bool.false_eq_true, if_false] at e2
    obtain ⟨rk, s3, e3, e4⟩ := st_bind e2
    cases st_pure e4
    obtain ⟨er, lr⟩ := kernS_reg e3
    obtain ⟨-, d3⟩ := (boUpS_kernS _ _).keep _ _ _ e3
    have b3 := ((boUpS_kernS _ _).le _ _ _ e3).bo
    obtain ⟨g4, e5, rfl⟩ := liftS_some h
    simp only [emitted_re, emitted_bo, emitted_drop] at er lr b3 d3
    have hc3 : LInv s2.g.re s2.g.bo nexCond.laz := linv_mono hc (by omega) (by omega)
    have hr3 : LInv s2.g.re s2.g.bo (Lazy.ofSure (lazyReg rk : Sure CSet)) := linv_reg (by omega)
    have ap3 : (lregs nexCond.laz ++ lregs (Lazy.ofSure (lazyReg rk : Sure CSet))).Nodup := by
      rw [lregs_reg, List.nodup_append]
      refine ⟨(List.nodup_append.1 ap).1, by simp, fun y hy z hz => ?_⟩
      simp only [List.mem_singleton] at hz
      have := lnb_regs hc.1 y hy
      omega
    obtain ⟨l4, b4, gi4, s4⟩ := copyL_inv (first := ⟨nexCond.laz, jmp0 s.g.bo⟩) hc3 hr3 ap3 (d3.trans hd) e5
    show s.g.re ≤ g4.re ∧ s.g.bo ≤ g4.bo ∧ GInv g4 nex.goal ∧
      ∀ y ∈ lregs nex.laz, y ∈ lregs nexCond.laz ++ lregs lazy ∨ s.g.re ≤ y
    refine ⟨by omega, by omega, gi4, fun y hy => ?_⟩
    rcases s4 y hy with e | e
    · rw [List.mem_append, lregs_reg, List.mem_singleton] at e
      rcases e with e | e
      · exact Or.inl (List.mem_append_left _ e)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- **The case `%6` of `runLCS2` under `%done` and `%pick` is `sixM` at `MS`** with the tail
`sixTailS` (the case stated once on `M : RunSt`). -/
theorem runLCS2_n6 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL CSet) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n6 p q r) goal region
      = sixM MS env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) sixTailS p goal
          region := by
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | done => simp only [runLCS2, sixM, sixHopsM, sixCondM, sixTailS, lift_S, bind_assoc]
  | pick z o => simp only [runLCS2, sixM, sixHopsM, sixCondM, sixTailS, lift_S, bind_assoc]

/-! ## The branches under `%next` at `MS` -/

/-- **The simple branch of the soft model is `sixNextSimpleM` at `MS`** with the tail `sixTailS`. -/
theorem sixNextSimpleCS_eq (cod : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    sixNextSimpleCS cod rp rq rr p laz th region = sixNextSimpleM MS cod rp rq rr sixTailS p laz th region := rfl

/-- **The fork branch of the soft model is `sixNextForkM` at `MS`** with `lazyShutS`. -/
theorem sixNextForkCS_eq (cod : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    sixNextForkCS cod rp rq rr p laz th region = sixNextForkM MS cod rp rq rr lazyShutS p laz th region := rfl

/-! ## The case under `%next` at `MS` -/

/-- **`+kerf` at the noun of ANY model soft map is `kerfS`** (`comp_kerfS`). -/
theorem kerfS_at (h7 : slot? 7 ctx = some compK) : KerfAt MS kerfS ctx := by
  intro x gs n hx hl
  obtain ⟨hc, hl', hm⟩ := comp_ctx_pill ctx h7
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have h := comp_kerfS hc hl' hm x gs n ((walkP_lok0_lall _ _).2 hl)
  rw [hxe] at h
  exact h

/-- **What `kerfS` returns.** -/
theorem kerfS_res : KerfRes MS kerfS := by
  intro s s' n out pro h
  change out = s.g.bo ∧ s.g.re ≤ pro ∧ pro < s'.g.re ∧ s.g.bo < s'.g.bo ∧ s'.g.drop = s.g.drop
  unfold kerfS at h
  obtain ⟨o, s1, e1, h⟩ := st_bind h
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  rw [emit_apply] at e1'
  simp only [Option.some.injEq, Prod.mk.injEq] at e1'
  obtain ⟨rfl, rfl⟩ := e1'
  obtain ⟨rk, s2, e2, h⟩ := st_bind h
  cases st_pure h
  obtain ⟨er, lr⟩ := kernS_reg e2
  obtain ⟨-, d2⟩ := (boUpS_kernS _ _).keep _ _ _ e2
  have b2 := ((boUpS_kernS _ _).le _ _ _ e2).bo
  simp only [emitted_re, emitted_bo, emitted_drop] at er lr b2 d2
  exact ⟨rfl, by omega, by omega, by omega, d2⟩

/-- **`+lazy-shut` at the noun of ANY model soft map is `lazyShutS`** (`comp_lazy_shutS`). -/
theorem lazyShutS_at (h7 : slot? 7 ctx = some compK) : LazyShutAt MS lazyShutS ctx := by
  intro x gs o laz hx hl
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have h := comp_lazy_shutS h7 x gs o laz ((walkP_lok0_lall _ _).2 hl)
  rw [hxe] at h
  exact h

/-- **What `lazyShutS` returns** (`lazyShut_inv` at a soft map). -/
theorem lazyShutS_res : LazyShutRes MS lazyShutS := by
  intro s s' o laz laz' hl h
  change LInv s.g.re s.g.bo laz at hl
  change s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop ∧ LInv s'.g.re s'.g.bo laz' ∧
    ∀ y ∈ lregs laz', y ∈ lregs laz ∨ s.g.re ≤ y
  unfold lazyShutS withSoft at h
  cases eb : Lazy.lazyBig (Lazy.softLess s.isSoft laz)
  · simp only [eb, Bool.not_false, if_true] at h
    cases st_pure h
    exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, hl, fun y hy => Or.inl hy⟩
  · simp only [eb, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨rk, s3, e3, e4⟩ := st_bind h
    cases st_pure e4
    obtain ⟨er, lr⟩ := kernS_reg e3
    obtain ⟨-, d3⟩ := (boUpS_kernS _ _).keep _ _ _ e3
    have b3 := ((boUpS_kernS _ _).le _ _ _ e3).bo
    refine ⟨by omega, b3, d3, linv_reg (by omega), fun y hy => Or.inr ?_⟩
    change y ∈ lregs (Lazy.ofSure (lazyReg rk : Sure CSet)) at hy
    rw [lregs_reg, List.mem_singleton] at hy
    omega

/-- The test of `+kerf` in the soft model: it reads `soft.gen` of the state. -/
noncomputable def kerfTestS (snd : Nomm → NeedOrd → Bool) (q r : Nomm) (laz : Lazy CSet) (gs : GenSf (TreapMap mugF)) : Bool :=
  (whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess gs.isSoft laz) ||
    softFork gs.isSoft (unsoundQR snd q r) laz

/-- **The test of `+kerf` at the noun of ANY model soft map is `kerfTestS`** (`cr6tkS`), where
`+sound` on the two branches is `snd`. -/
theorem kerfTestS_at (h7 : slot? 7 ctx = some compK) (snd : Nomm → NeedOrd → Bool) (p q r : Nomm)
    (hq : SoundAt ctx snd q) (hr : SoundAt ctx snd r) : KerfTestAt MS (kerfTestS snd q r) ctx p q r := by
  intro x gs laz th region mono sup LEP hx
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have h := cr6tkS h7 snd p q r hq hr laz th region x gs mono sup LEP
  rw [hxe] at h
  exact h

/-- **The case `%6` under `%next` of the soft model is `sixNextM` at `MS`**, with the tail
`sixTailS`, the test `kerfTestS`, `kerfS` and `lazyShutS`. -/
theorem sixNextLCS_eq (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy CSet) (th : Jmp) (region : List Nat),
      sixNextLCS cod snd rp rq rr p q r fuel laz th region
        = sixNextM MS cod rp rq rr sixTailS (kerfTestS snd q r) kerfS lazyShutS p q r fuel laz th region := by
  intro fuel
  induction fuel with
  | zero => intro laz th region; rfl
  | succ n ih =>
    intro laz th region
    simp only [sixNextLCS, sixNextM, ih, sixNextSimpleCS_eq, sixNextForkCS_eq]
    cases leap laz q r with
    | none => rfl
    | some l =>
      cases l with
      | some v => rfl
      | none =>
        dsimp only
        split
        · funext gs
          simp only [withSoft, kerfTestS]
          by_cases hT : ((whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess gs.isSoft laz) ||
              softFork gs.isSoft (unsoundQR snd q r) laz) = true
          · simp only [hT, if_true]
          · simp only [hT, Bool.false_eq_true, if_false]
        · rfl

/-- **The case `%6` of `runLCS2` under `%next`, at a soft map**: the link and `GRes` on every
`%next` goal with the invariant, from the links and results of the three parts (the test at every
goal in the region of the case, the branches at every goal in the regions `rid :: region`),
`+sound` on the two branches (`SoundAt`: the test of `+kerf` runs `+soft-fork`), no `%10` at axis
`0` in the branches (`+leap`) and `+past-fork` over the test.  This is `linkM_sixNext` at `MS`, the
statement the case `%6` of the soft class calls at the flag `false`. -/
theorem linkS_sixNext (hYk : YOkM MS X Y) (h7 : slot? 7 ctx = some compK) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (hpn : PastForkAt ctx env.cod p) (hsq : SoundAt ctx snd q) (hsr : SoundAt ctx snd r)
    (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (hP : ∀ (goal : CGoalL CSet) (s' : MS.σ), GInv (MS.g s') goal →
      LinkM MS (fun _ => runLCS2 env snd sup p) ctx X Y p goal region s')
    (hPr : ∀ goal : CGoalL CSet, ResAt MS (runLCS2 env snd sup p) region goal)
    (hQ : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : MS.σ), GInv (MS.g s') goal →
      LinkM MS (fun _ => runLCS2 env snd sup q) ctx X Y q goal (rid :: region) s')
    (hQr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt MS (runLCS2 env snd sup q) (rid :: region) goal)
    (hR : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : MS.σ), GInv (MS.g s') goal →
      LinkM MS (fun _ => runLCS2 env snd sup r) ctx X Y r goal (rid :: region) s')
    (hRr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt MS (runLCS2 env snd sup r) (rid :: region) goal)
    (laz : Lazy CSet) (th : Jmp) (gs : GenSf (TreapMap mugF)) (hinv : GInv gs.g (CGoalL.next laz th)) :
    SixNextOk MS ctx X Y p q r laz th region gs
      (runLCS2 env snd sup (Nomm.n6 p q r) (CGoalL.next laz th) region gs) := by
  have e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n6 p q r) (CGoalL.next laz th) region
      = sixNextM MS env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) sixTailS
          (kerfTestS snd q r) kerfS lazyShutS p q r 3 laz th region := by
    rw [← sixNextLCS_eq]; simp only [runLCS2]
  rw [e]
  exact linkM_sixNext ⟨hYk, h7, linkS_sixTail h7, sixTailS_res, kerfTestS_at h7 snd p q r hsq hsr, kerfS_at h7,
    kerfS_res, lazyShutS_at h7, lazyShutS_res, hpn, hq, hr, hP, hPr, hQ, hQr, hR, hRr⟩ 0 laz th gs hinv

end Compiler
end Formalization

#check @Formalization.Compiler.kernS_reg
#check @Formalization.Compiler.comp_lazy_shutS
#check @Formalization.Compiler.linkS_sixTail
#check @Formalization.Compiler.sixTailS_res
#check @Formalization.Compiler.runLCS2_n6
#print axioms Formalization.Compiler.linkS_sixTail
#print axioms Formalization.Compiler.sixTailS_res
#check @Formalization.Compiler.sfk_snd
#check @Formalization.Compiler.comp_softForkS
#check @Formalization.Compiler.cr6tkS
#print axioms Formalization.Compiler.comp_softForkS
#print axioms Formalization.Compiler.cr6tkS
#check @Formalization.Compiler.sixNextSimpleCS_eq
#check @Formalization.Compiler.sixNextForkCS_eq
#check @Formalization.Compiler.kerfS_at
#check @Formalization.Compiler.kerfS_res
#check @Formalization.Compiler.lazyShutS_at
#check @Formalization.Compiler.lazyShutS_res
#check @Formalization.Compiler.kerfTestS_at
#check @Formalization.Compiler.sixNextLCS_eq
#print axioms Formalization.Compiler.sixNextLCS_eq
#check @Formalization.Compiler.linkS_sixNext
#print axioms Formalization.Compiler.linkS_sixNext
