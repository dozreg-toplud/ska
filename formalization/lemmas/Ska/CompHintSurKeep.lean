import lemmas.Ska.CompHintSur

/-!
# Kept hints, `[4 p]` and `[3 p]` in `SurGBT` and `RegGBT` (README Gaps 24.18, 24.19, 24.21)

* `runLCH_n11s_kept_sur`, `runLCH_n11d_kept_sur`: the run of a kept static
  (dynamic) hint under `%next (ofSure sur) th` when `+past-if` emits nothing.
* **`surGBT_n11sKept`**: a kept static hint (`%bout`, `%xray`) over a member
  of `SurGBT Ap` is in `SurGBT (Ap ∧ SoundK)`.
* `minkF_n11d_B`, `mink_n11d_B`, `mink_n11d_clueB`, `frames_B`, `goJ_hdp_B`,
  `frameB_goes`: the frame of a kept dynamic tag whose `stopTag` is `b`
  (pushed when `b`, two hops at the hint's own trace otherwise).
* **`surGBT_n11dKeptB`**: a kept dynamic tag over a member of `SurGBT Ap` is
  in `SurGBT (Ap ∧ SoundK ∧ (b → FitP))`, so nested hints stack their
  conditions; **`surGBT_n11dKept`** (`stopTag`: `%hunk`, `%hand`, `%lose`,
  `%mean`, `%spot`) and **`surGBT_n11dQuiet`** (`%slog`, `%xray`) are its
  instances (track M29; they were two texts).
* `IsReg`, `RegGBT.toSur`, `RegGBT.ofSur` (`RegGBT` is `SurGBT IsReg`,
  the needs `lazy-from-reg`); `isReg_sound` (`+sound` of `%this` at
  `lazy-from-reg`).
* `runLCH_n11s_kept_next`, **`regGBT_n11sKept`**, **`regGBT_n11dQuiet`**,
  **`regGBT_n11dKept`**: the `RegGBT` versions, instances of the above at
  `IsReg` (every product fits `lazy-from-reg`, so `FitP` holds there).
* `RegLike` (a sure need asking one register, its lock empty),
  `regLike_lazyReg`, `SurGBT.mono`, **`SurGBT.toReg`** (`SurGBT RegLike` is
  in `RegGBT`); `collapseL_regLike` (its instance `collapseL_lazyReg`),
  `fitsS_regLikeT`, **`surGBT_four`**,
  **`surGBT_three`** (`[4 p]`, `[3 p]` at a `RegLike` goal, `p` in
  `RegGBT`); **`regGBT_four`**, **`regGBT_three`**: their instances at
  `lazy-from-reg` (track M29; they were two texts).
* `DoneG` (every run under `%done` gives `RunOKGBT`), `DoneNext` (the run
  under `%done` is the block `[don re]`, then the run under `%next
  (lazy-from-reg re)`), **`doneG_of_next`** (`RegGBT` and `DoneNext` give
  `DoneG`), `doneNext_n11d` (moved down from CompHintClsAux.lean);
  `n11dQuiet_doneR`, **`finishLUCH_contractN11dQuietR`**, `n11dKept_doneR`,
  **`finishLUCH_contractN11dKeptR`**: a kept dynamic tag under `%done` (two
  instances of `doneG_of_next`, track M29) and its contract at the top.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

local macro "romega" : tactic =>
  `(tactic| first | omega | (simp only [emitted_re, emitted_bo] at *; omega) | (dsimp only at *; omega))

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `RegGBT` is `SurGBT` at the needs `lazy-from-reg` -/

/-- The class of the sure needs `lazy-from-reg r`. -/
def IsReg (sur : Sure S) : Prop := ∃ r, sur = lazyReg r

/-- **A member of `RegGBT` is in `SurGBT IsReg`.** -/
theorem RegGBT.toSur {snd : Nomm → NeedOrd → Bool} {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (H : RegGBT (S := S) (Map := Map) snd lib N env P f nm) :
    SurGBT (S := S) (Map := Map) snd lib N env P IsReg f nm := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨r, rfl⟩ := hA
  have hm : NMem (lazyReg r : Sure S).ned r := by simp [lazyReg, NMem]
  exact H b0 d0 hu hcl hcb th1 th2 hta (hsl r hm).1 (hsl r hm).2 hr

/-- **A member of `SurGBT IsReg` is in `RegGBT`.** -/
theorem RegGBT.ofSur {snd : Nomm → NeedOrd → Bool} {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (H : SurGBT (S := S) (Map := Map) snd lib N env P IsReg f nm) :
    RegGBT (S := S) (Map := Map) snd lib N env P f nm := by
  intro sup rg th region g0 g1 nex b0 d0 hu hcl hcb th1 th2 hta hr0 hc0 hr
  exact H ⟨rg, rfl⟩ b0 d0 hu hcl hcb th1 th2 hta trivial (by simp [lazyReg, Clean])
    (fun x hx => by simp only [lazyReg, NMem] at hx; subst hx; exact ⟨hr0, hc0⟩) hr

/-! ## The frame of a kept dynamic tag, `stopTag` or not -/

/-- `+mink` on a dynamic hint whose `stopTag` is `b`: the formula at the
trace with the frame `(tag, c)` pushed when `b` (`minkF_n11d_stop`,
`minkF_n11d_quiet`). -/
theorem minkF_n11d_B (lib : Lib) (gul : Noun) (n : Nat) (tm : Trace) (s : Noun) {tag : Nat} {b : Bool}
    (hst : stopTag tag = b) (fh f : Noun) :
    minkF lib gul (n + 1) tm s (n3 (A 11) (C (A tag) fh) f) =
      tbind (minkF lib gul n tm s fh) fun c => minkF lib gul n (cond b ((tag, c) :: tm) tm) s f := by
  cases b
  · exact minkF_n11d_quiet lib gul n tm s hst fh f
  · exact minkF_n11d_stop lib gul n tm s hst fh f

/-- `Mink` of a dynamic hint from its parts, `stopTag` or not. -/
theorem mink_n11d_B {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {tag : Nat} {b : Bool} (hst : stopTag tag = b)
    {fh f : Noun} {v : Noun} {r : Tone} (hh : Mink lib gul tm s fh (Tone.zero v))
    (hf : Mink lib gul (cond b ((tag, v) :: tm) tm) s f r) : Mink lib gul tm s (n3 (A 11) (C (A tag) fh) f) r := by
  cases b
  · exact mink_n11d_quiet hst hh hf
  · exact mink_n11d_stop hst hh hf

/-- A clue that does not return a product is the hint's tone, `stopTag` or not. -/
theorem mink_n11d_clueB {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {tag : Nat} {b : Bool}
    (hst : stopTag tag = b) {fh f : Noun} {r : Tone} (hh : Mink lib gul tm s fh r) (hr : ∀ q, r ≠ Tone.zero q) :
    Mink lib gul tm s (n3 (A 11) (C (A tag) fh) f) r := by
  cases b
  · exact mink_n11d_clueQ hst hh hr
  · exact mink_n11d_clue hst hh hr

/-- The frame of a `stopTag` hint stands for itself. -/
theorem frames_B {lib : Lib} {N : Needs} {tag : Nat} {b : Bool} (hst : stopTag tag = b) {v : Noun} {t tm : Trace}
    (h : Forall2 (FrameRel lib N) t tm) :
    Forall2 (FrameRel lib N) (cond b ((tag, v) :: t) t) (cond b ((tag, v) :: tm) tm) := by
  cases b
  · exact h
  · exact Forall2.cons (FrameRel.same hst) h

section FrameB
variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun} {Inv : σ → Prop} {ν : σ → Needs}

/-- The prologue of a kept dynamic tag pushes the frame `(tag, v)` when
`stopTag` (`goJ_push`), nothing otherwise (`goJ_hdp_quiet`). -/
theorem goJ_hdp_B {o tag toke : Nat} {body : Noun} {th : Jmp} {b : Bool} (hst : stopTag tag = b)
    (hb : HoonMap.get c.blocks o = some ⟨[], [Pole.hdp tag toke body], Termin.hop th⟩) {v : Noun}
    (st : σ) (regs : Map (Option Noun)) (hv : SkaModel.read toke regs = some v) (t : Trace) :
    goJ lib O c gul st regs t (jmp0 o) = goJ lib O c gul st regs (cond b ((tag, v) :: t) t) th := by
  cases b
  · exact goJ_hdp_quiet hst hb st regs t
  · exact goJ_push hst hb st regs hv t

/-- **The frame part of a kept dynamic tag, `stopTag` or not**
(`frameOK_goesR`, `frameOKQ_goes`): the fit of the formula's tone is asked
only when `stopTag`. -/
theorem frameB_goes {tag toke : Nat} {body : Noun} {prol o epil : Nat} {th : Jmp} {b : Bool} (hst : stopTag tag = b)
    (F : HoonMap.get c.blocks prol = some ⟨[], [Pole.hdp tag toke body], Termin.hop (jmp0 o)⟩ ∧
      HoonMap.get c.blocks epil = some ⟨[], [Pole.hde tag toke body], Termin.hop th⟩)
    {sur : Sure S} {r : Tone} (hfit : b = true → ∀ p, r = Tone.zero p → FitsS sur p) {K : Nat → Prop} {st : σ}
    {regs : Map (Option Noun)} {v : Noun} (hv : SkaModel.read toke regs = some v) {t tm : Trace}
    (G : GoalSemCM lib O c gul Inv ν K st regs (cond b ((tag, v) :: t) t) (cond b ((tag, v) :: tm) tm) (jmp0 o)
      (CGoal.next sur (jmp0 epil)) r) :
    GoalSemCM lib O c gul Inv ν K st regs t tm (jmp0 prol) (CGoal.next sur th) r := by
  cases b
  · exact frameOKQ_goes ⟨hst, F⟩ G
  · exact frameOK_goesR ⟨hst, F⟩ (hfit rfl) hv G

end FrameB

/-!
The goal `%next (ofSure sur) th`, `sur` in `Ap ∧ SoundK` (`+past-if` emits
nothing).  The static epilogue and the quiet frame are hops at the hint's own
trace (`RunOKGBT.quietGoal`, `frameOKQ_goes`, both for any `sur`), so neither
asks a fit of the formula's products: no `FitP` (unlike a `stopTag` tag,
`surGBT_n11dKept`).  The kept dynamic tags, `stopTag` or not, are one
theorem over the frame (`surGBT_n11dKeptB`).
`RegGBT` is `SurGBT IsReg` (`RegGBT.toSur`, `RegGBT.ofSur`), so the
`RegGBT` versions are instances. -/

section KeptOps
variable {snd : Nomm → NeedOrd → Bool}

/-- `+sound` of `%this` at `lazy-from-reg`. -/
theorem isReg_sound {q : Nomm} (h : snd q NeedOrd.this = true) :
    ∀ sur : Sure S, IsReg sur → HoonSet.small sur.lok = true ∧ snd q (needToOrd sur.ned) = true := by
  rintro sur ⟨r, rfl⟩
  exact ⟨(HoonSet.small_iff _).2 fun x hx => absurd hx (HoonSet.mem_empty x), h⟩

/-- The run of a kept static hint under `%next (ofSure sur) th` when
`+past-if` emits nothing: the epilogue `[hse tag body] hop th` at `bo`, the
formula under `%next (ofSure sur) (jmp0 bo)`, the block of `+lazy-bound`, the
prologue `[hsp tag body]`. -/
theorem runLCH_n11s_kept_sur {env : CallEnv} {tag : Nat} (hs : hintStatic tag = true) {q : Nomm} {body : Noun}
    {sur : Sure S} (hp : HoonSet.small sur.lok = true ∧ snd q (needToOrd sur.ned) = true) {sup : Option Nomm} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S}
    (hr : runLCH env snd true sup (Nomm.n11s tag q body) (CGoalL.next (ofSure sur) th) region g0 =
      some (nex, g1)) :
    ∃ nq gc, runLCH env snd true sup q (CGoalL.next (ofSure sur) (jmp0 g0.bo)) region
        (g0.emitted ⟨[], [Pole.hse tag body], Termin.hop th⟩) = some (nq, gc) ∧
      nq.th.args = [] ∧
      nex = ⟨mk Sure.bunt [] [(gc.bo, nq.laz)], jmp0 (gc.bo + 1)⟩ ∧
      g1 = ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
        ⟨[], [Pole.hsp tag body], Termin.hop (jmp0 gc.bo)⟩ := by
  simp only [runLCH, runLCHG, runLCX, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
  obtain ⟨n0, ga, h0, hr⟩ := bind_some hr
  simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨n1, gb, h1, hr⟩ := bind_some hr
  have hp' : HoonSet.small (ofSure sur : Lazy S).sure.lok = true ∧
      snd q (needToOrd (ofSure sur : Lazy S).sure.ned) = true := hp
  unfold pastIfL at h1
  rw [if_pos hp'] at h1
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ep, gb', h2, hr⟩ := bind_some hr
  rw [emit_apply] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨nq, gc, h3, hr⟩ := bind_some hr
  obtain ⟨nb, gd, h4, hr⟩ := bind_some hr
  have hta : nq.th.args = [] := by
    cases hne : nq.th.args with
    | nil => rfl
    | cons a l =>
      unfold lazyBound at h4
      simp [bind_apply, emit_apply, setTag_apply, hne] at h4
  rw [lazyBound_apply hta] at h4
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  obtain ⟨pr, ge, h5, hr⟩ := bind_some hr
  rw [emit_apply] at h5
  simp only [Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  refine ⟨nq, gc, h3, hta, ?_, ?_⟩
  · simp [Gen.emitted]
  · rfl

/-- **A kept static hint over a member of `SurGBT Ap` is in `SurGBT (Ap ∧
SoundK)`** (`SoundK`: `+past-if` emits nothing): the formula's `RunOKGBT`
under `%next (ofSure sur) (jmp0 epil)`, the block of `+lazy-bound` behind it
(`RunOKGBT.bound`, any result), the quiet prologue (`quietFront`), the quiet
epilogue to `th` (`quietGoal`), and `+mink` runs `[11 tag fq]` as `fq`
(`minkAs_n11s`).  Nested at any depth, the formula may be a kept hint. -/
theorem surGBT_n11sKept {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fq : Noun} {q : Nomm}
    {Ap : Sure S → Prop} (Hq : SurGBT (S := S) (Map := Map) snd lib N env P Ap fq q)
    {tag : Nat} (hs : hintStatic tag = true) (body : Noun) :
    SurGBT (S := S) (Map := Map) snd lib N env P (fun sur => Ap sur ∧ SoundK snd q sur)
      (n3 (A 11) (A tag) fq) (Nomm.n11s tag q body) := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨nq, gc, h3, hqa, rfl, rfl⟩ := runLCH_n11s_kept_sur hs hA.2 hr
  have GE : GrowU g0 (g0.emitted ⟨[], [Pole.hse tag body], Termin.hop th⟩) :=
    growU_emit (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; exact ⟨th1, th2⟩) hu
  have RQ := Hq hA.1 (by simp only [Gen.emitted]; omega) (by simp only [Gen.emitted]; exact d0) (GE.up hu) (hcl.growU GE)
    (fun k hk => by have := hcb k hk; simp only [Gen.emitted] at this ⊢; omega)
    (by simp only [jmp0]; omega) (by simp only [jmp0, Gen.emitted]; omega) rfl hsd hcs
    (fun x hx => ⟨by have := (hsl x hx).1; simp only [Gen.emitted]; omega, by simp only [Gen.emitted]; exact (hsl x hx).2⟩) h3
  have dc : gc.drop = false := RQ.ext.2.2.1.trans d0
  have uc : UpBelow gc := RQ.grow.up (GE.up hu)
  have RG := RQ.bound (fun x hx => by have := (hsl x hx).1; simp only [Gen.emitted]; omega) hqa dc uc region
  have dd : ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).drop = false := by
    simp only [tagged_drop, Gen.emitted]; exact dc
  have RF := RG.quietFront (p := Pole.hsp tag body) trivial rfl dd (RG.grow.up (GE.up hu))
  have ebo : ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).bo = gc.bo + 1 := by
    simp only [tagged_bo, Gen.emitted]
  rw [ebo] at RF
  exact (RF.quietGoal (p := Pole.hse tag body) trivial hu d0 th1 th2 hta).minkAs (minkAs_n11s lib tag fq)

/-- The run of a kept dynamic hint under `%next (ofSure sur) th` when
`+past-if` emits nothing (`regGBT_n11dKept`'s run at any such `sur`). -/
theorem runLCH_n11d_kept_sur {env : CallEnv} {tag : Nat} (hs : hintDynamic tag = true) {h q : Nomm} {body : Noun}
    {sur : Sure S} (hp : HoonSet.small sur.lok = true ∧ snd q (needToOrd sur.ned) = true) {sup : Option Nomm} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S}
    (hr : runLCH env snd true sup (Nomm.n11d tag h q body) (CGoalL.next (ofSure sur) th) region g0 =
      some (nex, g1)) :
    ∃ nq gc nh gh, runLCH env snd true sup q (CGoalL.next (ofSure sur) (jmp0 g0.bo)) region
        (genN g0 tag body th) = some (nq, gc) ∧
      nq.th.args = [] ∧
      runLCH env snd true sup h (CGoalL.next (ofSure (lazyReg g0.re)) (jmp0 (gc.bo + 1))) region
        (((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
          ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩) = some (nh, gh) ∧
      copyL nh (mk Sure.bunt [] [(gc.bo, nq.laz)]) gh = some (nex, g1) := by
  simp only [runLCH, runLCHG, runLCX, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
  obtain ⟨n0, ga, h0, hr⟩ := bind_some hr
  simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨n1, gb, h1, hr⟩ := bind_some hr
  have hp' : HoonSet.small (ofSure sur : Lazy S).sure.lok = true ∧
      snd q (needToOrd (ofSure sur : Lazy S).sure.ned) = true := hp
  unfold pastIfL at h1
  rw [if_pos hp'] at h1
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨tk, gt, ht, hr⟩ := bind_some hr
  rw [re_apply] at ht
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  obtain ⟨ep, gb', h2, hr⟩ := bind_some hr
  rw [emit_apply] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨nq, gc, h3, hr⟩ := bind_some hr
  obtain ⟨nb, gd, h4, hr⟩ := bind_some hr
  have hta : nq.th.args = [] := by
    cases hne : nq.th.args with
    | nil => rfl
    | cons a l =>
      unfold lazyBound at h4
      simp [bind_apply, emit_apply, setTag_apply, hne] at h4
  rw [lazyBound_apply hta] at h4
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  obtain ⟨pr, ge, h5, hr⟩ := bind_some hr
  rw [emit_apply] at h5
  simp only [Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨nh, gh, h6, hr⟩ := bind_some hr
  refine ⟨nq, gc, nh, gh, ?_, hta, ?_, hr⟩
  · simpa only [genN, Gen.emitted] using h3
  · simpa only [Gen.emitted, tagged_bo] using h6

/-- **A kept dynamic tag over a member of `SurGBT A`, `stopTag` or not**
(the clue with `LOKSFH` and `NoBondH`): the epilogue hops to `th`; the
formula's `RunOKGBT` (any result, bonds inside included) behind the block of
`+lazy-bound` (`RunOKGBT.bound`); the entries of the result are `(o, nq.laz)
:: entries nq.laz`; the end is `frameB_goes` at the goal's need, then
`goalSemCM_step` over the clue.  With `stopTag` (`b`) the prologue pushes
the frame `(tag, v)` and the formula's products must fit the need (`FitP`);
without it the frame is two hops at the hint's own trace. -/
theorem surGBT_n11dKeptB {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    {Ap : Sure S → Prop} (Hq : SurGBT (S := S) (Map := Map) snd lib N env P Ap fq q)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) {b : Bool} (hst : stopTag tag = b) (body : Noun) :
    SurGBT (S := S) (Map := Map) snd lib N env P
      (fun sur => Ap sur ∧ SoundK snd q sur ∧ (b = true → FitP lib P fq sur))
      (n3 (A 11) (C (A tag) fh) fq) (Nomm.n11d tag h q body) := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨nq, gc, nh, gh, h3, hqa, h6, h7⟩ := runLCH_n11d_kept_sur hs hA.2.1 hr
  have e0 : ∀ r, entries (ofSure (lazyReg r : Sure S)) = [] := fun r => entries_ofSure _
  -- the state after `toke` and the epilogue
  have dA : (genN g0 tag body th).drop = false := d0
  have reA : (genN g0 tag body th).re = g0.re + 1 := rfl
  have boA : (genN g0 tag body th).bo = g0.bo + 1 := rfl
  have bA : ∀ k, HoonMap.get (genN g0 tag body th).blocks k =
      if k = g0.bo then some ⟨[], [Pole.hde tag g0.re body], Termin.hop th⟩ else HoonMap.get g0.blocks k := by
    intro k; simp only [genN, Gen.emitted, d0, Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
  have GA : GrowU g0 (genN g0 tag body th) := (growU_re g0 _).trans
    (growU_emit (g := { g0 with re := g0.re + 1 }) (b := ⟨[], [Pole.hde tag g0.re body], Termin.hop th⟩)
      (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; exact ⟨th1, th2⟩) hu)
  have uA : UpBelow (genN g0 tag body th) := GA.up hu
  have clA : Clear (genN g0 tag body th) := hcl.growU GA
  have cbA : CondBelow (genN g0 tag body th) := fun k hk => by
    have := hcb k hk; simp only [genN, Gen.emitted] at this ⊢; omega
  have extA : Ext g0 (genN g0 tag body th) := ⟨by rw [reA]; omega, by rw [boA]; omega, dA.trans d0.symm,
    fun o ho => by rw [bA, if_neg (by omega)]⟩
  have ctoke : HoonMap.get g0.cond g0.re = Option.none := condBelow_none hcb (Nat.le_refl _)
  -- the formula, its bond
  have RQ := Hq hA.1 (by rw [boA]; omega) dA uA clA cbA (by simp only [jmp0]; omega)
    (by simp only [jmp0]; rw [boA]; omega) rfl hsd hcs
    (fun x hx => ⟨by have := (hsl x hx).1; rw [reA]; omega, by simp only [genN, Gen.emitted]; exact (hsl x hx).2⟩) h3
  have dc : gc.drop = false := RQ.ext.2.2.1.trans dA
  have uc : UpBelow gc := RQ.grow.up uA
  have RG := RQ.bound (fun x hx => by have := (hsl x hx).1; rw [reA]; omega) hqa dc uc region
  have nql : ∀ e ∈ entries nq.laz, g0.bo + 1 ≤ e.1 ∧ e.1 < gc.bo := fun e he =>
    ⟨by have := (RQ.labs e he).1; rw [boA] at this; exact this, (RQ.labs e he).2.1⟩
  have boD : ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).bo = gc.bo + 1 := by
    simp only [tagged_bo, Gen.emitted]
  have dD : ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).drop = false := by
    simp only [tagged_drop, Gen.emitted]; exact dc
  have rcA : g0.re + 1 ≤ gc.re := by have := RG.ext.1; simp only [reA, tagged_re, Gen.emitted] at this; exact this
  have bcA : g0.bo + 1 ≤ gc.bo := by have := RQ.ext.2.1; rw [boA] at this; exact this
  -- the prologue
  have GE : GrowU ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region)
      (((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
        ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩) :=
    growU_emit (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj; simp only [jmp0, boD]; omega) (RG.grow.up uA)
  have uE := GE.up (RG.grow.up uA)
  have clE := (clA.growU RG.grow).growU GE
  have cbE : CondBelow (((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
        ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩) := RG.cfr.below cbA
  have ctD : HoonMap.get ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).cond g0.re = Option.none := by
    rw [RG.cfr.get_lt (by rw [reA]; omega)]; exact ctoke
  -- the clue
  obtain ⟨⟨Qh, RSh⟩, -, -, hflh, -⟩ := Hh.run (sup := sup) (L := ofSure (lazyReg g0.re)) (th := jmp0 (gc.bo + 1))
    (region := region) (Or.inr (e0 _)) hch (by simp only [Gen.emitted, boD]; omega) (by simp only [emitted_drop]; exact dD)
    uE clE cbE (by simp only [jmp0]; omega) (by simp only [jmp0, Gen.emitted, tagged_bo]; omega) rfl
    (by rw [e0]; simp) trivial
    (fun x hx => by
      simp only [lazyReg, ofSure, NMem] at hx; subst hx
      exact ⟨by simp only [Gen.emitted, tagged_re]; omega, ctD⟩)
    (fun e he => by rw [e0] at he; cases he) (by rw [e0]; simp) (fun e he => by rw [e0] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e0] at he; cases he) h6
  have RGh := RSh.toRunOKLB.toGB (fun r hr => by
    simp only [lazyReg, NMem] at hr; subst hr; simp only [Gen.emitted, tagged_re]; omega)
  obtain ⟨hfh, hbh⟩ := hnh h6
  have dh : gh.drop = false := RSh.drop.trans (by simp only [emitted_drop]; exact dD)
  obtain ⟨rfl, r1, b1, d1, c1, k1⟩ := copyL_bond1 dh hfh hbh h7
  -- the copy block, the facts of the states
  have hb1 : ∀ k, HoonMap.get g1.blocks k =
      if k = gh.bo then some ⟨[], [], Termin.hop nh.th⟩ else HoonMap.get gh.blocks k := by
    intro k; rw [k1 k]; simp [Gen.emitted, dh, HoonMap.get_put]
  have hargs : nh.th.args = [] := nextArgs_nil RGh.ent rfl
  have boh : gc.bo + 2 ≤ gh.bo := by have := RGh.ext.2.1; simp only [Gen.emitted, tagged_bo] at this; omega
  have reh : gc.re ≤ gh.re := by have := RGh.ext.1; simp only [Gen.emitted, tagged_re] at this; omega
  have E1 : Ext gh g1 := ⟨by omega, by omega, by rw [d1, dh], fun o ho => by rw [hb1, if_neg (by omega)]⟩
  have EE1 : Ext (((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
      ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩) g1 := RGh.ext.trans E1
  have ED1 : Ext ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region) g1 := (ext_emit _ _).trans EE1
  have EA1 : Ext (genN g0 tag body th) g1 := RG.ext.trans ED1
  have CF1 : CondFresh ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region) g1 :=
    (condFresh_of_eq (Nat.le_refl _) rfl).trans (RGh.cfr.trans (condFresh_of_eq (by omega) c1))
  have CFA1 : CondFresh (genN g0 tag body th) g1 := RG.cfr.trans CF1
  have GG : Grow gh g1 := Grow.congr_right (grow_emit (g := gh) (b := ⟨[], [], Termin.hop nh.th⟩) (fun j hj => by
    simp [finJumps] at hj; subst hj; exact ⟨RGh.lo, RGh.hi⟩)) b1 (by rw [d1, emitted_drop, dh]) k1
  have hent : entries (mk Sure.bunt [] [(gc.bo, nq.laz)] : Lazy S) = (gc.bo, nq.laz) :: entries nq.laz :=
    entries_bound1 _ _ _
  have hent' : entries (mk ⟨nh.laz.sure.ned, HoonSet.uni nh.laz.sure.lok HoonSet.empty⟩ [] [(gc.bo, nq.laz)] :
      Lazy S) = (gc.bo, nq.laz) :: entries nq.laz := entries_bound1 _ _ _
  have hentN : entries nh.laz = [] := by rw [entries_flat hflh, hbh]
  have hmem : ∀ e, e ∈ entries (mk ⟨nh.laz.sure.ned, HoonSet.uni nh.laz.sure.lok HoonSet.empty⟩ [] [(gc.bo, nq.laz)] :
      Lazy S) → e ∈ entries (mk Sure.bunt [] [(gc.bo, nq.laz)] : Lazy S) := fun e he => by
    rw [hent]; rw [hent'] at he; exact he
  have hnot : ∀ o, o ≠ gc.bo → (o < g0.bo + 1 ∨ gc.bo ≤ o) →
      o ∉ (entries (mk ⟨nh.laz.sure.ned, HoonSet.uni nh.laz.sure.lok HoonSet.empty⟩ []
        [(gc.bo, nq.laz)] : Lazy S)).map Prod.fst := fun o ho hlt hm => by
    rw [hent', List.map_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · exact ho hm
    · obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := nql e he; omega
  -- the blocks in the program
  have blocks : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ (c : Straight Map) (ned : Need) {σ : Type} (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace) (s0 s : Noun),
      AgreeUB lib O c gul st t cf ned g0 g1
        (mk ⟨nh.laz.sure.ned, HoonSet.uni nh.laz.sure.lok HoonSet.empty⟩ [] [(gc.bo, nq.laz)]) s0 s →
      HoonMap.get c.blocks gh.bo = some ⟨[], [], Termin.hop nh.th⟩ ∧
      HoonMap.get c.blocks (gc.bo + 1) = some ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩ ∧
      HoonMap.get c.blocks g0.bo = some ⟨[], [Pole.hde tag g0.re body], Termin.hop th⟩ := by
    intro cf hcf c ned σ O gul st t s0 s ag
    have ct : HoonMap.get cf g0.re = Option.none := by
      rw [hcf _ (by omega), CFA1.get_lt (by rw [reA]; omega)]; exact ctoke
    have bE : HoonMap.get g1.blocks (gc.bo + 1) =
        some ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩ := by
      rw [EE1.2.2.2 _ (by simp only [Gen.emitted, tagged_bo]; omega), ← boD]; exact hk_emitted_self dD _
    refine ⟨?_, ?_, ?_⟩
    · rw [ag.1 gh.bo (by omega) (by omega) (hnot _ (by omega) (Or.inr (by omega))), hb1, if_pos rfl]
      simp [unproxyBlob, renBlob, renFin, renJmp_nil _ hargs]
    · rw [ag.1 _ (by omega) (by omega) (hnot _ (by omega) (Or.inr (by omega))), bE]
      simp [unproxyBlob, renBlob, renFin, renPole, renJmp, jmp0, unproxy_none ct]
    · rw [ag.1 _ (Nat.le_refl _) (by omega) (hnot _ (by omega) (Or.inl (by omega))),
        EA1.2.2.2 _ (by rw [boA]; omega), bA, if_pos rfl]
      simp [unproxyBlob, renBlob, renFin, renPole, renJmp_nil _ hta, unproxy_none ct]
  have agh : ∀ {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
      {cf : Map (Nat × List Nat)} {ned : Need} {s0 s : Noun},
      AgreeUB lib O c gul st t cf ned g0 g1
        (mk ⟨nh.laz.sure.ned, HoonSet.uni nh.laz.sure.lok HoonSet.empty⟩ [] [(gc.bo, nq.laz)]) s0 s →
      AgreeUB lib O c gul st t cf ned (((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
        ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩) gh nh.laz s0 s := fun ag =>
    ⟨fun o h0 h1 hn => by
      simp only [Gen.emitted, tagged_bo] at h0
      rw [ag.1 o (by omega) (by omega) (hnot o (by omega) (Or.inr (by omega))), hb1, if_neg (by omega)],
     fun e he => by rw [hentN] at he; cases he⟩
  have agq : ∀ {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
      {cf : Map (Nat × List Nat)} {ned : Need} {s0 s : Noun},
      AgreeUB lib O c gul st t cf ned g0 g1
        (mk ⟨nh.laz.sure.ned, HoonSet.uni nh.laz.sure.lok HoonSet.empty⟩ [] [(gc.bo, nq.laz)]) s0 s →
      AgreeUB lib O c gul st t cf ned (genN g0 tag body th) ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region)
        (mk Sure.bunt [] [(gc.bo, nq.laz)]) s0 s := fun ag =>
    ⟨fun o h0 h1 hn => by
      rw [ag.1 o (by rw [boA] at h0; omega) (by have := ED1.2.1; omega) (by rw [hent']; rw [hent] at hn; exact hn),
        ED1.2.2.2 o h1],
     fun e he => by
      obtain ⟨A, B, th', a1, a2, a3⟩ := ag.2 e (by rw [hent']; rw [hent] at he; exact he)
      have l2 := (RG.labs e he).2.1
      exact ⟨A, B, th', by rw [← ED1.2.2.2 e.1 l2]; exact a1, a2, a3.mono (by have := ED1.1; omega)⟩⟩
  -- the kept registers across the clue
  have hkc : ∀ (ned : Need) (regs regs1 : Map (Option Noun)), (∀ x, NMem ned x → g1.re ≤ x) →
      (∀ x, ((x < (((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
        ⟨[], [Pole.hdp tag g0.re body], Termin.hop (jmp0 gc.bo)⟩).re ∨ NMem ned x) ∧
        ¬ GMem (CGoal.next (lazyReg g0.re : Sure S) (jmp0 (gc.bo + 1))) x) →
        SkaModel.read x regs1 = SkaModel.read x regs) →
      ∀ x, ((x < g0.re ∨ NMem ned x) ∧ ¬ GMem (CGoal.next sur th) x) →
        SkaModel.read x regs1 = SkaModel.read x regs := fun ned regs regs1 hned hk1 x ⟨a, b⟩ =>
    hk1 x ⟨a.imp (fun h => by simp only [Gen.emitted, tagged_re]; omega) id, fun hg => by
      simp only [GMem, lazyReg, NMem] at hg
      rcases a with a | a
      · omega
      · have := hned x a; omega⟩
  have hKm : ∀ (ned : Need) x, ((x < g0.re ∨ NMem ned x) ∧ ¬ GMem (CGoal.next sur th) x) →
      ((x < (genN g0 tag body th).re ∨ NMem ned x) ∧ ¬ GMem (CGoal.next sur (jmp0 g0.bo)) x) :=
    fun ned x ⟨a, b⟩ => ⟨a.imp (fun h => by rw [reA]; omega) id, fun hg => b (by simpa [GMem] using hg)⟩
  refine ⟨extA.trans EA1, GA.trans (RG.grow.trans (GE.trans (RGh.grow.trans (GG.toU (RGh.grow.up uE))))),
    (condFresh_of_eq (g0 := g0) (g1 := genN g0 tag body th) (by rw [reA]; omega) rfl).trans CFA1,
    by simp only [jmp0]; omega, by simp only [jmp0]; omega,
    Or.inl ⟨_, by simp only [jmp0]; rw [hb1, if_pos rfl], rfl, rfl⟩,
    fun r hr => Or.inr ?_, RGh.dist, fun e he => ?_, fun e he => ?_, ?_, fun s hs hf => ?_,
    fun r hr => by rw [c1]; exact RGh.ncond r hr, fun e he r hr => ?_, ?_, ?_⟩
  · rcases RGh.regs r hr with h | h
    · simp only [GMem, lazyReg, NMem] at h; subst h; constructor <;> omega
    · simp only [Gen.emitted, tagged_re] at h; constructor <;> omega
  · have he' := hmem e he
    refine ⟨(RG.eregs e he').1, fun r hr => ?_⟩
    have := (RG.eregs e he').2 r hr
    refine ⟨this.1.imp (fun h => by simpa [GMem] using h) (fun h => by rw [reA] at h; omega), ?_⟩
    have := this.2; simp only [tagged_re, Gen.emitted] at this; omega
  · have he' := hmem e he
    obtain ⟨l1, l2, B, th', hB⟩ := RG.labs e he'
    exact ⟨by rw [boA] at l1; omega, by have := ED1.2.1; omega, B, th', by rw [ED1.2.2.2 e.1 l2]; exact hB⟩
  · rw [hent', List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨e, he, ee⟩ := List.mem_map.mp hm; have := nql e he; simp at ee; omega, RQ.nodup⟩
  · have hf' : ¬ FitsS nh.laz.sure s := fun hf2 => hf ⟨hf2.1, (looks_uni _ _ _).mpr ⟨hf2.2, looks_empty _⟩⟩
    have NC := RGh.nec s hs hf'
    refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
    · cases n with
      | zero => rw [minkF_zero_fuel] at hm; cases hm
      | succ m =>
        rw [minkF_n11d_B lib gul m tm s hst] at hm
        cases hmh : minkF lib gul m tm s fh with
        | none => rw [hmh] at hm; cases hm
        | some rh =>
          have := badC_lazyReg (NC.1 gul m tm rh hmh); subst this
          rw [hmh] at hm; simp only [tbind] at hm; cases hm
          exact Or.inl rfl
    · obtain ⟨rh, hm, hb⟩ := NC.2 gul tm
      have := badC_lazyReg hb; subst this
      exact ⟨_, mink_n11d_clueB hst hm (fun q => by simp), Or.inl rfl⟩
  · have he' := hmem e he
    rw [CF1.get_lt ((RG.eregs e he').2 r hr).2]; exact RG.econd e he' r hr
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    obtain ⟨hcp, F⟩ := blocks cf hcf c ned O gul st t s0 s (ag st t)
    have ecopy : ∀ st regs, goJ lib O c gul st regs t (jmp0 gh.bo) = goJ lib O c gul st regs t nh.th := fun st regs => by
      rw [goJ_jmp0 _ _ _ _ hcp, execBlob_hop]
    cases n with
    | zero => rw [minkF_zero_fuel] at hm; cases hm
    | succ m =>
      rw [minkF_n11d_B lib gul m tm s hst] at hm
      cases hmh : minkF lib gul m tm s fh with
      | none => rw [hmh] at hm; cases hm
      | some rh =>
        rw [hmh] at hm
        have Gh := RGh.sem cf (fun k hk => by rw [hcf k (by omega), c1]) c ned σ Inv ν O m gul hN hS
          (oracleFwd_le hF (Nat.le_succ m)) st t tm s0 s rh
          hI htr hs hmh (fun st' => agh (ag st' t)) (fun x hx => by have := hned x hx; omega) regs
          ⟨hh.1, ((looks_uni _ _ _).mp hh.2).1⟩ hn
        cases rh with
        | zero v =>
          simp only [tbind] at hm
          obtain ⟨st1, regs1, hI1, hle1, hh1, hk1, e1⟩ := Gh.1 (fitsS_lazyReg _ v)
          have hn1 : HoldsN ned regs1 s0 := holdsN_frame ned hn (fun x hx => hk1 x ⟨Or.inr hx, fun hg => by
            simp only [GMem, lazyReg, NMem] at hg; have := hned x hx; omega⟩)
          have Gq := RG.sem cf (fun k hk => by rw [hcf k (by have := CF1.1; omega), CF1.get_lt hk]) c ned σ Inv ν O m gul
            hN hS (oracleFwd_le hF (Nat.le_succ m)) st1 (cond b ((tag, v) :: t) t) (cond b ((tag, v) :: tm) tm) s0 s r hI1
            (frames_B hst (frames_mono hle1 htr)) hs hm (fun st' t' => agq (ag st' t'))
            (fun x hx => by have := hned x hx; simp only [tagged_re, Gen.emitted]; omega) regs1 (holdsS_bunt _ _) hn1
          exact goalSemCM_step hle1 (hkc ned regs regs1 hned hk1) (by rw [ecopy, e1]) _ _
            (goalSemCM_monoK (hKm ned) _ _ (frameB_goes hst F (fun hb p e => hA.2.2 hb s hs gul _ p ⟨m, by rw [← e]; exact hm⟩) hh1 Gq))
        | one b =>
          simp only [tbind] at hm; cases hm
          obtain ⟨ton, st2, hI2, hle2, e2, hrel⟩ := Gh
          exact ⟨ton, st2, hI2, hle2, by rw [ecopy]; exact e2, hrel⟩
        | two tr =>
          simp only [tbind] at hm; cases hm
          obtain ⟨ton, st2, hI2, hle2, e2, hrel⟩ := Gh
          exact ⟨ton, st2, hI2, hle2, by rw [ecopy]; exact e2, hrel⟩
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨hcp, F⟩ := blocks cf hcf c ned O gul st t s0 s (ag st t)
    have ecopy : ∀ st regs, goJ lib O c gul st regs t (jmp0 gh.bo) = goJ lib O c gul st regs t nh.th := fun st regs => by
      rw [goJ_jmp0 _ _ _ _ hcp, execBlob_hop]
    rw [ecopy] at hres
    obtain ⟨rh, hmh, Gh⟩ := RGh.semB cf (fun k hk => by rw [hcf k (by omega), c1]) c ned σ Inv ν O gul hN hS hB
      st t tm s0 s hI htr hs (fun st' => agh (ag st' t)) (fun x hx => by have := hned x hx; omega) regs
      ⟨hh.1, ((looks_uni _ _ _).mp hh.2).1⟩ hn res hres
    cases rh with
    | zero v =>
      obtain ⟨st1, regs1, hI1, hle1, hh1, hk1, e1⟩ := Gh.1 (fitsS_lazyReg _ v)
      have hn1 : HoldsN ned regs1 s0 := holdsN_frame ned hn (fun x hx => hk1 x ⟨Or.inr hx, fun hg => by
        simp only [GMem, lazyReg, NMem] at hg; have := hned x hx; omega⟩)
      rw [e1, goJ_hdp_B hst F.1 st1 regs1 hh1 t] at hres
      obtain ⟨r, hmq, Gq⟩ := RG.semB cf (fun k hk => by rw [hcf k (by have := CF1.1; omega), CF1.get_lt hk]) c ned σ Inv ν
        O gul hN hS hB st1 (cond b ((tag, v) :: t) t) (cond b ((tag, v) :: tm) tm) s0 s hI1
        (frames_B hst (frames_mono hle1 htr)) hs (fun st' t' => agq (ag st' t'))
        (fun x hx => by have := hned x hx; simp only [tagged_re, Gen.emitted]; omega) regs1 (holdsS_bunt _ _) hn1
        res hres
      exact ⟨r, mink_n11d_B hst hmh hmq, goalSemCM_step hle1 (hkc ned regs regs1 hned hk1) (by rw [ecopy, e1]) _ _
        (goalSemCM_monoK (hKm ned) _ _ (frameB_goes hst F (fun hb p e => hA.2.2 hb s hs gul _ p (by rw [← e]; exact hmq)) hh1 Gq))⟩
    | one b =>
      obtain ⟨ton, st2, hI2, hle2, e2, hrel⟩ := Gh
      exact ⟨_, mink_n11d_clueB hst hmh (fun q => by simp), ton, st2, hI2, hle2, by rw [ecopy]; exact e2, hrel⟩
    | two tr =>
      obtain ⟨ton, st2, hI2, hle2, e2, hrel⟩ := Gh
      exact ⟨_, mink_n11d_clueB hst hmh (fun q => by simp), ton, st2, hI2, hle2, by rw [ecopy]; exact e2, hrel⟩

/-- **A kept dynamic `stopTag` hint over a member of `SurGBT A` is in
`SurGBT (A ∧ SoundK ∧ FitP)`** (`surGBT_n11dKeptB` at `stopTag`). -/
theorem surGBT_n11dKept {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    {Ap : Sure S → Prop} (Hq : SurGBT (S := S) (Map := Map) snd lib N env P Ap fq q)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = true) (body : Noun) :
    SurGBT (S := S) (Map := Map) snd lib N env P (fun sur => Ap sur ∧ SoundK snd q sur ∧ FitP lib P fq sur)
      (n3 (A 11) (C (A tag) fh) fq) (Nomm.n11d tag h q body) :=
  fun hA => surGBT_n11dKeptB Hq Hh hch hnh hs hst body ⟨hA.1, hA.2.1, fun _ => hA.2.2⟩

/-- **A kept dynamic tag that is not `stopTag` over a member of `SurGBT Ap`
is in `SurGBT (Ap ∧ SoundK)`** (`surGBT_n11dKeptB` at not `stopTag`: the
formula runs at the hint's own trace, so the frame asks no fit). -/
theorem surGBT_n11dQuiet {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    {Ap : Sure S → Prop} (Hq : SurGBT (S := S) (Map := Map) snd lib N env P Ap fq q)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = false) (body : Noun) :
    SurGBT (S := S) (Map := Map) snd lib N env P (fun sur => Ap sur ∧ SoundK snd q sur)
      (n3 (A 11) (C (A tag) fh) fq) (Nomm.n11d tag h q body) :=
  fun hA => surGBT_n11dKeptB Hq Hh hch hnh hs hst body ⟨hA.1, hA.2, fun h => by cases h⟩

/-- **The run of a kept static hint under `%next (lazy-from-reg rg) th`**,
when `+sound` of `%this` holds for the formula (`runLCH_n11s_kept_sur`). -/
theorem runLCH_n11s_kept_next {env : CallEnv} {tag : Nat} (hs : hintStatic tag = true) {q : Nomm} {body : Noun}
    (hsnd : snd q NeedOrd.this = true) {sup : Option Nomm} {rg : Nat} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S}
    (hr : runLCH env snd true sup (Nomm.n11s tag q body) (CGoalL.next (ofSure (lazyReg rg)) th) region g0 =
      some (nex, g1)) :
    ∃ nq gc, runLCH env snd true sup q (CGoalL.next (ofSure (lazyReg rg)) (jmp0 g0.bo)) region
        (g0.emitted ⟨[], [Pole.hse tag body], Termin.hop th⟩) = some (nq, gc) ∧
      nq.th.args = [] ∧
      nex = ⟨mk Sure.bunt [] [(gc.bo, nq.laz)], jmp0 (gc.bo + 1)⟩ ∧
      g1 = ((gc.emitted ⟨[], [], Termin.hop nq.th⟩).tagged gc.bo region).emitted
        ⟨[], [Pole.hsp tag body], Termin.hop (jmp0 gc.bo)⟩ :=
  runLCH_n11s_kept_sur (sur := lazyReg rg) hs (isReg_sound hsnd _ ⟨rg, rfl⟩) hr

/-- **A kept static hint over a member of `RegGBT` is a member** (`+sound`
of `%this` for the formula, so `+past-if` emits nothing): `surGBT_n11sKept`
at the needs `lazy-from-reg`. -/
theorem regGBT_n11sKept {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fq : Noun} {q : Nomm}
    (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    {tag : Nat} (hs : hintStatic tag = true) (body : Noun) :
    RegGBT (S := S) (Map := Map) snd lib N env P (n3 (A 11) (A tag) fq) (Nomm.n11s tag q body) :=
  RegGBT.ofSur fun hA => surGBT_n11sKept Hq.toSur hs body ⟨hA, isReg_sound hsnd _ hA⟩

/-- **A kept dynamic tag that is not `stopTag` over a member of `RegGBT` is
a member**: `surGBT_n11dQuiet` at the needs `lazy-from-reg`. -/
theorem regGBT_n11dQuiet {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = false) (body : Noun) :
    RegGBT (S := S) (Map := Map) snd lib N env P (n3 (A 11) (C (A tag) fh) fq) (Nomm.n11d tag h q body) :=
  RegGBT.ofSur fun hA =>
    surGBT_n11dQuiet Hq.toSur Hh hch hnh hs hst body ⟨hA, isReg_sound hsnd _ hA⟩

/-- **A kept dynamic `stopTag` hint over a member of `RegGBT` is a member**
(the clue with `LOKSFH` and `NoBondH`, `+sound` of `%this` for the formula):
`surGBT_n11dKept` at the needs `lazy-from-reg`, which every product fits.
Nested spots are members at any depth. -/
theorem regGBT_n11dKept {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = true) (body : Noun) :
    RegGBT (S := S) (Map := Map) snd lib N env P (n3 (A 11) (C (A tag) fh) fq) (Nomm.n11d tag h q body) :=
  RegGBT.ofSur fun hA => surGBT_n11dKept Hq.toSur Hh hch hnh hs hst body
    ⟨hA, isReg_sound hsnd _ hA, by obtain ⟨r, rfl⟩ := hA; exact fun _ _ _ _ p _ => fitsS_lazyReg r p⟩

end KeptOps

/-! ## `[4 p]` and `[3 p]` at a `RegLike` goal -/

/-- A sure need asking one register, with an empty lock. -/
def RegLike (sur : Sure S) : Prop := ∃ k, sur.ned = Need.this k ∧ HoonSet.toList sur.lok = []

/-- `lazy-from-reg r` is `RegLike`. -/
theorem regLike_lazyReg (r : Nat) : RegLike (lazyReg r : Sure S) :=
  ⟨r, rfl, List.eq_nil_iff_forall_not_mem.mpr fun x hx => HoonSet.mem_empty x hx⟩

section Ops
variable {snd : Nomm → NeedOrd → Bool}

theorem SurGBT.mono {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    {Ap Ap' : Sure S → Prop} (hA : ∀ s, Ap s → Ap' s) (H : SurGBT (S := S) (Map := Map) snd lib N env P Ap' f nm) :
    SurGBT (S := S) (Map := Map) snd lib N env P Ap f nm := by
  intro sup sur th region g0 g1 nex hap
  exact H (hA _ hap)

/-- **`SurGBT RegLike` is in `RegGBT`** (`lazy-from-reg` is `RegLike`). -/
theorem SurGBT.toReg {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : SurGBT (S := S) (Map := Map) snd lib N env P RegLike f nm) :
    RegGBT (S := S) (Map := Map) snd lib N env P f nm :=
  RegGBT.ofSur (SurGBT.mono (fun s hs => by obtain ⟨r, rfl⟩ := hs; exact regLike_lazyReg r) H)

/-- `+collapse-lazy-atom` of a `this` need with an empty lock is `(r,
th.there)`, the state unchanged (the sure need has no look, no entry: the
walk visits only `th.there`, where the gate does nothing). -/
theorem collapseL_regLike {rg : Nat} {lok : S} (hl : HoonSet.toList lok = []) {th : Jmp} (hta : th.args = [])
    (g : Gen Map) (d0 : g.drop = false) :
    collapseLazyAtomL (S := S) ⟨ofSure ⟨Need.this rg, lok⟩, th⟩ g = some (some (rg, th.there), g) := by
  have hne : noneEquivalentL (ofSure (⟨Need.this rg, lok⟩ : Sure S)) = false := by
    rw [noneEquivalentL_ofSure]; simp [noneEquivalent]
  unfold collapseLazyAtomL
  simp only [hta, ne_eq, not_true_eq_false, if_false, hne, Bool.false_eq_true]
  simp [sureRequireLook, ofSure, hl, bind_apply, pure_apply, walkLazy, collapseGate]
  rfl

/-- Every noun fits a `this` need with an empty lock. -/
theorem fitsS_regLikeT {rg : Nat} {lok : S} (hl : HoonSet.toList lok = []) (x : Noun) :
    FitsS (⟨Need.this rg, lok⟩ : Sure S) x :=
  ⟨trivial, fun a ha => absurd ha (by rw [hl]; exact List.not_mem_nil)⟩

/-- **`+collapse-lazy-atom` of the goal `lazy-from-reg r`**: `(r, th.there)`,
the state unchanged (`collapseL_regLike`). -/
theorem collapseL_lazyReg {rg : Nat} {th : Jmp} (hta : th.args = []) (g : Gen Map) (d0 : g.drop = false) :
    collapseLazyAtomL (S := S) ⟨ofSure (lazyReg rg), th⟩ g = some (some (rg, th.there), g) :=
  collapseL_regLike toList_emptyR hta g d0

/-- **`[4 p]` under `%next (ofSure sur) th`, `sur` `RegLike`, over a member
of `RegGBT`** (`+collapse-lazy-atom` gives `(r, th.there)` and changes
nothing; the operand runs under `%next (lazy-from-reg a) (jmp0 o)` of a
fresh `a`, `o` the block `[inc a r] hop th`; `unaryGBT_ok`, whose block
writes the increment into `r` (an atom) or crashes (a cell)). -/
theorem surGBT_four {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (Sp : RegGBT (S := S) (Map := Map) snd lib N env P fb p) (M : MinkC4 lib P f fb) :
    SurGBT (S := S) (Map := Map) snd lib N env P RegLike f (Nomm.n4 p) := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨rg, hk, hl⟩ := hA
  rcases sur with ⟨ned, lok⟩
  simp only at hk hl
  subst hk
  have hr0 : rg < g0.re := (hsl rg rfl).1
  have hc0 : HoonMap.get g0.cond rg = Option.none := (hsl rg rfl).2
  rw [runLCH_n4_next] at hr
  simp only [bind_apply, collapseL_regLike hl hta g0 d0, Option.bind_some, collPick, pure_apply, re_apply,
    emit_apply] at hr
  rw [jmp0_there hta] at hr
  have GU : GrowU g0 ({ g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩) :=
    ((grow_re g0).trans (grow_emit (g := { g0 with re := g0.re + 1 }) (jumpsBelow_hop th1 th2))).toU hu
  have RG := Sp (by simp only [emitted_bo]; omega) (by simpa [emitted_drop] using d0) (GU.up hu) (hcl.growU GU)
    (CondFresh.below (condFresh_of_eq (g0 := g0)
      (g1 := { g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩)
      (by simp only [emitted_re]; omega) rfl) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0, emitted_bo]; omega) rfl (by simp [emitted_re])
    (by simp only [Gen.emitted]; exact condBelow_none hcb (Nat.le_refl _)) hr
  have hfin : ∀ P : Nat → Prop, FinIn P (Termin.hop th) := fun P x hx => by rw [hta] at hx; cases hx
  have KA : KeepsA (fun r => HoonMap.get g0.cond r = Option.none) g0
      ({ g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩) :=
    (keepsA_reg _ g0 _ (by romega)).trans (keepsA_emitted d0 (blobIn_one (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact condBelow_none hcb (by romega)
      · exact hc0) (hfin _)))
  have KB : Keeps g0 ({ g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩) :=
    (keeps_reg g0 _ (by romega)).trans (keeps_emitted d0 (blobIn_one (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> romega) (hfin _)))
  refine unaryGBT_ok M ((ext_re _).trans (ext_emit _ _)) GU rfl
    ⟨Nat.le_refl _, by simp [emitted_re]⟩ (by simp [emitted_bo]) (fresh_emitted (by simpa using d0) rfl rfl) RG
    (fix_of_keeps (gs := g0) rfl KA KB) ?_
  intro c hc σ Inv ν O gul st regs t tm x hI htr hx
  have hb := emitted_get' (by simpa using d0) (hc _ (by simp) (by simp [emitted_bo]))
  have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
  cases x with
  | atom n =>
    rw [show [Pole.inc _ _] = [Pole.inc _ _] ++ [] from rfl, runs_inc hx] at hj
    refine ⟨fun _ => ⟨st, store rg (A (n + 1)) regs, hI, Needs.le_refl _, read_store_eq _ _ _, fun y hy => ?_, ?_⟩,
      fun hf => absurd (fitsS_regLikeT hl _) hf⟩
    · exact read_store_ne (fun e => hy.2 e) _ _
    · rw [hj, execBlob_hop]
  | cell u v =>
    rw [show [Pole.inc _ _] = [Pole.inc _ _] ++ [] from rfl, crashes_inc hx] at hj
    exact ⟨Tone.two t, st, hI, Needs.le_refl _, hj, ToneRel.two htr⟩

/-- **`[3 p]` under `%next (ofSure sur) th`, `sur` `RegLike`, over a member
of `RegGBT`** (`+collapse-lazy-atom` gives `(r, th.there)`, `+forl r
th.there` the two blocks that write `0` or `1` into `r` and hop to `th`,
the `%clq` block at `o` tests the operand's register; `unaryGTBT_ok` with
`wutTone`). -/
theorem surGBT_three {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (Sp : RegGBT (S := S) (Map := Map) snd lib N env P fb p) (M : MinkC3 lib P f fb) :
    SurGBT (S := S) (Map := Map) snd lib N env P RegLike f (Nomm.n3 p) := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨rg, hk, hl⟩ := hA
  rcases sur with ⟨ned, lok⟩
  simp only at hk hl
  subst hk
  have hr0 : rg < g0.re := (hsl rg rfl).1
  have hc0 : HoonMap.get g0.cond rg = Option.none := (hsl rg rfl).2
  have hne : noneEquivalentL (ofSure (⟨Need.this rg, lok⟩ : Sure S)) = false := by
    rw [noneEquivalentL_ofSure]; simp [noneEquivalent]
  rw [runLCH_n3_next, hne] at hr
  simp only [Bool.false_eq_true, if_false, bind_apply, collapseL_regLike hl hta g0 d0, Option.bind_some] at hr
  obtain ⟨⟨⟨z, o'⟩, g2⟩, hf, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨E2, re2, bo2, F⟩ := forl_ok hf hr0
  have Fd := forl_down hf th1 th2 (by omega)
  have c2 : g2.cond = g0.cond := (kc_forl rg th.there).keep g0 _ g2 hf
  have d2 : g2.drop = false := E2.2.2.1.trans d0
  simp only [re_apply, emit_apply, Option.bind_some] at hr
  have G : Grow g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩) :=
    Fd.1.trans ((grow_re _).trans (grow_emit (jumpsBelow_two rfl Fd.2.1 Fd.2.2)))
  have GU := G.toU hu
  have RG := Sp (by simp only [emitted_bo]; omega) (by simpa [emitted_drop] using d2) (GU.up hu) (hcl.growU GU)
    (CondFresh.below (condFresh_of_eq (g0 := g0)
      (g1 := { g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩)
      (by simp only [emitted_re]; omega) c2) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0, emitted_bo]; omega) rfl (by simp [emitted_re])
    (by simp only [Gen.emitted]; rw [c2]; exact condBelow_none hcb (by omega)) hr
  have KA : KeepsA (fun r => HoonMap.get g0.cond r = Option.none) g0
      ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩) :=
    (keepsA_forl d0 hc0 (fun x hx => condBelow_none hcb hx) hf).trans ((keepsA_reg _ g2 _ (Nat.le_succ _)).trans
      (keepsA_emitted d2 (blobIn_fin ⟨condBelow_none hcb (by omega), jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)))
  have KB : Keeps g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩) :=
    (keeps_forl d0 hr0 hf).trans ((keeps_reg g2 _ (Nat.le_succ _)).trans (keeps_emitted d2
      (blobIn_fin ⟨Nat.lt_succ_self _, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)))
  refine unaryGTBT_ok (T := fun _ => wutTone) wutTone_keep M.fwd M.bwd (E2.trans ((ext_re _).trans (ext_emit _ _)))
    GU (by simp only [Gen.emitted]; exact c2) ⟨by omega, by simp [emitted_re]⟩ (by simp [emitted_bo])
    (fresh_emitted (by simpa using d2) rfl rfl) RG (fix_of_keeps (gs := g0) (by omega) KA KB) ?_
  intro c hc σ Inv ν O gul st regs t tm x hI htr hx
  have hb := emitted_get' (by simpa using d2) (hc _ (by show g0.bo ≤ g2.bo; omega) (by simp [emitted_bo]))
  have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
  rw [execBlob_clq, hx, Option.bind_some] at hj
  have F' := F d0 c (hc.left E2 ((ext_re _).trans (ext_emit _ _))) lib σ O st regs t gul
  rw [jmp0_there hta] at F'
  have hk : ∀ y, Keep g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩)
      (CGoal.next (⟨Need.this rg, lok⟩ : Sure S) th) y → ∀ (k : Nat) (v w : Noun), (k = g0.re ∨ k = g0.re + 1) →
      SkaModel.read y (store rg v (store k w regs)) = SkaModel.read y regs := fun y hy k v w hk' => by
    have h1 : y ≠ rg := fun e => hy.2 e
    have h2 : y ≠ k := fun e => by
      have := hy.1; simp only [emitted_re] at this; rcases hk' with rfl | rfl <;> omega
    rw [read_store_ne h1, read_store_ne h2]
  cases x with
  | atom n =>
    refine ⟨fun _ => ⟨st, _, hI, Needs.le_refl _, read_store_eq _ _ _, fun y hy => hk y hy _ _ _ (Or.inr rfl),
      hj.trans F'.2⟩, fun hf => absurd (fitsS_regLikeT hl _) hf⟩
  | cell u v =>
    refine ⟨fun _ => ⟨st, _, hI, Needs.le_refl _, read_store_eq _ _ _, fun y hy => hk y hy _ _ _ (Or.inl rfl),
      hj.trans F'.1⟩, fun hf => absurd (fitsS_regLikeT hl _) hf⟩

/-- **`[4 p]` under `%next (lazy-from-reg r) th` over a member of `RegGBT`
is a member** (`surGBT_four` at `lazy-from-reg r`, which is `RegLike`). -/
theorem regGBT_four {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (Sp : RegGBT (S := S) (Map := Map) snd lib N env P fb p) (M : MinkC4 lib P f fb) :
    RegGBT (S := S) (Map := Map) snd lib N env P f (Nomm.n4 p) :=
  SurGBT.toReg (surGBT_four Sp M)

/-- **`[3 p]` under `%next (lazy-from-reg r) th` over a member of `RegGBT`
is a member** (`surGBT_three` at `lazy-from-reg r`). -/
theorem regGBT_three {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (Sp : RegGBT (S := S) (Map := Map) snd lib N env P fb p) (M : MinkC3 lib P f fb) :
    RegGBT (S := S) (Map := Map) snd lib N env P f (Nomm.n3 p) :=
  SurGBT.toReg (surGBT_three Sp M)

end Ops

/-- **Every run under `%done`** from a state as the top gives, gives `RunOKGBT`. -/
def DoneG (lib : Lib) (N : Needs) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (P : Noun → Prop) (f : Noun)
    (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLCH env snd true sup nm CGoalL.done region g0 = some (nex, g1) →
    RunOKGBT lib N P f (CGoal.done : CGoal S) g0 g1 nex

/-- **The run under `%done` is the block `[don re]`, then the run under
`%next (lazy-from-reg re)` into it** (the cases that begin with
`+simple-next`). -/
def DoneNext (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (sup : Option Nomm) (region : List Nat) (g0 : Gen Map),
    (runLCH env snd true sup nm CGoalL.done region g0 : Option (NextL S × Gen Map)) =
      runLCH env snd true sup nm (CGoalL.next (ofSure (lazyReg g0.re)) (jmp0 g0.bo)) region
        ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩)

section Top
variable {snd : Nomm → NeedOrd → Bool}

/-- **`RegGBT` and `DoneNext` give `DoneG`**: the block `[don re]`, then the
run under `%next (lazy-from-reg re)` into it (`runOKGBT_done`).
`n11dQuiet_doneR`, `n11dKept_doneR`, `ten_doneS` are its instances. -/
theorem doneG_of_next {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : RegGBT (S := S) (Map := Map) snd lib N env P f nm) (hD : DoneNext (S := S) (Map := Map) env snd nm) :
    DoneG (S := S) (Map := Map) lib N env snd P f nm := by
  intro sup region g0 g1 nex b0 d0 hu hcl hcb hr
  rw [hD] at hr
  have G1 : GrowU ({ g0 with re := g0.re + 1 } : Gen Map)
      ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩) :=
    growU_emit (g := { g0 with re := g0.re + 1 }) (b := ⟨[], [], Termin.don g0.re⟩)
      (fun j hj => by simp [finJumps] at hj) hu
  have GA := (growU_re g0 _).trans G1
  have R := H (by simp [Gen.emitted]) (by simpa [Gen.emitted] using d0) (GA.up hu)
    (hcl.growU GA) (fun k hk => by have := hcb k hk; simp only [Gen.emitted] at this ⊢; omega)
    (by simp only [jmp0]; omega) (by simp only [jmp0, Gen.emitted]; omega) rfl (by simp [Gen.emitted])
    (by simp only [Gen.emitted]; exact condBelow_none hcb (Nat.le_refl _)) hr
  exact runOKGBT_done hu hcb (by rw [R.ext.2.2.2 _ (by simp [Gen.emitted])]; exact hk_emitted_self d0 _) R

theorem doneNext_n11d (env : CallEnv) {tag : Nat} (hs : hintDynamic tag = true) (h q : Nomm) (body : Noun) :
    DoneNext (S := S) (Map := Map) env snd (Nomm.n11d tag h q body) :=
  fun sup region g0 => runLCH_n11d_done_next hs sup region g0

/-- **A quiet kept dynamic tag under `%done`** (`doneG_of_next`). -/
theorem n11dQuiet_doneR {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = false) (body : Noun)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0) (hcl : Clear g0) (hcb : CondBelow g0)
    (hr : runLCH env snd true sup (Nomm.n11d tag h q body) CGoalL.done region g0 = some (nex, g1)) :
    RunOKGBT lib N P (n3 (A 11) (C (A tag) fh) fq) (CGoal.done : CGoal S) g0 g1 nex :=
  doneG_of_next (regGBT_n11dQuiet Hq hsnd Hh hch hnh hs hst body) (doneNext_n11d env hs h q body)
    b0 d0 hu hcl hcb hr

/-- **The contract of a quiet kept dynamic tag at the top**, both halves,
traces included. -/
theorem finishLUCH_contractN11dQuietR (lib : Lib) {env : CallEnv} {N : Needs} {P : Noun → Prop} {fh fq : Noun}
    {h q : Nomm} (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = false) (body : Noun) {c : Straight Map}
    (hc : finishLUCH (S := S) env snd (Nomm.n11d tag h q body) = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s →
      ContractFwd lib N s (n3 (A 11) (C (A tag) fh) fq) [s] c ∧
        ContractBwd lib N s (n3 (A 11) (C (A tag) fh) fq) [s] c :=
  finishLUCH_contractGBT lib N (fun hr => n11dQuiet_doneR Hq hsnd Hh hch hnh hs hst body (by simp [gen0]) rfl
    upBelow_gen0 clear_gen0 condBelow_gen0 hr) hc

/-- **A kept dynamic `stopTag` hint over a member of `RegGBT`, under
`%done`** (`doneG_of_next` over `regGBT_n11dKept`).  The formula may
itself be a kept hint (nested spots). -/
theorem n11dKept_doneR {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = true) (body : Noun)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0) (hcl : Clear g0) (hcb : CondBelow g0)
    (hr : runLCH env snd true sup (Nomm.n11d tag h q body) CGoalL.done region g0 = some (nex, g1)) :
    RunOKGBT lib N P (n3 (A 11) (C (A tag) fh) fq) (CGoal.done : CGoal S) g0 g1 nex :=
  doneG_of_next (regGBT_n11dKept Hq hsnd Hh hch hnh hs hst body) (doneNext_n11d env hs h q body)
    b0 d0 hu hcl hcb hr

/-- **The contract of a kept dynamic `stopTag` hint over a member of
`RegGBT` at the top**: both halves, traces included. -/
theorem finishLUCH_contractN11dKeptR (lib : Lib) {env : CallEnv} {N : Needs} {P : Noun → Prop} {fh fq : Noun}
    {h q : Nomm} (Hq : RegGBT (S := S) (Map := Map) snd lib N env P fq q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = true) (body : Noun) {c : Straight Map}
    (hc : finishLUCH (S := S) env snd (Nomm.n11d tag h q body) = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s →
      ContractFwd lib N s (n3 (A 11) (C (A tag) fh) fq) [s] c ∧
        ContractBwd lib N s (n3 (A 11) (C (A tag) fh) fq) [s] c :=
  finishLUCH_contractGBT lib N (fun hr => n11dKept_doneR Hq hsnd Hh hch hnh hs hst body (by simp [gen0]) rfl
    upBelow_gen0 clear_gen0 condBelow_gen0 hr) hc

end Top

end Comp
end SkaModel
end Formalization
