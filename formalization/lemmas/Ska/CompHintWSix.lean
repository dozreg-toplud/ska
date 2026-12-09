import lemmas.Ska.CompHintClsSound
import lemmas.Ska.CompSixLSClass
import lemmas.Ska.CompDirectMEq

/-!
# `%6` at the top of hinted code (README Gaps 24)

`+run` on `[6 c a b]` under `%done` (`runLCH`, the case `n6` with a goal
that is not `%next`): both branches run under `%done`, then the blocks `yes`
and `nuh`, `+past-fork` (with a test `+hinted` `|` the fork is left as it
is), the test under `%pick yes nuh`, `+copy` with the fork (the fork not
big: a bound on the branches' entries).

* `SixTopD`: every run under `%done` meets `RunOKGBT` and has at most `k`
  entries; `SixTopD.toDoneG`, `sixTopD_of_doneG` (a bound given), and
  `sixTopD_of_next` (`RegGBT`, `DoneNext`, `ShapeH IsReg k`: the bound of
  the `%next` run behind the block `[don re]`).
* `runLCH_sixTop_apart`: the run taken apart (the text of
  `runLCM_six_done_apartW`, the plain fork only).
* **`sixTopD_six`**: `[6 c a b]` under `%done`, the test in `PickD` (no
  hint, no direct call, `+hinted` `|`), the branches in `SixTopD`
  (`six_doneQ` at every trace, `CompSixLSWrap.lean`); **`doneG_sixTop`**:
  its `DoneG`.
* `sixTopLeafB`: a decidable class of pure leaves (`[0 a]`, `[1 k]`, `%3`,
  `%4`, `%5`, a cons), with `sixTopLeafB_sound`; a branch of it is in
  `SixTopD` with the bound `0` (`sixTopD_leaf`), a test of it (no `[0 0]`)
  in `PickD` (`pickD_sixTopLeaf`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **Runs under `%done` with a bound on the entries of the result.** -/
abbrev SixTopD (lib : Lib) (N : Needs) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (P : Noun → Prop) (f : Noun)
    (nm : Nomm) (k : Nat) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLCH env snd true sup nm (CGoalL.done : CGoalL S) region g0 = some (nex, g1) →
    RunOKGBT lib N P f (CGoal.done : CGoal S) g0 g1 nex ∧ (entries nex.laz).length ≤ k

section
variable {lib : Lib} {N : Needs} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {P : Noun → Prop} {f : Noun}
  {nm : Nomm} {k : Nat}

theorem SixTopD.toDoneG (H : SixTopD (S := S) (Map := Map) lib N env snd P f nm k) :
    DoneG (S := S) (Map := Map) lib N env snd P f nm :=
  fun b0 d0 hu hcl hcb hr => (H b0 d0 hu hcl hcb hr).1

/-- `DoneG` with a bound on the entries of every run under `%done`. -/
theorem sixTopD_of_doneG (H : DoneG (S := S) (Map := Map) lib N env snd P f nm)
    (hk : ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}, g0.drop = false →
      runLCH env snd true sup nm (CGoalL.done : CGoalL S) region g0 = some (nex, g1) → (entries nex.laz).length ≤ k) :
    SixTopD (S := S) (Map := Map) lib N env snd P f nm k :=
  fun b0 d0 hu hcl hcb hr => ⟨H b0 d0 hu hcl hcb hr, hk d0 hr⟩

/-- **A run under `%done` that is the block `[don re]` then the run under
`%next (lazy-from-reg re)`**: `RegGBT` gives the run, `ShapeH IsReg k` the
bound. -/
theorem sixTopD_of_next (H : RegGBT (S := S) (Map := Map) snd lib N env P f nm)
    (hD : DoneNext (S := S) (Map := Map) env snd nm) (hS : ShapeH (S := S) (Map := Map) snd env IsReg nm k) :
    SixTopD (S := S) (Map := Map) lib N env snd P f nm k := by
  refine sixTopD_of_doneG (doneG_of_next H hD) (fun {sup region g0 g1 nex} d0 hr => ?_)
  rw [hD] at hr
  exact (hS ⟨g0.re, rfl⟩ (by simpa [Gen.emitted] using d0) rfl hr).2.2

end

/-! ## The run taken apart -/

/-- **`[6 c a b]` under `%done` taken apart**, the test `+hinted` `|` (the
fork left as it is): the text of `runLCM_six_done_apartW`. -/
theorem runLCH_sixTop_apart (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) {c a b : Nomm}
    (hcfk : hinted env.cod c = some false) {region : List Nat} {g0 g4 : Gen Map} {nex : NextL S}
    (h : runLCH env snd true sup (Nomm.n6 c a b) (CGoalL.done : CGoalL S) region g0 = some (nex, g4)) :
    ∃ (x1 x0 xc : NextL S) (g1 g2 g3 : Gen Map),
      runLCH env snd true sup b CGoalL.done region g0 = some (x1, g1) ∧
      runLCH env snd true sup a CGoalL.done region g1 = some (x0, g2) ∧
      x0.th.args = [] ∧ x1.th.args = [] ∧
      runLCH env snd true sup c (CGoalL.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1))) region (sixGenL g2 x0.th x1.th region) =
        some (xc, g3) ∧
      (lazyBig (mk (Sure.bunt : Sure S) [((g2.bo, x0.laz), (g2.bo + 1, x1.laz))] []) = false →
        copyL xc (mk (Sure.bunt : Sure S) [((g2.bo, x0.laz), (g2.bo + 1, x1.laz))] []) g3 = some (nex, g4)) := by
  simp only [runLCH, runLCHG, runLCX] at h
  obtain ⟨x1, g1, h1, h⟩ := bind_some h
  obtain ⟨x0, g2, h2, h⟩ := bind_some h
  simp only [bind_apply, emit_apply, setTag_apply, Option.bind_some] at h
  by_cases a0' : x0.th.args ≠ []
  · simp [a0'] at h
  have a0 : x0.th.args = [] := by simpa using a0'
  by_cases a1' : x1.th.args ≠ []
  · simp [a0, a1'] at h
  have a1 : x1.th.args = [] := by simpa using a1'
  simp only [a0, a1, ne_eq, not_true_eq_false, if_false] at h
  obtain ⟨lz, gl, hl, h⟩ := bind_some h
  simp only [liftO] at hl
  obtain ⟨lz', hpf, e⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨xc, g3, h3, h⟩ := bind_some h
  have hlz : lz' = mk (Sure.bunt : Sure S) [((g2.bo, x0.laz), (g2.bo + 1, x1.laz))] [] := by
    unfold pastFork at hpf
    rw [hcfk] at hpf
    simp only [Option.some.injEq] at hpf
    rw [← hpf]
    simp only [emitted_bo]
  subst hlz
  refine ⟨x1, x0, xc, g1, g2, g3, h1, h2, a0, a1, h3, fun hbig => ?_⟩
  have hcond : (!(lazyBig (softLess noSoft (mk (Sure.bunt : Sure S) [((g2.bo, x0.laz), (g2.bo + 1, x1.laz))] [])))) =
      true := by
    rw [softLess_noSoft, hbig]; rfl
  rw [if_pos hcond] at h
  exact h

/-- `omega` after reducing the projections of the states. -/
local macro "romega" : tactic =>
  `(tactic| first | omega | (simp only [emitted_re, emitted_bo] at *; omega) | (dsimp only at *; omega))

/-! ## `[6 c a b]` under `%done` -/

/-- **`[6 c a b]` under `%done` in hinted code**: the test in `PickD`
(no hint, no direct call, `+hinted` `|`, so the fork is plain), the
branches in `SixTopD` (any hinted code whose `%done` runs meet `RunOKGBT`,
their entries bounded so that the fork is not big).  `six_doneQ` at every
trace, on the real result. -/
theorem sixTopD_six (lib : Lib) {N : Needs} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {P : Noun → Prop}
    {fc fa fb : Noun} {c a b : Nomm} {kc ka kb : Nat}
    (Hc : PickD (S := S) (Map := Map) lib N env P fc c kc)
    (hch : c.noHint = true) (hcd : c.noDirect = true) (hcfk : hinted env.cod c = some false)
    (Ha : SixTopD (S := S) (Map := Map) lib N env snd P fa a ka)
    (Hb : SixTopD (S := S) (Map := Map) lib N env snd P fb b kb) (hk : ka + kb + 5 ≤ lazyMax) :
    SixTopD (S := S) (Map := Map) lib N env snd P (n4 (A 6) fc fa fb) (Nomm.n6 c a b) (kc + ka + kb + 4) := by
  intro sup region g0 g4 nex b0 d0 hu hcl0 hcb0 h
  obtain ⟨x1, x0, xc, g1, g2, g3, h1, h2, hx0a, hx1a, h3, hrest⟩ := runLCH_sixTop_apart env snd sup hcfk h
  rw [runLCH_eq env snd true c hch, runLCM_true env hcd] at h3
  obtain ⟨Rb, sb⟩ := Hb b0 d0 hu hcl0 hcb0 h1
  obtain ⟨Ra, sa⟩ := Ha (Nat.le_trans b0 Rb.ext.2.1) (Rb.ext.2.2.1.trans d0) (Rb.grow.up hu)
    (hcl0.growU Rb.grow) (Rb.cfr.below hcb0) h2
  obtain ⟨rfl, hn, -, R⟩ := six_doneQ lib b0 d0 hu hcl0 hcb0 hx0a hx1a Rb rfl Ra rfl
    (fun a b c d e f => Hc (jmp0 g2.bo) (jmp0 (g2.bo + 1)) rfl rfl a b c d e f h3) sa sb (by omega) hrest
  exact ⟨R, by omega⟩

/-- **`[6 c a b]` under `%done` in `DoneG`** (`sixTopD_six`). -/
theorem doneG_sixTop (lib : Lib) {N : Needs} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {P : Noun → Prop}
    {fc fa fb : Noun} {c a b : Nomm} {kc ka kb : Nat}
    (Hc : PickD (S := S) (Map := Map) lib N env P fc c kc)
    (hch : c.noHint = true) (hcd : c.noDirect = true) (hcfk : hinted env.cod c = some false)
    (Ha : SixTopD (S := S) (Map := Map) lib N env snd P fa a ka)
    (Hb : SixTopD (S := S) (Map := Map) lib N env snd P fb b kb) (hk : ka + kb + 5 ≤ lazyMax) :
    DoneG (S := S) (Map := Map) lib N env snd P (n4 (A 6) fc fa fb) (Nomm.n6 c a b) :=
  SixTopD.toDoneG (sixTopD_six lib Hc hch hcd hcfk Ha Hb hk)

/-! ## Pure leaves: branches and tests -/

/-- The formula of a pure leaf (`[0 a]`, `[1 k]`, `%3`, `%4`, `%5`, a cons);
with `t` the axes are not `0` (a test: `FragX`). -/
def sixTopFol (t : Bool) : Nomm → Option Noun
  | Nomm.n0 a => if t = false ∨ 1 ≤ a then some (slot a) else Option.none
  | Nomm.n1 k => some (quote k)
  | Nomm.n3 p => (sixTopFol t p).map (n2 (A 3))
  | Nomm.n4 p => (sixTopFol t p).map (n2 (A 4))
  | Nomm.n5 p q =>
      match sixTopFol t p, sixTopFol t q with
      | some b, some c => some (n3 (A 5) b c)
      | _, _ => Option.none
  | Nomm.cons p q =>
      match sixTopFol t p, sixTopFol t q with
      | some (Noun.cell a1 a2), some c => some (C (C a1 a2) c)
      | _, _ => Option.none
  | _ => Option.none

/-- **The check of a pure leaf**: `f` is the formula of `nm`. -/
def sixTopLeafB (t : Bool) (f : Noun) (nm : Nomm) : Bool := sixTopFol t nm == some f

theorem sixTopFol_sound (t : Bool) : ∀ (nm : Nomm) (f : Noun), sixTopFol t nm = some f →
    (∃ x, CallTreeA x f nm) ∧ nm.pure = true ∧ noSix nm = true ∧ nm.noHint = true ∧ nm.noDirect = true ∧
      (t = true → FragX (S := S) nm)
  | Nomm.n0 a, f, h => by
    simp only [sixTopFol] at h
    split at h
    · rename_i ha
      cases h
      exact ⟨⟨_, CallTreeA.n0 a⟩, rfl, rfl, rfl, rfl, fun ht => fragX_n0 (by subst ht; simpa using ha)⟩
    · cases h
  | Nomm.n1 k, f, h => by
    simp only [sixTopFol, Option.some.injEq] at h
    subst h
    exact ⟨⟨_, CallTreeA.n1 k⟩, rfl, rfl, rfl, rfl, fun _ => FragX.frag (nm := Nomm.n1 k) fun _ => trivial⟩
  | Nomm.n3 p, f, h => by
    simp only [sixTopFol] at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨x, hx⟩, hp, h6, hh, hd, hf⟩ := sixTopFol_sound t p b hb
    exact ⟨⟨_, CallTreeA.three hx⟩, hp, h6, hh, hd, fun ht => FragX.three (hf ht)⟩
  | Nomm.n4 p, f, h => by
    simp only [sixTopFol] at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨x, hx⟩, hp, h6, hh, hd, hf⟩ := sixTopFol_sound t p b hb
    exact ⟨⟨_, CallTreeA.four hx⟩, hp, h6, hh, hd, fun ht => FragX.four (hf ht)⟩
  | Nomm.n5 p q, f, h => by
    simp only [sixTopFol] at h
    split at h
    · rename_i b c hb hc
      cases h
      obtain ⟨⟨x, hx⟩, hp, h6, hh, hd, hf⟩ := sixTopFol_sound t p b hb
      obtain ⟨⟨y, hy⟩, hp', h6', hh', hd', hf'⟩ := sixTopFol_sound t q c hc
      exact ⟨⟨_, CallTreeA.five hx hy⟩, by simp [Nomm.pure, hp, hp'], by simp [noSix, h6, h6'],
        by simp [Nomm.noHint, hh, hh'], by simp [Nomm.noDirect, hd, hd'], fun ht => FragX.five (hf ht) (hf' ht)⟩
    · cases h
  | Nomm.cons p q, f, h => by
    simp only [sixTopFol] at h
    split at h
    · rename_i a1 a2 c hb hc
      cases h
      obtain ⟨⟨x, hx⟩, hp, h6, hh, hd, hf⟩ := sixTopFol_sound t p _ hb
      obtain ⟨⟨y, hy⟩, hp', h6', hh', hd', hf'⟩ := sixTopFol_sound t q c hc
      exact ⟨⟨_, CallTreeA.cons hx hy⟩, by simp [Nomm.pure, hp, hp'], by simp [noSix, h6, h6'],
        by simp [Nomm.noHint, hh, hh'], by simp [Nomm.noDirect, hd, hd'], fun ht => FragX.cons (hf ht) (hf' ht)⟩
    · cases h
  | Nomm.n2 _ _ _, f, h => by simp [sixTopFol] at h
  | Nomm.n6 _ _ _, f, h => by simp [sixTopFol] at h
  | Nomm.n7 _ _, f, h => by simp [sixTopFol] at h
  | Nomm.n10 _ _ _, f, h => by simp [sixTopFol] at h
  | Nomm.n11s _ _ _, f, h => by simp [sixTopFol] at h
  | Nomm.n11d _ _ _ _, f, h => by simp [sixTopFol] at h
  | Nomm.n12 _ _, f, h => by simp [sixTopFol] at h
  | Nomm.mean _ _ _ _ _, f, h => by simp [sixTopFol] at h

theorem sixTopLeafB_sound {t : Bool} {f : Noun} {nm : Nomm} (h : sixTopLeafB t f nm = true) :
    (∃ x, CallTreeA x f nm) ∧ nm.pure = true ∧ noSix nm = true ∧ nm.noHint = true ∧ nm.noDirect = true ∧
      (t = true → FragX (S := S) nm) :=
  sixTopFol_sound t nm f (by simpa [sixTopLeafB] using h)

/-- **A pure leaf as a branch**: `SixTopD` with the bound `0`
(`sixD_of_callTreeA` on `runLC`, `runLCH_eq`, `runLCM_true`). -/
theorem sixTopD_leaf (lib : Lib) {N : Needs} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (P : Noun → Prop)
    {t : Bool} {f : Noun} {nm : Nomm} (h : sixTopLeafB t f nm = true) :
    SixTopD (S := S) (Map := Map) lib N env snd P f nm 0 := by
  obtain ⟨⟨x, hA⟩, hp, h6, hh, hd, -⟩ := sixTopLeafB_sound (S := S) h
  intro sup region g0 g1 nex b0 d0 hu hcl hcb hr
  rw [runLCH_eq env snd true nm hh, runLCM_true env hd] at hr
  obtain ⟨R, hk⟩ := sixD_of_callTreeA (S := S) (Map := Map) lib (N := N) env hA (NoEntF.pure hp h6) P
    b0 d0 hu hcl hcb hr
  exact ⟨R.toT, hk⟩

/-- **A pure leaf with no `[0 0]` as a test**: `PickD` with the bound `0`
(`SixTest.pure`, `sixTest_pickD`), no hint, no direct call, `+hinted` `|`. -/
theorem pickD_sixTopLeaf (lib : Lib) {N : Needs} (env : CallEnv) (P : Noun → Prop) {fc : Noun} {c : Nomm}
    (h : sixTopLeafB true fc c = true) :
    PickD (S := S) (Map := Map) lib N env P fc c 0 ∧ c.noHint = true ∧ c.noDirect = true ∧
      ∀ cod, hinted cod c = some false := by
  obtain ⟨⟨x, hA⟩, hp, h6, hh, hd, hf⟩ := sixTopLeafB_sound (S := S) h
  exact ⟨sixTest_pickD lib env P (SixTest.pure (hf rfl) hA hp), hh, hd, fun cod => hinted_pure cod c hp⟩

-- the real tests and branches
example : sixTopLeafB true (n3 (A 5) (slot 1) (quote (A 0))) (Nomm.n5 (Nomm.n0 1) (Nomm.n1 (A 0))) = true := by decide
example : sixTopLeafB true (n3 (A 5) (slot 30) (n2 (A 4) (slot 6)))
    (Nomm.n5 (Nomm.n0 30) (Nomm.n4 (Nomm.n0 6))) = true := by decide
example : sixTopLeafB false (slot 0) (Nomm.n0 0) = true := by decide

end Comp
end SkaModel
end Formalization
