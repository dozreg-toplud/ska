import lemmas.RunS.RunSeven

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at the hints `[%11 p q]` (Hoon lines 4267 to 4302)

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 6.

```
  [%11 *]
::  preserve order of static hints wrt to lazy cons disassembly
::  wrap with %lazy-bound to prevent lazy-cons disassembly
::  from getting in between hint prologue/epilogue
::
?@  p.nomm
  ?.  ?=(hint-static p.nomm)  $(nomm q.nomm)
  ...
?.  ?=(hint-dynamic p.p.nomm)
  =^  fol-next  gen  $(nomm q.nomm)
  ?:  (safe-nomm q.p.nomm)  [fol-next gen]
  ...
```

This file holds the forms of the case that emit no op of their own:

* **(HINT-PLAIN)** `[%11 tag q]` with `tag` not in `$hint-static`: the code is the code of `q` (line 4274);
* **(HINT-SAFE)** `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `(safe-nomm h)`: the code is the code
  of `q`, and the hint formula `h` is not run at all (line 4283).  This takes **(SAFE)**: a nomm that
  `+safe-nomm` accepts returns on every subject (`safeNomm_zero`, proved here from the model of the plain
  interpreter), so the plain interpreter, which does run `h`, goes on to `q`; and it takes that a tag which keeps
  a frame of the trace (`stopTag`) is in `$hint-dynamic` (`stopTag_dynamic`), so the trace of `q` is the trace
  of the hint.

Both are one transfer, `LawA.sameAs`: a nomm that the plain interpreter runs as it runs `q`, that fits where `q`
fits and that is `+hinted` when `q` is, has the law of `q` for the code of `q`.

Contents: `LawA.sameAs`, `annot_hintS`, `annot_hintD`, `Fits.hintS`, `Fits.hintD`, `safeNomm_zero`,
`stopTag_dynamic`, `runLCS2_hintPlain`, `runH_hintPlain`, `runLCS2_hintSafe`, `runH_hintSafe`, `law_hintPlain`,
`law_hintPlain_H`, `law_hintSafe`, `law_hintSafe_H`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. A nomm that is run as another -/

/-- Two outcomes that are the same up to the content of mean frames return together. -/
theorem blur_isSomeL {a b : Option Tone} (h : RunSpec.blur a = RunSpec.blur b) (hb : b.isSome = true) :
    a.isSome = true := by
  cases a with
  | some _ => rfl
  | none => cases b with
    | none => cases hb
    | some tb => cases tb <;> simp [RunSpec.blur] at h

/-- Two outcomes that are the same up to the content of mean frames, each followed by the same continuation of
its product, are the same up to that content. -/
theorem blur_kont {a b : Option Tone} (K : Noun → Option Tone) : RunSpec.blur a = RunSpec.blur b →
    RunSpec.blur (match a with
      | some (Tone.zero v) => K v
      | x => x) =
    RunSpec.blur (match b with
      | some (Tone.zero v) => K v
      | x => x) := by
  intro h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb => cases tb <;> simp [RunSpec.blur] at h
  | some ta =>
    cases b with
    | none => cases ta <;> simp [RunSpec.blur] at h
    | some tb =>
      cases ta <;> cases tb <;> simp only [RunSpec.blur, Option.some.injEq, Tone.zero.injEq, Tone.one.injEq,
        Tone.two.injEq, reduceCtorEq] at h
      · subst h; rfl
      · subst h; rfl
      · show some (Tone.two (List.map blurF _)) = some (Tone.two (List.map blurF _))
        rw [h]

/-- **A nomm `nm` whose code is the code of `q` has the law of `q`**, when the plain interpreter runs `nm` as it
runs `q` (with some fuel, in the same trace, wherever `nm` returns anything), `nm` fits only where `q` fits,
and `nm` is `+hinted` when `q` is. -/
theorem LawA.sameAs {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {sup : Option Nomm} {nm q : Nomm}
    (hF : ∀ subj, Fits (gul := gul) code nm subj → Fits (gul := gul) code q subj)
    (hH : hinted env.cod nm = some false → hinted env.cod q = some false)
    (hS : ∀ {σ : Type} (O : Oracle σ) (n k : Nat), OracleAtA O ans gul code env n k → ∀ t s,
      (nommA libT gul ans n t s nm).isSome = true →
      ∃ m, m ≤ n ∧ RunSpec.blur (nommA libT gul ans m t s q) = RunSpec.blur (nommA libT gul ans n t s nm))
    (h : LawA ans gul G pre run env code sup q) : LawA ans gul G pre run env code sup nm := by
  refine ⟨?_, ?_⟩
  · intro goal region sa sb nex hr hflat hpre hok hG hst
    obtain ⟨a, b, c, d⟩ := h.flat goal region sa sb nex hr hflat hpre hok hG hst
    refine ⟨a, b, ?_, d⟩
    intro σ w subj rs fuel f hW hN hRA hD hO hFs hR hSome
    obtain ⟨m, hmn, hm⟩ := hS w.O fuel 0 hO w.trace subj hSome
    obtain ⟨f', hf'⟩ := c w subj rs m f hW hN hRA hD (hO.weaken hmn (by omega)) ⟨hF subj hFs.1, hFs.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 hH (hR r hr)) (blur_isSomeL hm hSome)
    exact ⟨f', Eq.trans hf' (blur_kont _ hm)⟩
  · intro laz th region sa sb nex hr hpre hok hG hg hst
    obtain ⟨a, b, c, d⟩ := h.next laz th region sa sb nex hr hpre hok hG hg hst
    refine ⟨a, b, ?_, d⟩
    intro σ w subj rs fuel f hW hN hRA hL hO hFs hR hSome
    obtain ⟨m, hmn, hm⟩ := hS w.O fuel 0 hO w.trace subj hSome
    obtain ⟨f', hf'⟩ := c w subj rs m f hW hN hRA hL (hO.weaken hmn (by omega)) ⟨hF subj hFs.1, hFs.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 hH (hR r hr)) (blur_isSomeL hm hSome)
    exact ⟨f', Eq.trans hf' (blur_kont _ hm)⟩

/-- `LawA.sameAs` where the reference over answers runs `nm` exactly as it runs `q` (no frame is involved). -/
theorem LawA.sameAsEq {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {sup : Option Nomm} {nm q : Nomm}
    (hF : ∀ subj, Fits (gul := gul) code nm subj → Fits (gul := gul) code q subj)
    (hH : hinted env.cod nm = some false → hinted env.cod q = some false)
    (hS : ∀ n t s, (nommA libT gul ans n t s nm).isSome = true →
      ∃ m, m ≤ n ∧ nommA libT gul ans m t s q = nommA libT gul ans n t s nm)
    (h : LawA ans gul G pre run env code sup q) : LawA ans gul G pre run env code sup nm :=
  LawA.sameAs (gul := gul) hF hH (fun _ n _ _ t s hs =>
    let ⟨m, hm, e⟩ := hS n t s hs
    ⟨m, hm, congrArg RunSpec.blur e⟩) h

/-! ## 2. The annotation of a hint -/

/-- The annotation of a static hint gives that of the hinted formula, on the same subjects. -/
theorem annot_hintS {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm} {tag : Nat} {q : Nomm}
    {body : Noun} (h : Annot libT code P f nm) : nm = Nomm.n11s tag q body → ∃ c, Annot libT code P c q := by
  induction h with
  | n11s hq => intro e; cases e; exact ⟨_, hq⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- The annotation of a dynamic hint gives that of the hint formula and of the hinted formula, on the same
subjects.  (A hint whose tag is a cell is annotated as the tag `%$`, `Annot.n11c`.) -/
theorem annot_hintD {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm} {tag : Nat}
    {hh q : Nomm} {body : Noun} (h : Annot libT code P f nm) : nm = Nomm.n11d tag hh q body →
      (∃ b, Annot libT code P b hh) ∧ ∃ c, Annot libT code P c q := by
  induction h with
  | n11d hp hq => intro e; cases e; exact ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
  | n11c hp hq => intro e; cases e; exact ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of a static hint gives `Fits` of the hinted formula on the same subject. -/
theorem Fits.hintS {code : Bell → Option Nomm} {tag : Nat} {q : Nomm} {body subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n11s tag q body) subj) : Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨_, hAq⟩ := annot_hintS hA rfl
  have hF' : FolAt (gul := gul) code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, _, hAq, hP⟩, hF'⟩

/-- `Fits` of a dynamic hint gives `Fits` of its two parts on the same subject. -/
theorem Fits.hintD {code : Bell → Option Nomm} {tag : Nat} {hh q : Nomm} {body subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n11d tag hh q body) subj) : Fits (gul := gul) code hh subj ∧ Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAh⟩, _, hAq⟩ := annot_hintD hA rfl
  have hF' : FolAt (gul := gul) code hh subj ∧ FolAt (gul := gul) code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAh, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

/-! ## 3. (SAFE), and the tags that keep a frame -/

/-- `tbind` with the continuation that hands the product back is the identity. -/
theorem tbind_ret (x : Option Tone) : tbind x (fun p => some (Tone.zero p)) = x := by
  cases x with
  | none => rfl
  | some t => cases t <;> rfl

/-- **(SAFE)** (`+safe-nomm`, Hoon line 1016): a nomm of constants, conses and hints with a safe tag returns
whenever the plain interpreter returns anything of it: it does not crash and does not block, on any subject, in
any trace. -/
theorem safeNomm_zero {code : Bell → Option Nomm} : ∀ (nm : Nomm), safeNomm nm = true →
    ∀ (n : Nat) (t : Trace) (s : Noun) (r : Tone), nommF libT gul code n t s nm = some r → ∃ v, r = Tone.zero v := by
  intro nm
  induction nm with
  | n1 k =>
    intro _ n t s r hr
    cases n with
    | zero => cases hr
    | succ n => simp only [nommF, nommStep] at hr; cases hr; exact ⟨_, rfl⟩
  | cons p q ihp ihq =>
    intro hs n t s r hr
    simp only [safeNomm, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      simp only [nommF, nommStep] at hr
      cases hp : nommF libT gul code n t s p with
      | none => rw [hp] at hr; cases hr
      | some rp =>
        obtain ⟨a, rfl⟩ := ihp hs.1 n t s rp hp
        rw [hp] at hr
        simp only [tbind] at hr
        cases hq : nommF libT gul code n t s q with
        | none => rw [hq] at hr; cases hr
        | some rq =>
          obtain ⟨b, rfl⟩ := ihq hs.2 n t s rq hq
          rw [hq] at hr
          cases hr; exact ⟨_, rfl⟩
  | n11s tag q body ihq =>
    intro hs n t s r hr
    simp only [safeNomm, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      simp only [nommF, nommStep, tbind_ret] at hr
      exact ihq hs.2 n t s r hr
  | n11d tag h q body ihh ihq =>
    intro hs n t s r hr
    simp only [safeNomm, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      simp only [nommF, nommStep, tbind_ret] at hr
      cases hp : nommF libT gul code n t s h with
      | none => rw [hp] at hr; cases hr
      | some rp =>
        obtain ⟨a, rfl⟩ := ihh hs.1.2 n t s rp hp
        rw [hp] at hr
        exact ihq hs.2 n _ s r hr
  | mean p b q body k ihp ihq =>
    intro hs n t s r hr
    simp only [safeNomm, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      simp only [nommF, nommStep, tbind_ret] at hr
      cases hp : nommF libT gul code n t s p with
      | none => rw [hp] at hr; cases hr
      | some rp =>
        obtain ⟨a, rfl⟩ := ihp hs.1 n t s rp hp
        rw [hp] at hr
        exact ihq hs.2 n _ s r hr
  | _ => intro hs; simp [safeNomm] at hs

/-- A tag that keeps a frame of the trace is in `$hint-dynamic` (`$hint-dynamic-stop`, Hoon line 2824). -/
theorem stopTag_dynamic {tag : Nat} (h : hintDynamic tag = false) : stopTag tag = false := by
  simp only [hintDynamic, stopTag, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩

/-! ## 4. The model of `$` at the two forms -/

/-- The model of `$` at `[%11 tag q]` with `tag` not in `$hint-static`, `mono` `|`: `$(nomm q.nomm)`. -/
theorem runLCS2_hintPlain (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat) (q : Nomm)
    (body : Noun) (h : hintStatic tag = false) :
    (runLCS2 env snd sup (Nomm.n11s tag q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      runLCS2 env snd sup q := by
  funext goal region
  rw [runLCS2, h]
  rfl

/-- The same at `mono` `&`. -/
theorem runH_hintPlain (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat) (q : Nomm)
    (body : Noun) (h : hintStatic tag = false) :
    runH env snd sup (Nomm.n11s tag q body) = runH env snd sup q := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, h]
  rfl

/-- The model of `$` at `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `h` safe, `mono` `|`: the run of
`q`, and nothing of `h`. -/
theorem runLCS2_hintSafe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat) (hh q : Nomm)
    (body : Noun) (h : hintDynamic tag = false) (hs : safeNomm hh = true) :
    (runLCS2 env snd sup (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      runLCS2 env snd sup q := by
  funext goal region
  rw [runLCS2, h]
  simp only [Bool.not_false, if_true, hs]
  funext s
  simp only [bind, StateT.bind]
  cases runLCS2 env snd sup q goal region s with
  | none => rfl
  | some r => rfl

/-- The same at `mono` `&`. -/
theorem runH_hintSafe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat) (hh q : Nomm)
    (body : Noun) (h : hintDynamic tag = false) (hs : safeNomm hh = true) :
    runH env snd sup (Nomm.n11d tag hh q body) = runH env snd sup q := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, h]
  simp only [Bool.not_false, if_true, hs]
  congr 1
  funext g
  simp only [bind, StateT.bind]
  cases runLCX env _ (some (snd, true)) sup q goal region g with
  | none => rfl
  | some r => rfl

/-! ## 5. The laws -/

/-- What `LawA.sameAs` takes of the plain interpreter at `[%11 tag q]`. -/
theorem nommA_hintS (ans : CallAns) (tag : Nat) (q : Nomm) (body : Noun) (n : Nat) (t : Trace)
    (s : Noun) (h : (nommA libT gul ans n t s (Nomm.n11s tag q body)).isSome = true) :
    ∃ m, m ≤ n ∧ nommA libT gul ans m t s q = nommA libT gul ans n t s (Nomm.n11s tag q body) := by
  cases n with
  | zero => simp [nommF, nommA] at h
  | succ n => exact ⟨n, Nat.le_succ n, by simp only [nommA, nommStepA, tbind_ret]⟩

/-- A safe nomm returns a product over any answers: it holds no call (`nommA_callFree`). -/
theorem safeNomm_zeroA (ans : CallAns) (nm : Nomm) (hs : safeNomm nm = true) (n : Nat) (t : Trace) (s : Noun)
    (r : Tone) (hr : nommA libT gul ans n t s nm = some r) : ∃ v, r = Tone.zero v := by
  have hk := nommA_callFree (fun _ => none) gul ans n nm (safeNomm_callFree nm hs) t t s
  rw [hr] at hk
  cases hF : nommF libT gul (fun _ => none) n t s nm with
  | none => rw [hF] at hk; cases r <;> exact hk.elim
  | some r' =>
    obtain ⟨g, rfl⟩ := safeNomm_zero (gul := gul) nm hs n t s r' hF
    rw [hF] at hk
    cases r with
    | zero v => exact ⟨v, rfl⟩
    | one v => exact hk.elim
    | two v => exact hk.elim

/-- What `LawA.sameAs` takes of the plain interpreter at `[%11 [tag h] q]` with a safe `h` and a tag that keeps
no frame. -/
theorem nommA_hintSafe (ans : CallAns) (tag : Nat) (hh q : Nomm) (body : Noun)
    (hd : hintDynamic tag = false) (hs : safeNomm hh = true) (n : Nat) (t : Trace)
    (s : Noun) (h : (nommA libT gul ans n t s (Nomm.n11d tag hh q body)).isSome = true) :
    ∃ m, m ≤ n ∧ nommA libT gul ans m t s q = nommA libT gul ans n t s (Nomm.n11d tag hh q body) := by
  cases n with
  | zero => simp [nommF, nommA] at h
  | succ n =>
    refine ⟨n, Nat.le_succ n, ?_⟩
    simp only [nommA, nommStepA, tbind_ret, stopTag_dynamic hd] at h ⊢
    cases hp : nommA libT gul ans n t s hh with
    | none => rw [hp] at h; simp [tbind] at h
    | some rp =>
      obtain ⟨a, rfl⟩ := safeNomm_zeroA (gul := gul) ans hh hs n t s rp hp
      rfl

theorem hinted_hintS (cod : Bell → Option Bool) (tag : Nat) (q : Nomm) (body : Noun)
    (h : hinted cod (Nomm.n11s tag q body) = some false) : hinted cod q = some false := by
  simp only [hinted] at h
  cases ht : hintStatic tag with
  | true => rw [ht] at h; cases hq : hinted cod q <;> rw [hq] at h <;> simp [orB] at h
  | false => rw [ht] at h; cases hq : hinted cod q with
    | none => rw [hq] at h; simp [orB] at h
    | some b => rw [hq] at h; simpa [orB] using h

theorem hinted_hintD (cod : Bell → Option Bool) (tag : Nat) (hh q : Nomm) (body : Noun)
    (h : hinted cod (Nomm.n11d tag hh q body) = some false) :
    hinted cod hh = some false ∧ hinted cod q = some false := by
  simp only [hinted] at h
  cases ht : hintDynamic tag with
  | true =>
    rw [ht] at h
    cases hp : hinted cod hh <;> cases hq : hinted cod q <;> rw [hp, hq] at h <;> simp [orB] at h
  | false =>
    rw [ht] at h
    cases hp : hinted cod hh with
    | none => rw [hp] at h; cases hq : hinted cod q <;> rw [hq] at h <;> simp [orB] at h
    | some bp =>
      cases hq : hinted cod q with
      | none => rw [hp, hq] at h; cases bp <;> simp [orB] at h
      | some bq => rw [hp, hq] at h; cases bp <;> cases bq <;> simp [orB] at h ⊢

/-- **(HINT-PLAIN), `mono` `|`**: the law of `[%11 tag q]` with `tag` not in `$hint-static` is the law of
`q`. -/
theorem law_hintPlain (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (tag : Nat) (q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop} (ht : hintStatic tag = false)
    (hq : LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11s tag q body)) env code sup (Nomm.n11s tag q body) := by
  rw [runLCS2_hintPlain env snd sup tag q body ht]
  exact LawA.sameAsEq (gul := gul) (fun _ h => h.hintS) (hinted_hintS env.cod tag q body) (nommA_hintS ans tag q body) hq

/-- **(HINT-PLAIN), `mono` `&`.** -/
theorem law_hintPlain_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (tag : Nat) (q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop}
    (ht : hintStatic tag = false) (hq : LawA ans gul G SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul G SoftNone (runH env snd sup (Nomm.n11s tag q body)) env code sup (Nomm.n11s tag q body) := by
  rw [runH_hintPlain env snd sup tag q body ht]
  exact LawA.sameAsEq (gul := gul) (fun _ h => h.hintS) (hinted_hintS env.cod tag q body) (nommA_hintS ans tag q body) hq

/-- **(HINT-SAFE), `mono` `|`**: the law of `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `h` safe is
the law of `q`: the code does not run `h`, which returns by (SAFE). -/
theorem law_hintSafe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (tag : Nat) (hh q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop} (ht : hintDynamic tag = false)
    (hs : safeNomm hh = true) (hq : LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11d tag hh q body)) env code sup (Nomm.n11d tag hh q body) := by
  rw [runLCS2_hintSafe env snd sup tag hh q body ht hs]
  exact LawA.sameAsEq (gul := gul) (fun _ h => h.hintD.2) (fun h => (hinted_hintD env.cod tag hh q body h).2)
    (nommA_hintSafe ans tag hh q body ht hs) hq

/-- **(HINT-SAFE), `mono` `&`.** -/
theorem law_hintSafe_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop}
    (ht : hintDynamic tag = false) (hs : safeNomm hh = true)
    (hq : LawA ans gul G SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul G SoftNone (runH env snd sup (Nomm.n11d tag hh q body)) env code sup (Nomm.n11d tag hh q body) := by
  rw [runH_hintSafe env snd sup tag hh q body ht hs]
  exact LawA.sameAsEq (gul := gul) (fun _ h => h.hintD.2) (fun h => (hinted_hintD env.cod tag hh q body h).2)
    (nommA_hintSafe ans tag hh q body ht hs) hq

end Formalization.SkaModel.RunSpec
