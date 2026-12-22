import lemmas.RunS.RunSeven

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

Both are one transfer, `Law.sameAs`: a nomm that the plain interpreter runs as it runs `q`, that fits where `q`
fits and that is `+hinted` when `q` is, has the law of `q` for the code of `q`.

Contents: `Law.sameAs`, `annot_hintS`, `annot_hintD`, `Fits.hintS`, `Fits.hintD`, `safeNomm_zero`,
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

/-! ## 1. A nomm that is run as another -/

/-- **A nomm `nm` whose code is the code of `q` has the law of `q`**, when the plain interpreter runs `nm` as it
runs `q` (with some fuel, in the same trace, wherever `nm` returns anything), `nm` fits only where `q` fits,
and `nm` is `+hinted` when `q` is. -/
theorem Law.sameAs {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {sup : Option Nomm} {nm q : Nomm}
    (hF : ∀ subj, Fits code nm subj → Fits code q subj)
    (hH : hinted env.cod nm = some false → hinted env.cod q = some false)
    (hS : ∀ n t s, (nommF libT (A 0) code n t s nm).isSome = true →
      ∃ m, m ≤ n ∧ nommF libT (A 0) code m t s q = nommF libT (A 0) code n t s nm)
    (h : Law G pre run env code sup q) : Law G pre run env code sup nm := by
  refine ⟨?_, ?_⟩
  · intro goal region sa sb nex hr hflat hpre hok hG hst
    obtain ⟨a, b, c, d⟩ := h.flat goal region sa sb nex hr hflat hpre hok hG hst
    refine ⟨a, b, ?_, d⟩
    intro σ w subj rs fuel f hW hN hRA hD hO hFs hR hSome
    obtain ⟨m, hmn, hm⟩ := hS fuel w.trace subj hSome
    obtain ⟨f', hf'⟩ := c w subj rs m f hW hN hRA hD (hO.weaken hmn (by omega)) ⟨hF subj hFs.1, hFs.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 hH (hR r hr)) (by rw [hm]; exact hSome)
    refine ⟨f', ?_⟩
    simp only [eqRUNS] at hf' ⊢
    rw [hm] at hf'
    exact hf'
  · intro laz th region sa sb nex hr hpre hok hG hg hst
    obtain ⟨a, b, c, d⟩ := h.next laz th region sa sb nex hr hpre hok hG hg hst
    refine ⟨a, b, ?_, d⟩
    intro σ w subj rs fuel f hW hN hRA hL hO hFs hR hSome
    obtain ⟨m, hmn, hm⟩ := hS fuel w.trace subj hSome
    obtain ⟨f', hf'⟩ := c w subj rs m f hW hN hRA hL (hO.weaken hmn (by omega)) ⟨hF subj hFs.1, hFs.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 hH (hR r hr)) (by rw [hm]; exact hSome)
    refine ⟨f', ?_⟩
    simp only [eqRUNS] at hf' ⊢
    rw [hm] at hf'
    exact hf'

/-! ## 2. The annotation of a hint -/

/-- The annotation of a static hint gives that of the hinted formula, on the same subjects. -/
theorem annot_hintS {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm} {tag : Nat} {q : Nomm}
    {body : Noun} (h : Annot libT code P f nm) : nm = Nomm.n11s tag q body → ∃ c, Annot libT code P c q := by
  induction h with
  | n11s hq => intro e; cases e; exact ⟨_, hq⟩
  | memo _ _ ih => exact ih
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | _ => intro e; cases e

/-- The annotation of a dynamic hint gives that of the hint formula and of the hinted formula, on the same
subjects.  (A hint whose tag is a cell is annotated as the tag `%$`, `Annot.n11c`.) -/
theorem annot_hintD {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm} {tag : Nat}
    {hh q : Nomm} {body : Noun} (h : Annot libT code P f nm) : nm = Nomm.n11d tag hh q body →
      (∃ b, Annot libT code P b hh) ∧ ∃ c, Annot libT code P c q := by
  induction h with
  | n11d hp hq => intro e; cases e; exact ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
  | n11c hp hq => intro e; cases e; exact ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
  | memo _ _ ih => exact ih
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of a static hint gives `Fits` of the hinted formula on the same subject. -/
theorem Fits.hintS {code : Bell → Option Nomm} {tag : Nat} {q : Nomm} {body subj : Noun}
    (h : Fits code (Nomm.n11s tag q body) subj) : Fits code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨_, hAq⟩ := annot_hintS hA rfl
  have hF' : FolAt code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, _, hAq, hP⟩, hF'⟩

/-- `Fits` of a dynamic hint gives `Fits` of its two parts on the same subject. -/
theorem Fits.hintD {code : Bell → Option Nomm} {tag : Nat} {hh q : Nomm} {body subj : Noun}
    (h : Fits code (Nomm.n11d tag hh q body) subj) : Fits code hh subj ∧ Fits code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAh⟩, _, hAq⟩ := annot_hintD hA rfl
  have hF' : FolAt code hh subj ∧ FolAt code q subj := by simpa only [FolAt] using hF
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
    ∀ (n : Nat) (t : Trace) (s : Noun) (r : Tone), nommF libT (A 0) code n t s nm = some r → ∃ v, r = Tone.zero v := by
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
      cases hp : nommF libT (A 0) code n t s p with
      | none => rw [hp] at hr; cases hr
      | some rp =>
        obtain ⟨a, rfl⟩ := ihp hs.1 n t s rp hp
        rw [hp] at hr
        simp only [tbind] at hr
        cases hq : nommF libT (A 0) code n t s q with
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
      cases hp : nommF libT (A 0) code n t s h with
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
      cases hp : nommF libT (A 0) code n t s p with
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

/-- What `Law.sameAs` takes of the plain interpreter at `[%11 tag q]`. -/
theorem nommF_hintS (code : Bell → Option Nomm) (tag : Nat) (q : Nomm) (body : Noun) (n : Nat) (t : Trace)
    (s : Noun) (h : (nommF libT (A 0) code n t s (Nomm.n11s tag q body)).isSome = true) :
    ∃ m, m ≤ n ∧ nommF libT (A 0) code m t s q = nommF libT (A 0) code n t s (Nomm.n11s tag q body) := by
  cases n with
  | zero => simp [nommF] at h
  | succ n => exact ⟨n, Nat.le_succ n, by simp only [nommF, nommStep, tbind_ret]⟩

/-- What `Law.sameAs` takes of the plain interpreter at `[%11 [tag h] q]` with a safe `h` and a tag that keeps
no frame. -/
theorem nommF_hintSafe (code : Bell → Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun)
    (hd : hintDynamic tag = false) (hs : safeNomm hh = true) (n : Nat) (t : Trace)
    (s : Noun) (h : (nommF libT (A 0) code n t s (Nomm.n11d tag hh q body)).isSome = true) :
    ∃ m, m ≤ n ∧ nommF libT (A 0) code m t s q = nommF libT (A 0) code n t s (Nomm.n11d tag hh q body) := by
  cases n with
  | zero => simp [nommF] at h
  | succ n =>
    refine ⟨n, Nat.le_succ n, ?_⟩
    simp only [nommF, nommStep, tbind_ret, stopTag_dynamic hd] at h ⊢
    cases hp : nommF libT (A 0) code n t s hh with
    | none => rw [hp] at h; simp [tbind] at h
    | some rp =>
      obtain ⟨a, rfl⟩ := safeNomm_zero hh hs n t s rp hp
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
    (hq : Law G (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    Law G (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11s tag q body)) env code sup (Nomm.n11s tag q body) := by
  rw [runLCS2_hintPlain env snd sup tag q body ht]
  exact Law.sameAs (fun _ h => h.hintS) (hinted_hintS env.cod tag q body) (nommF_hintS code tag q body) hq

/-- **(HINT-PLAIN), `mono` `&`.** -/
theorem law_hintPlain_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (tag : Nat) (q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop}
    (ht : hintStatic tag = false) (hq : Law G SoftNone (runH env snd sup q) env code sup q) :
    Law G SoftNone (runH env snd sup (Nomm.n11s tag q body)) env code sup (Nomm.n11s tag q body) := by
  rw [runH_hintPlain env snd sup tag q body ht]
  exact Law.sameAs (fun _ h => h.hintS) (hinted_hintS env.cod tag q body) (nommF_hintS code tag q body) hq

/-- **(HINT-SAFE), `mono` `|`**: the law of `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `h` safe is
the law of `q`: the code does not run `h`, which returns by (SAFE). -/
theorem law_hintSafe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (tag : Nat) (hh q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop} (ht : hintDynamic tag = false)
    (hs : safeNomm hh = true) (hq : Law G (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    Law G (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11d tag hh q body)) env code sup (Nomm.n11d tag hh q body) := by
  rw [runLCS2_hintSafe env snd sup tag hh q body ht hs]
  exact Law.sameAs (fun _ h => h.hintD.2) (fun h => (hinted_hintD env.cod tag hh q body h).2)
    (nommF_hintSafe code tag hh q body ht hs) hq

/-- **(HINT-SAFE), `mono` `&`.** -/
theorem law_hintSafe_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop}
    (ht : hintDynamic tag = false) (hs : safeNomm hh = true)
    (hq : Law G SoftNone (runH env snd sup q) env code sup q) :
    Law G SoftNone (runH env snd sup (Nomm.n11d tag hh q body)) env code sup (Nomm.n11d tag hh q body) := by
  rw [runH_hintSafe env snd sup tag hh q body ht hs]
  exact Law.sameAs (fun _ h => h.hintD.2) (fun h => (hinted_hintD env.cod tag hh q body h).2)
    (nommF_hintSafe code tag hh q body ht hs) hq

end Formalization.SkaModel.RunSpec
