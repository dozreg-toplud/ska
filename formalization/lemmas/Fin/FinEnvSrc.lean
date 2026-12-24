import lemmas.Fin.FinEnvInv
import lemmas.Fin.FinEnvTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Every entry of the table the driver builds is a logged compile (track FIN, run eight, 2026-12-20)

Task 5 of run eight, the result as a statement about the TABLE.  `FinEnvTop.lean` gave `NaryOK` of a straight
that is `memberDone` in the environment of a logged compile.  Here:

* `compileAll_src`: every straight of `nary.cache` after a run of the driver IS `memberDone` of `T.inl b` in the
  environment of a compile of kind `%done` that the run logged (the fold of `final`, Hoon 3647 to 3655; the sweeps
  write `sure.cache` only).
* `naryOK_of_run`: so an entry by arguments of the driver's table is `NaryOK`, with what is left listed premise
  by premise: `HotOK` (the jets, an input), (INLINE) at the bell (`T.inl b` is the nomm of the code table),
  (PURE) and (SURE-READ) at the compile, (NEED-TAB), and the premises of the tops that are not about the
  environment (`Cls`, (CAPE-NORM), the need of the bell itself at a pessimized shape).
* `monoOK_of_run`: an entry by subject is `MonoOK` from `HotOK`, (PURE) and (SURE-READ) at its compile, and
  (NEED-TAB).

The fields `sound`, `sof`, `sofThis`, `sure`, `nolax`, `surNoLax`, `bell` of `EnvOK` are no longer premises
(`envOK_of_run`, `envOK_of_unary` of `FinEnvInv.lean`). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- **The compile behind a straight**: `e` is a compile of `b` in the final pass, and `s` is the straight of
`memberDone` of `T.inl b` in the environment of `e`, with what `member` read of `sure.cache` and `map-local`. -/
abbrev SrcAt (T : Tab) (e : Ev) (b : Bell) (s : Straight TM) : Prop :=
  e.kind = Kind.done ∧ e.b = b ∧ ∃ nm out, T.inl b = some nm ∧
    memberDone (e.env T) (sndOf T.code) b nm e.keep (get e.c.sure b) (get e.ml b) NeedOrd.none = some out ∧
    out.str = s

/-- Every straight of a table has its compile in the log. -/
abbrev NarySrc (T : Tab) (m : Tbl (Straight TM)) (log : List Ev) : Prop :=
  ∀ b s, get m b = some s → ∃ e ∈ log, SrcAt T e b s

theorem narySrc_mono {T : Tab} {m : Tbl (Straight TM)} {log : List Ev} (e : Ev) (h : NarySrc T m log) :
    NarySrc T m (e :: log) := fun b s hg =>
  let ⟨e', he', hs⟩ := h b s hg
  ⟨e', List.mem_cons_of_mem _ he', hs⟩

theorem sweepMember_nary {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml', c')) : c'.nary = c.nary := by
  unfold sweepMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, -, o', -, -, -, rfl⟩ := h
  rfl

theorem doneMember_src {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {o : MemOut TM} {ml' : Tbl NeedOrd} {c' : Cache} (h : doneMember T scc keep b ml c = some (o, ml', c')) :
    c'.nary = c.nary ∧ SrcAt T ⟨scc, ml, [], c, b, Kind.done, keep⟩ b o.str := by
  unfold doneMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, hnm, o', ho, rfl, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, nm, o', hnm, ho, rfl⟩

/-- The state of a sweep: the straights of `nary.cache` have their compiles in the log. -/
abbrev SwSrc (T : Tab) (x : SwSt) : Prop := NarySrc T x.2.1.nary x.2.2

/-- The state of the final pass: the straights made and those of `nary.cache`. -/
abbrev FinSrc (T : Tab) (x : FinSt) : Prop := NarySrc T x.2.1 x.2.2.2 ∧ NarySrc T x.2.2.1.nary x.2.2.2

theorem mayOne_src {T : Tab} {scc : List Bell} (x : SwSt) (b : Bell) (x' : SwSt) (hx : SwSrc T x)
    (h : mayOne T scc x b = some x') : SwSrc T x' := by
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  have hn := sweepMember_nary hs
  show NarySrc T c'.nary (_ :: x.2.2)
  rw [hn]
  exact narySrc_mono _ hx

theorem sweepOne_src {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} (x : Tick × SwSt) (b : Bell)
    (x' : Tick × SwSt) (hx : SwSrc T x.2) (h : sweepOne T scc top x b = some x') : SwSrc T x'.2 := by
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    have hn := sweepMember_nary hs
    show NarySrc T c'.nary (_ :: x.2.2.2)
    rw [hn]
    exact narySrc_mono _ hx
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, if_true] at h; cases h; exact hx
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      have hn := sweepMember_nary hs
      show NarySrc T c'.nary (_ :: x.2.2.2)
      rw [hn]
      exact narySrc_mono _ hx

theorem sweepLoop_src {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwSrc T x → sweepLoop T scc order top k st x = some x' → SwSrc T x'
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwSrc T r.2 := foldlM_inv (sweepOne T scc top) (fun y => SwSrc T y.2)
      (fun s a s' hs hh => sweepOne_src s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [if_pos ha] at h; cases h; exact hx
    · rw [if_neg ha] at h; exact sweepLoop_src k _ r.2 x' hr' h

theorem finalOne_src {T : Tab} {scc : List Bell} {keep : Bool} (x : FinSt) (b : Bell) (x' : FinSt)
    (hx : FinSrc T x) (h : finalOne T scc keep x b = some x') : FinSrc T x' := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨hn, hsrc⟩ := doneMember_src hs
  refine ⟨?_, ?_⟩
  · intro k s hg
    change get (put x.2.1 b o.str) k = some s at hg
    rw [get_put] at hg
    by_cases e : b = k
    · rw [if_pos e] at hg
      cases hg
      subst e
      exact ⟨_, List.mem_cons_self, hsrc⟩
    · rw [if_neg e] at hg
      obtain ⟨e', he', hs'⟩ := hx.1 k s hg
      exact ⟨e', List.mem_cons_of_mem _ he', hs'⟩
  · show NarySrc T c'.nary (_ :: x.2.2.2)
    rw [hn]
    exact narySrc_mono _ hx.2

theorem final_src {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hc : NarySrc T c.nary log)
    (h : final T scc keep ml c log = some (fin, c', log')) : NarySrc T fin log' ∧ NarySrc T c'.nary log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : FinSrc T (ml1, fin1, c1, log1) := foldlM_inv (finalOne T scc keep) (FinSrc T)
    (fun s a s' hs hh => finalOne_src s a s' hs hh) scc (ml, [], c, log) _ ⟨(fun _ _ h => by cases h), hc⟩ hf
  refine ⟨hh.1, ?_⟩
  intro b s hg
  change get (fin1 ++ c1.nary) b = some s at hg
  rw [get_append] at hg
  cases hg1 : get fin1 b with
  | none => rw [hg1] at hg; exact hh.2 b s hg
  | some v => rw [hg1] at hg; simp only [Option.some.injEq] at hg; subst hg; exact hh.1 b v hg1

theorem compileScc_src {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hc : NarySrc T c.nary log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    NarySrc T fin log' ∧ NarySrc T c'.nary log' := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun b s hg => hc b s (get_filterMap _ scc b s hg), hc⟩
  · rw [if_neg hall] at h
    by_cases hal : alone T scc = true
    · rw [if_pos hal] at h; exact final_src hc h
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : SwSrc T m := foldlM_inv (mayOne T scc) (SwSrc T) (fun s a s' hs hh => mayOne_src s a s' hs hh)
        order ([], c, log) m hc hm
      have h2 : SwSrc T x := sweepLoop_src fuel _ ([], m.2.1, m.2.2) x h1 hx
      exact final_src h2 hf

theorem compileAll_src_from {T : Tab} {fuel : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Cache)
    (log : List Ev) (c' : Cache) (log' : List Ev), NarySrc T c.nary log →
    compileAll T fuel l c log = some (c', log') → NarySrc T c'.nary log'
  | [], c, log, c', log', hc, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hc
  | (scc, order) :: l, c, log, c', log', hc, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    exact compileAll_src_from l c1 log1 c' log' (compileScc_src hc h1).2 h2

/-- **Every straight of `nary.cache` after a run of the driver is `memberDone` of the member's nomm in the
environment of a compile that the run logged.** -/
theorem compileAll_src {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) : NarySrc T c.nary log :=
  compileAll_src_from l _ _ c log (fun _ _ h => by cases h) h

/-- **`NaryOK` of an entry by arguments of the table the driver builds**, with what is left as premises:
`HotOK`; (INLINE) at the bell; (PURE), (SURE-READ) and (NEED-TAB) at the compiles of the final pass; `Cls` and
the premises of the tops at the states of the compile. -/
theorem naryOK_of_run {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    (hT : HotOK T) (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) {need : Bell → Option NeedOrd}
    {b : Bell} {nm : Nomm} {s : Straight TM} (hg : get c.nary b = some s) (hinl : T.inl b = some nm)
    (hpu : ∀ e ∈ log, e.kind = Kind.done → PureOK (gul := gul) (e.env T) T.code)
    (hsr : ∀ e ∈ log, e.kind = Kind.done → SureRead (gul := gul) (e.env T) T.code)
    (hle : ∀ e ∈ log, e.kind = Kind.done → ∀ a nd, (e.env T).need a = some nd → need a = some nd)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∃ sf, Cls (gul := gul) (e.env T) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (e.env T) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → (e.env T).need b = some out.str.need)) :
    NaryOK (gul := gul) need T.code b nm s := by
  obtain ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩ := compileAll_src h b s hg
  rw [hinl] at hnm'
  cases hnm'
  obtain ⟨sf, hc⟩ := hcl e he hk hb
  exact naryOK_of_ev (gul := gul) e hm (hle e he hk) (envOK_of_run hT h he (hpu e he hk) (hsr e he hk)) (hsr e he hk) hc
    (fun pes S => hrest e he hk hb out pes S)

/-- **`MonoOK` of the code by subject the driver builds on the cache of a run**, with what is left as
premises: `HotOK`; (PURE), (SURE-READ) and (NEED-TAB) at its compile. -/
theorem monoOK_of_run {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    {scc order : List Bell} {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Ev}
    (hT : HotOK T) (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log))
    (hu : compileUnary T fuel scc order func c log = some (s, c', log')) {need : Bell → Option NeedOrd}
    (hpu : ∀ e ∈ log', e.kind = Kind.unary → PureOK (gul := gul) (e.env T) T.code)
    (hsr : ∀ e ∈ log', e.kind = Kind.unary → SureRead (gul := gul) (e.env T) T.code)
    (hle : ∀ e ∈ log', e.kind = Kind.unary → ∀ a nd, (e.env T).need a = some nd → need a = some nd) :
    ∃ nm, T.code func = some nm ∧ MonoOK (gul := gul) need T.code nm s := by
  obtain ⟨e, nm, he, hk, -, hc, hu'⟩ := compileUnary_ev hu
  exact ⟨nm, hc, e.env T, sndOf T.code, hle e he hk,
    envOK_of_unary hT h hu he (hpu e he hk) (hsr e he hk), hu'⟩

end Drv
end Formalization.SkaModel.RunSpec
