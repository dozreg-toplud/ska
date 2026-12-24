import lemmas.Fin.FinShapeCover
import lemmas.Total.InstanceX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The driver from a cache that is not empty (track FIN, run twelve, task 2)

The results about the table the driver builds (`compileAll_tab`, `naryOK_of_run_stat` of `FinShapeTab.lean`,
`env_of_run_stat` of `FinShapeFix.lean`) were stated for a run that starts at the empty cache.  The totality
track's instance (`Total/InstanceX.lean`: `tabX`, the run `Drv.compileAll (tabX ..) n (planU ..) c []`) starts
at the cache `c` of the state, with an empty log.  Here the same results from a start cache `c0`.

WHAT IS ASKED OF THE CACHE AT THE START OF A POKE, exactly:

* `CacheOK c0`: no need of `nary.cache` and no entry of `sure.cache` holds a `%lax`, every bell of `nary.cache`
  has a sock;
* `ReadOK T c0`: every entry of `sure.cache` satisfies (SURE-READ) (asked by (ENV) only);
* `Whole c0 so.1` at every SCC of the list: an SCC is wholly in `nary.cache` or wholly out of it;
* for the entries of `nary.cache` that the start cache holds: `NaryOK` at the needs of the start cache (asked
  only to say `NaryOK` of THEM at the end; the entries the run makes do not need it).

`LogTab T c0 []` holds of the empty log, so (NEED-TAB) is no premise on the start cache.

SINCE RUN FOURTEEN no theorem here takes a hypothesis that relates `+run-shape` to `+run` (`SimSum T` is gone).
In its place, the totality track's statics: `Total.TabOK T` of the table, and of the list and the start cache
`ListStat T l c0` (`FinEnvStat.lean`): (T-MEMBER) `Total.Members T so.2` of every SCC of the list, (L-ORDER)
`Total.ListOrder T l` from the bells of `nary.cache` of the start, and `Total.NaryOK c0.nary` (the needs of the
start cache are strictly normal).  They are the premises of the totality track's `Total.compileAll_ret` without
(L-SAME) (here from `SccCov.mem`) and (SOFT-RET).

* `compileAll_keep`: an entry of the start cache is an entry at the end (an SCC that is wholly out of the cache
  is added in front; one that is wholly in is skipped).
* `compileAll_tab_start`: (NEED-TAB) at every final compile of the run.
* `compileAll_src_start`: an entry at the end is an entry of the start cache or the straight of a final compile
  that the run logged.
* `env_of_run_start`, `env_of_run_stat_start`: (ENV) at every compile of the run.
* `naryOK_of_run_start`: `NaryOK` of every entry at the end.
* `compileUnary_all`: the cache behind `+compile-unary` is the cache of the run with the SCC of `func` at the
  end of the list, so all of the above says the same of it; `env_of_unary_start`: (ENV) at its compiles.
* `tabX_hot`: the totality track's table has no hot jet (the top has no `%jets` poke: `hot` of `scanTab` is
  the empty map, and `withInl` and `tabX` change `inl` only).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-! ## `NaryOK` is monotone in the needs of the table -/

theorem naryOK_mono {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {s : Straight TM} (h : NaryOK (gul := gul) need code b nm s) (hle : ∀ a nd, need a = some nd → need' a = some nd) :
    NaryOK (gul := gul) need' code b nm s := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, h1, h2⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, fun a nd ha => hle a nd (h1 a nd ha), h2⟩

/-! ## The entries of the start cache are kept -/

theorem compileScc_keep {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hw : Whole c scc)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    ∀ a s, get c.nary a = some s → get c'.nary a = some s := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact fun a s hg => hg
  · rw [if_neg hall] at h
    have hnone : ∀ a ∈ scc, get c.nary a = Option.none := by
      intro a ha
      cases hg : get c.nary a with
      | none => rfl
      | some s =>
        exfalso
        apply hall
        exact List.all_eq_true.mpr fun k hk => hw a ha (by rw [hg]; rfl) k hk
    have key : ∀ (fin' n0 : Tbl (Straight TM)), n0 = c.nary → c'.nary = fin' ++ n0 →
        (∀ a s, get fin' a = some s → a ∈ scc) → ∀ a s, get c.nary a = some s → get c'.nary a = some s := by
      intro fin' n0 hn0 hc' hfin a s hg
      cases hf : get fin' a with
      | none =>
        rw [hc', get_append, hf]
        show get n0 a = some s
        rw [hn0]
        exact hg
      | some v =>
        have := hnone a (hfin a v hf)
        rw [hg] at this
        cases this
    by_cases hal : alone T scc = true
    · rw [if_pos hal] at h
      obtain ⟨h1, h2, -, -⟩ := final_parts h
      exact key _ _ rfl h1 h2
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have k1 : SwKeep c log m := foldlM_inv (mayOne T scc) (SwKeep c log)
        (fun s a s' hs hh => mayOne_keep s a s' hs hh) order _ m ⟨rfl, fun e he => Or.inl he⟩ hm
      have k2 : SwKeep c log x := sweepLoop_keep fuel _ ([], m.2.1, m.2.2) x ⟨k1.1, k1.2⟩ hx
      obtain ⟨h1, h2, -, -⟩ := final_parts hf
      exact key _ _ k2.1 h1 h2

/-- **An entry of the start cache is an entry at the end of a run of the driver.** -/
theorem compileAll_keep {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (htb : Total.TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (c' : Cache) (log' : List Ev),
      ListStat T l c →
      (∀ so ∈ l, SccCov T so) → ListPart l → (∀ so ∈ l, Whole c so.1) → CacheOK c → LogOK log → LogTab T c log →
      compileAll T fuel l c log = some (c', log') → ∀ a s, get c.nary a = some s → get c'.nary a = some s
  | [], c, log, c', log', _, _, _, _, _, _, _, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun a s hg => hg
  | (scc, order) :: l, c, log, c', log', hls, hcov, hpart, hw, hc, hl, ht, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    obtain ⟨ht1, hdom⟩ := compileScc_tab hhot htb (hls.mem _ List.mem_cons_self) hls.order
      (hcov _ List.mem_cons_self) (hw _ List.mem_cons_self) hc hl ht h1
    obtain ⟨-, hc1, hl1⟩ := compileScc_ok hc hl h1
    have hk1 := compileScc_keep (hw _ List.mem_cons_self) h1
    have ih := compileAll_keep hhot htb l c1 log1 c' log' (hls.tail htb h1)
      (fun so hso => hcov so (List.mem_cons_of_mem _ hso))
      (fun so hso so' hso' => hpart so (List.mem_cons_of_mem _ hso) so' (List.mem_cons_of_mem _ hso'))
      (fun so hso a ha hs k hk => by
        rcases (hdom a).mp hs with h3 | h3
        · exact (hdom k).mpr (Or.inl (hw so (List.mem_cons_of_mem _ hso) a ha h3 k hk))
        · exact (hdom k).mpr (Or.inr
            (hpart so (List.mem_cons_of_mem _ hso) (scc, order) List.mem_cons_self a ha h3 k hk)))
      hc1 hl1 ht1 h2
    exact fun a s hg => ih a s (hk1 a s hg)

/-- **(NEED-TAB) at every final compile of a run of the driver from a start cache.** -/
theorem compileAll_tab_start {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev} (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so)
    (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1) (hc0 : CacheOK c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) : LogTab T c log :=
  compileAll_tab_from hhot htb l _ _ c log hls hcov hpart hw hc0 (fun _ h => by cases h) (fun _ h => by cases h) h

/-! ## Where an entry at the end comes from -/

/-- Every straight of a table is a straight of the table `o` or has its compile in the log. -/
abbrev NarySrcS (o : Tbl (Straight TM)) (T : Tab) (m : Tbl (Straight TM)) (log : List Ev) : Prop :=
  ∀ b s, get m b = some s → get o b = some s ∨ ∃ e ∈ log, SrcAt T e b s

theorem narySrcS_mono {o : Tbl (Straight TM)} {T : Tab} {m : Tbl (Straight TM)} {log : List Ev} (e : Ev)
    (h : NarySrcS o T m log) : NarySrcS o T m (e :: log) := fun b s hg =>
  (h b s hg).elim Or.inl fun ⟨e', he', hs⟩ => Or.inr ⟨e', List.mem_cons_of_mem _ he', hs⟩

abbrev SwSrcS (o : Tbl (Straight TM)) (T : Tab) (x : SwSt) : Prop := NarySrcS o T x.2.1.nary x.2.2

abbrev FinSrcS (o : Tbl (Straight TM)) (T : Tab) (x : FinSt) : Prop :=
  NarySrc T x.2.1 x.2.2.2 ∧ NarySrcS o T x.2.2.1.nary x.2.2.2

theorem mayOne_srcS {o : Tbl (Straight TM)} {T : Tab} {scc : List Bell} (x : SwSt) (b : Bell) (x' : SwSt)
    (hx : SwSrcS o T x) (h : mayOne T scc x b = some x') : SwSrcS o T x' := by
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ob, ml', c'⟩, hs, rfl⟩ := h
  have hn := sweepMember_nary hs
  show NarySrcS o T c'.nary (_ :: x.2.2)
  rw [hn]
  exact narySrcS_mono _ hx

theorem sweepOne_srcS {o : Tbl (Straight TM)} {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} (x : Tick × SwSt)
    (b : Bell) (x' : Tick × SwSt) (hx : SwSrcS o T x.2) (h : sweepOne T scc top x b = some x') :
    SwSrcS o T x'.2 := by
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨ob, ml', c'⟩, hs, rfl⟩ := h
    have hn := sweepMember_nary hs
    show NarySrcS o T c'.nary (_ :: x.2.2.2)
    rw [hn]
    exact narySrcS_mono _ hx
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, if_true] at h; cases h; exact hx
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ob, ml', c'⟩, hs, rfl⟩ := h
      have hn := sweepMember_nary hs
      show NarySrcS o T c'.nary (_ :: x.2.2.2)
      rw [hn]
      exact narySrcS_mono _ hx

theorem sweepLoop_srcS {o : Tbl (Straight TM)} {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwSrcS o T x → sweepLoop T scc order top k st x = some x' →
      SwSrcS o T x'
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwSrcS o T r.2 := foldlM_inv (sweepOne T scc top) (fun y => SwSrcS o T y.2)
      (fun s a s' hs hh => sweepOne_srcS s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [if_pos ha] at h; cases h; exact hx
    · rw [if_neg ha] at h; exact sweepLoop_srcS k _ r.2 x' hr' h

theorem finalOne_srcS {o : Tbl (Straight TM)} {T : Tab} {scc : List Bell} {keep : Bool} (x : FinSt) (b : Bell)
    (x' : FinSt) (hx : FinSrcS o T x) (h : finalOne T scc keep x b = some x') : FinSrcS o T x' := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ob, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨hn, hsrc⟩ := doneMember_src hs
  refine ⟨?_, ?_⟩
  · intro k s hg
    change get (put x.2.1 b ob.str) k = some s at hg
    rw [get_put] at hg
    by_cases e : b = k
    · rw [if_pos e] at hg
      cases hg
      subst e
      exact ⟨_, List.mem_cons_self, hsrc⟩
    · rw [if_neg e] at hg
      obtain ⟨e', he', hs'⟩ := hx.1 k s hg
      exact ⟨e', List.mem_cons_of_mem _ he', hs'⟩
  · show NarySrcS o T c'.nary (_ :: x.2.2.2)
    rw [hn]
    exact narySrcS_mono _ hx.2

theorem final_srcS {o : Tbl (Straight TM)} {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd}
    {c : Cache} {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (hc : NarySrcS o T c.nary log) (h : final T scc keep ml c log = some (fin, c', log')) :
    NarySrcS o T c'.nary log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : FinSrcS o T (ml1, fin1, c1, log1) := foldlM_inv (finalOne T scc keep) (FinSrcS o T)
    (fun s a s' hs hh => finalOne_srcS s a s' hs hh) scc (ml, [], c, log) _ ⟨(fun _ _ h => by cases h), hc⟩ hf
  intro b s hg
  change get (fin1 ++ c1.nary) b = some s at hg
  rw [get_append] at hg
  cases hg1 : get fin1 b with
  | none => rw [hg1] at hg; exact hh.2 b s hg
  | some v => rw [hg1] at hg; simp only [Option.some.injEq] at hg; subst hg; exact Or.inr (hh.1 b v hg1)

theorem compileScc_srcS {o : Tbl (Straight TM)} {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache}
    {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hc : NarySrcS o T c.nary log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) : NarySrcS o T c'.nary log' := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hc
  · rw [if_neg hall] at h
    by_cases hal : alone T scc = true
    · rw [if_pos hal] at h; exact final_srcS hc h
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : SwSrcS o T m := foldlM_inv (mayOne T scc) (SwSrcS o T)
        (fun s a s' hs hh => mayOne_srcS s a s' hs hh) order ([], c, log) m hc hm
      have h2 : SwSrcS o T x := sweepLoop_srcS fuel _ ([], m.2.1, m.2.2) x h1 hx
      exact final_srcS h2 hf

theorem compileAll_srcS_from {o : Tbl (Straight TM)} {T : Tab} {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (c' : Cache) (log' : List Ev),
      NarySrcS o T c.nary log → compileAll T fuel l c log = some (c', log') → NarySrcS o T c'.nary log'
  | [], c, log, c', log', hc, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hc
  | (scc, order) :: l, c, log, c', log', hc, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    exact compileAll_srcS_from l c1 log1 c' log' (compileScc_srcS hc h1) h2

/-- **An entry of `nary.cache` at the end of a run of the driver from a start cache is an entry of the start
cache or `memberDone` of the member's nomm in the environment of a final compile that the run logged.** -/
theorem compileAll_src_start {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (h : compileAll T fuel l c0 [] = some (c, log)) : NarySrcS c0.nary T c.nary log :=
  compileAll_srcS_from l _ _ c log (fun _ _ hg => Or.inl hg) h

/-! ## (ENV) and `NaryOK` from a start cache -/

/-- **(ENV) at every compile of a run of the driver from a start cache.** -/
theorem env_of_run_start {T : Tab} (H : RdHyp (gul := gul) T) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  (compileAll_rd (gul := gul) H htb l _ _ c log hc0 (fun _ h => by cases h) hr0 (fun _ h => by cases h) hsame hls h).2.2

/-- **(ENV) at every compile of a run of the driver from a start cache, with (PURE) of the table as it is**
(`PureTab T`, whatever gives it: the flags of one SCC loop in `env_of_run_stat_start`, the invariant of the pokes
in `FinQRetPure.lean`): `RdHyp T` from the statics of the table, (INLINE), and (SURE-OF) of `+run` at the
driver's compiles (`sureOfDone_of_stat`). -/
theorem env_of_run_pure_start {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hp : PureTab (gul := gul) T)
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  env_of_run_start (gul := gul) ⟨hT, hn, hp, sureOfDone_of_stat hT htb (sureOfSweep_of hc hn hi), sureOfSweep_of hc hn hi⟩ htb
    hsame hls hc0 hr0 h

/-- **The same with no hypothesis on `+run-shape` or `+run`** (as `env_of_run_stat`; until run fourteen
`env_of_run_sim_start`, with `SimSum T`): (PURE) from the flags of one SCC loop. -/
theorem env_of_run_stat_start {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  env_of_run_pure_start (gul := gul) hT hc hn (pureTab_of_flags hc hn (flagSound_empty T.code) hl hf) hi htb hsame hls hc0 hr0 h

/-- **`NaryOK` of every entry by arguments at the end of a run of the driver FROM A START CACHE**
(`naryOK_of_run_stat` is the case of the empty cache), with (PURE) of the table as it is (`hp`).  No hypothesis relates `+run-shape` to `+run`; `htb` and
`hls` are the totality track's statics of the table, of the list and of the start cache.  An entry of the start cache is `NaryOK` by the premise
`hold` at the needs of the start cache, which the run keeps; an entry the run made is `NaryOK` as before. -/
theorem naryOK_of_run_pure_start {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hp : PureTab (gul := gul) T)
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0)
    (hold : ∀ b s nm, get c0.nary b = some s → T.inl b = some nm → NaryOK (gul := gul) (tabNeed c0) T.code b nm s)
    (h : compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hg : get c.nary b = some s) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    NaryOK (gul := gul) (tabNeed c) T.code b nm s := by
  have hkeep := compileAll_keep hhot htb l _ _ c log hls hcov hpart hw hc0 (fun _ h => by cases h)
    (fun _ h => by cases h) h
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩
  · refine naryOK_mono (hold b s nm ho hinl) (fun a nd ha => ?_)
    unfold tabNeed at ha ⊢
    obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ha
    rw [hkeep a s' hs']
    rfl
  · rw [hinl] at hnm'
    cases hnm'
    subst hb
    obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
    have htab : TabAt T (tabNeed c) e := compileAll_tab_start hhot htb hls hcov hpart hw hc0 h e he hk
    obtain ⟨henv, hsr⟩ := env_of_run_pure_start (gul := gul)
      ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
      hc hn hp hi htb (fun so hso => (hcov so hso).mem) hls hc0 hr0 h e he
    obtain ⟨sf, hc'⟩ := hcl e he hk rfl
    have htb : tabNeed c e.b = some out.str.need := by unfold tabNeed; rw [hg]; rfl
    have hcong : ∀ a ∈ callsOf nm, (if a = e.b then tabNeed c e.b else (e.env T).need a) = (e.env T).need a := by
      intro a ha
      by_cases hab : a = e.b
      · subst hab
        rw [if_pos rfl]
        obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
        rw [h1, h2]
      · rw [if_neg hab]
    have hm' : memberDone (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) e.b nm e.keep (get e.c.sure e.b)
        (get e.ml e.b) NeedOrd.none = some out := by
      unfold ovr
      rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
      exact hm
    refine ⟨ovr (e.env T) e.b (tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, out, ?_, ?_, hsr, hc', hm', rfl,
      fun pes S => ?_⟩
    · intro a nd hn'
      rw [ovr_need] at hn'
      by_cases hab : a = e.b
      · rw [if_pos hab] at hn'; rw [hab]; exact hn'
      · rw [if_neg hab] at hn'; exact htab.1 a nd hab hn'
    · refine envOK_ovr henv hsr (fun n hn' => ?_) (cacheOK_sure (hlok e he).c e.b)
      rw [htb] at hn'
      cases hn'
      exact hcok.nary e.b out.str hg
    · exact ⟨hrest e he hk rfl out pes S, fun _ => by rw [ovr_need, if_pos rfl]; exact htb⟩

/-- **`naryOK_of_run_pure_start` with (PURE) from the flags of one SCC loop** (`pureTab_of_flags`): the form the
totality track's `GhostRun.lean` reads. -/
theorem naryOK_of_run_start {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hfl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0)
    (hold : ∀ b s nm, get c0.nary b = some s → T.inl b = some nm → NaryOK (gul := gul) (tabNeed c0) T.code b nm s)
    (h : compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hg : get c.nary b = some s) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    NaryOK (gul := gul) (tabNeed c) T.code b nm s :=
  naryOK_of_run_pure_start (gul := gul) hhot hc hn (pureTab_of_flags hc hn (flagSound_empty T.code) hfl hf) hi htb hls hcov
    hpart hw hc0 hr0 hold h hg hinl hcl hrest

/-! ## `+compile-unary` behind the run -/

theorem compileAll_append {T : Tab} {fuel : Nat} : ∀ (l l' : List (List Bell × List Bell)) (c : Cache)
    (log : List Ev), compileAll T fuel (l ++ l') c log =
      (compileAll T fuel l c log).bind fun r => compileAll T fuel l' r.1 r.2
  | [], l', c, log => rfl
  | (scc, order) :: l, l', c, log => by
    simp only [List.cons_append, compileAll]
    cases compileScc T fuel scc order c log with
    | none => rfl
    | some r => simp only [Option.bind_some]; exact compileAll_append l l' r.2.1 r.2.2

/-- **The cache behind `+compile-unary` is the cache of the run with the SCC of `func` at the end of the list**,
and its log is that run's with the compile by subject in front.  So the results about `Drv.compileAll` from a
start cache say the same of the cache that `+compile-unary` leaves. -/
theorem compileUnary_all {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} {scc order : List Bell} {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Ev}
    (h : compileAll T fuel l c0 [] = some (c, log))
    (hu : compileUnary T fuel scc order func c log = some (s, c', log')) :
    ∃ log1 ev, compileAll T fuel (l ++ [(scc, order)]) c0 [] = some (c', log1) ∧ log' = ev :: log1 ∧
      ev.kind = Kind.unary := by
  unfold compileUnary at hu
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨⟨fin, c1, log1⟩, h1, nm, -, hu⟩ := hu
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨s', -, -, rfl, rfl⟩ := hu
  refine ⟨log1, _, ?_, rfl, rfl⟩
  rw [compileAll_append, h]
  simp only [Option.bind_some, compileAll, h1]

/-- **(ENV) at every compile of the run and of `+compile-unary` behind it, from a start cache**
(`env_of_unary` is the case of the empty cache). -/
theorem env_of_unary_start {T : Tab} (H : RdHyp (gul := gul) T) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)}
    {c0 c : Cache} {log : List Ev} {scc order : List Bell} {func : Bell} {s : Straight TM} {c' : Cache}
    {log' : List Ev} (hsame : ∀ so ∈ l ++ [(scc, order)], ∀ b ∈ so.1, b ∈ so.2)
    (hls : ListStat T (l ++ [(scc, order)]) c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log))
    (hu : compileUnary T fuel scc order func c log = some (s, c', log')) :
    ∀ e ∈ log', EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code := by
  have hlu := hls.run htb h
  obtain ⟨⟨hc, hl⟩, hr, hlr⟩ := compileAll_rd (gul := gul) H htb l _ _ c log hc0 (fun _ h => by cases h) hr0
    (fun _ h => by cases h) (fun so hso => hsame so (List.mem_append_left _ hso)) hls.left h
  have hmem : ∀ b ∈ scc, b.less ≠ Sock.void := by
    unfold compileUnary at hu
    simp only [Option.bind_eq_some_iff] at hu
    obtain ⟨r, h1, -⟩ := hu
    exact compileScc_mem hc h1
  unfold compileUnary at hu
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨⟨fin, c1, log1⟩, h1, nm, -, hu⟩ := hu
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨s', -, -, rfl, rfl⟩ := hu
  obtain ⟨hf, hc1, hl1⟩ := compileScc_ok hc hl h1
  obtain ⟨hr1, hlr1⟩ := compileScc_rd (gul := gul) H hc hl hr hlr htb (hlu.mem _ List.mem_cons_self) hlu.order
    (hsame _ (List.mem_append_right _ List.mem_cons_self)) h1
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact st_env (gul := gul) H ⟨hmem, tblOK_map hf, tblOK_nil, hc1⟩ hr1
  · exact hlr1 e he

/-! ## The totality track's table has no hot jet -/

section Hot

open Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **No hot jet in the table of the totality track's instance**: the top has no `%jets` poke, `jets-hot` stays
empty; `hot` of `scanTab` is the empty map, and `withInl`, `tabX` change `inl` only. -/
theorem tabX_hot (fS : Formalization.SkaModel.Total.SccFuel M) (L : LongB M)
    (j : Formalization.SkaModel.Total.JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (a : Bell) :
    (Formalization.SkaModel.Total.tabX fS L j sccs scc inl).hot a = Option.none := rfl

end Hot

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms compileAll_keep
#print axioms compileAll_tab_start
#print axioms compileAll_src_start
#print axioms env_of_run_stat_start
#print axioms naryOK_of_run_start
#print axioms compileUnary_all
#print axioms env_of_unary_start
#print axioms tabX_hot
end Axioms
