import lemmas.Total.GhostRun
import lemmas.Bwd.BwdProgTop
import lemmas.Bwd.BwdLiftTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The run of the driver at the ghost table, with what the converse takes (track BWD, run four)

FIN's `NaryBorn` (`lemmas/Fin/FinGapC.lean`) says of an entry of the ghost table that it is `RunSpec.NaryOK` of
its nomm at the table read off the state.  The backward half of the contract takes more of the environment of the
compile: (PURE-T) and (SURE-READ-T), that is `RunSpec.NaryOKB` (`BwdProgTop.lean`).  The totality track's
`naryOK_of_run_made` and `naryOK_ghost_step` (`lemmas/Total/GhostRun.lean`) do not carry them.  This file has
their twins:

* `naryOKB_mono`: `NaryOKB` is monotone in the needs of the table (as FIN's `naryOK_mono`).
* `naryOKB_of_run_made`: an entry that a run of the driver made is `NaryOKB` at the needs of the cache behind the
  run.  The premise on the environments is `Env2` at every compile of the log (`envT_of_run_tabX` at the tables of
  the driver, `BwdEnvTab.lean`), which REPLACES the premises `hc`, `hn`, `hfl`, `hf`, `hi`, `hr0` of the totality
  track's theorem (they were read only for FIN's (ENV), a part of `Env2`).
* `naryOKB_ghost_step`: the step of the ghost table over one run, at `NaryOKB`.

All three stand at the section gate.  The environment of the witness is `ovr (e.env T) b ..` of a compile `e` of
the log: it does not depend on the library or on the gate.  So the same proofs give the forms with ONE environment
that is right at every library (`NaryOKBL`, `BwdLiftTop.lean`), which the backward clause at every gate takes
(`contractBwdG_naryB`, `BwdLiftContract.lean`):

* `NaryOKBL.toNaryOKL`: `NaryOKBL` gives FIN's `NaryOK` at every library.
* `monoOKBL_of_unary`: the code by subject that the driver builds is `MonoOKBL`, under the same premise.
* `naryOKBL_mono`, `naryOKBL_of_run_made`, `naryOKBL_ghost_step`: the three above at `NaryOKBL`; the premise on
  the environments is `Env2` of every compile of the log at every library (`envT_of_run_tabX` at each library,
  from the joint invariant and (SURE-READ), (SURE-READ-T) of the start cache at each library).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.Compiler (TreapMap)

variable {gul : Noun}

/-- **`NaryOKB` is monotone in the needs of the table.** -/
theorem naryOKB_mono {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {s : Straight TM} (h : RunSpec.NaryOKB (gul := gul) need code b nm s)
    (hle : ∀ a nd, need a = some nd → need' a = some nd) : RunSpec.NaryOKB (gul := gul) need' code b nm s := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, h1, h2⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, fun a nd ha => hle a nd (h1 a nd ha), h2⟩

/-- **`RunSpec.NaryOKB` of an entry that the run made**, at the needs of the cache behind the run: the totality
track's `naryOK_of_run_made` with (PURE-T) and (SURE-READ-T) of the environment, from `Env2` at the compiles of
the log. -/
theorem naryOKB_of_run_made {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hen : ∀ e ∈ log, Drv.Env2 (gul := gul) T e)
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    RunSpec.NaryOKB (gul := gul) (Drv.tabNeed c) T.code b nm s := by
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩
  · rw [hnew] at ho
    cases ho
  · rw [hinl] at hnm'
    cases hnm'
    subst hb
    obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
    have htab : TabAt T (Drv.tabNeed c) e := compileAll_tab_start hhot htb hls hcov hpart hw hc0 h e he hk
    have henv := (hen e he).1.1
    have hsr := (hen e he).1.2
    obtain ⟨sf, hc'⟩ := hcl e he hk rfl
    have htb' : Drv.tabNeed c e.b = some out.str.need := by unfold Drv.tabNeed; rw [hg]; rfl
    have hcong : ∀ a ∈ callsOf nm, (if a = e.b then Drv.tabNeed c e.b else (e.env T).need a) = (e.env T).need a := by
      intro a ha
      by_cases hab : a = e.b
      · subst hab
        rw [if_pos rfl]
        obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
        rw [h1, h2]
      · rw [if_neg hab]
    have hm' : memberDone (ovr (e.env T) e.b (Drv.tabNeed c e.b)) (sndOf T.code) e.b nm e.keep (Drv.get e.c.sure e.b)
        (Drv.get e.ml e.b) NeedOrd.none = some out := by
      unfold ovr
      rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
      exact hm
    refine ⟨ovr (e.env T) e.b (Drv.tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, out, ?_, ?_, hsr, hc', hm', rfl,
      fun pes S => ?_, (hen e he).2.1, (hen e he).2.2⟩
    · intro a nd hn'
      rw [ovr_need] at hn'
      by_cases hab : a = e.b
      · rw [if_pos hab] at hn'; rw [hab]; exact hn'
      · rw [if_neg hab] at hn'; exact htab.1 a nd hab hn'
    · refine envOK_ovr henv hsr (fun n hn' => ?_) (cacheOK_sure (hlok e he).c e.b)
      rw [htb'] at hn'
      cases hn'
      exact hcok.nary e.b out.str hg
    · exact ⟨hrest e he hk rfl out pes S, fun _ => by rw [ovr_need, if_pos rfl]; exact htb'⟩

/-- **The step of the ghost table over one run of the driver, at `NaryOKB`.**  `Q` holds the start cache (`hsub`)
and has `RunSpec.NaryOKB` at its own needs (`hQ`); the run compiles again no bell at another need (`hsame`).  Then
every entry of the joined table has `RunSpec.NaryOKB` at the needs of the joined table. -/
theorem naryOKB_ghost_step {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {Q : Drv.Tbl (Straight TM)}
    (hen : ∀ e ∈ log, Drv.Env2 (gul := gul) T e)
    (hsub : ∀ b s, Drv.get c0.nary b = some s → Drv.get Q b = some s)
    (hQ : ∀ b s nm, Drv.get Q b = some s → T.inl b = some nm →
      RunSpec.NaryOKB (gul := gul) (gneed (Drv.get Q)) T.code b nm s)
    (hsame : NeedSame c.nary (Drv.get Q))
    (hcl : ∀ b nm, Drv.get c0.nary b = Option.none → T.inl b = some nm → ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ b nm, Drv.get c0.nary b = Option.none → T.inl b = some nm → ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∀ (out : MemOut TM) (pes : Option NeedOrd)
        (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
        capeNorm S.cape = true) :
    ∀ b s nm, gjoin c.nary Q b = some s → T.inl b = some nm →
      RunSpec.NaryOKB (gul := gul) (gneed (gjoin c.nary Q)) T.code b nm s := by
  have hkeep := compileAll_keep hhot htb l _ _ c log hls hcov hpart hw hc0 (fun _ h => by cases h)
    (fun _ h => by cases h) h
  intro b s nm hg hinl
  unfold gjoin at hg
  cases hcb : Drv.get c.nary b with
  | none =>
    rw [hcb, Option.or] at hg
    exact naryOKB_mono (hQ b s nm hg hinl) (gneed_join hsame)
  | some s1 =>
    rw [hcb, Option.or] at hg
    cases hg
    cases h0 : Drv.get c0.nary b with
    | some s0 =>
      have h1 := hkeep b s0 h0
      rw [hcb] at h1
      cases h1
      exact naryOKB_mono (hQ b s nm (hsub b s h0) hinl) (gneed_join hsame)
    | none =>
      exact naryOKB_mono
        (naryOKB_of_run_made hhot htb hls hcov hpart hw hc0 h hen hcb h0 hinl (hcl b nm h0 hinl)
          (hrest b nm h0 hinl))
        (tabNeed_join c Q)

/-! ## One environment at every library -/

/-- **`NaryOKBL` gives FIN's `NaryOK` at every library.** -/
theorem NaryOKBL.toNaryOKL {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {s : Straight TM} (h : RunSpec.NaryOKBL (gul := gul) need code b nm s) (lib' : Lib) :
    @RunSpec.NaryOK lib' ⟨⟩ need code b nm s gul := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, h1, h2 lib', h3 lib', h4, h5, h6, h7⟩

/-- **`NaryOKBL` is monotone in the needs of the table.** -/
theorem naryOKBL_mono {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {s : Straight TM} (h : RunSpec.NaryOKBL (gul := gul) need code b nm s)
    (hle : ∀ a nd, need a = some nd → need' a = some nd) : RunSpec.NaryOKBL (gul := gul) need' code b nm s := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, h1, h2⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, fun a nd ha => hle a nd (h1 a nd ha), h2⟩

/-- **`RunSpec.NaryOKBL` of an entry that the run made**: `naryOKB_of_run_made` with `Env2` of the compiles of the
log at every library; the environment of the witness is the same at every library. -/
theorem naryOKBL_of_run_made {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hen : ∀ e ∈ log, ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ T e gul)
    (hK : ∀ e ∈ log, RunSpec.KonstL (e.env T) T.code)
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    RunSpec.NaryOKBL (gul := gul) (Drv.tabNeed c) T.code b nm s := by
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩
  · rw [hnew] at ho
    cases ho
  · rw [hinl] at hnm'
    cases hnm'
    subst hb
    obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
    have htab : TabAt T (Drv.tabNeed c) e := compileAll_tab_start hhot htb hls hcov hpart hw hc0 h e he hk
    obtain ⟨sf, hc'⟩ := hcl e he hk rfl
    have htb' : Drv.tabNeed c e.b = some out.str.need := by unfold Drv.tabNeed; rw [hg]; rfl
    have hcong : ∀ a ∈ callsOf nm, (if a = e.b then Drv.tabNeed c e.b else (e.env T).need a) = (e.env T).need a := by
      intro a ha
      by_cases hab : a = e.b
      · subst hab
        rw [if_pos rfl]
        obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
        rw [h1, h2]
      · rw [if_neg hab]
    have hm' : memberDone (ovr (e.env T) e.b (Drv.tabNeed c e.b)) (sndOf T.code) e.b nm e.keep (Drv.get e.c.sure e.b)
        (Drv.get e.ml e.b) NeedOrd.none = some out := by
      unfold ovr
      rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
      exact hm
    refine ⟨ovr (e.env T) e.b (Drv.tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, out, ?_, fun lib' => ?_,
      fun lib' => (hen e he lib').1.2, hc', hm', rfl, fun pes S => ?_, (hen e he libS).2.1, (hen e he libS).2.2,
      fun lib' b n trap hk => hK e he lib' b n trap hk⟩
    · intro a nd hn'
      rw [ovr_need] at hn'
      by_cases hab : a = e.b
      · rw [if_pos hab] at hn'; rw [hab]; exact hn'
      · rw [if_neg hab] at hn'; exact htab.1 a nd hab hn'
    · refine @envOK_ovr lib' ⟨⟩ gul _ _ _ _ _ (hen e he lib').1.1 (hen e he lib').1.2 (fun n hn' => ?_)
        (cacheOK_sure (hlok e he).c e.b)
      rw [htb'] at hn'
      cases hn'
      exact hcok.nary e.b out.str hg
    · exact ⟨hrest e he hk rfl out pes S, fun _ => by rw [ovr_need, if_pos rfl]; exact htb'⟩

/-- **The step of the ghost table over one run of the driver, at `NaryOKBL`.** -/
theorem naryOKBL_ghost_step {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {Q : Drv.Tbl (Straight TM)}
    (hen : ∀ e ∈ log, ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ T e gul)
    (hK : ∀ e ∈ log, RunSpec.KonstL (e.env T) T.code)
    (hsub : ∀ b s, Drv.get c0.nary b = some s → Drv.get Q b = some s)
    (hQ : ∀ b s nm, Drv.get Q b = some s → T.inl b = some nm →
      RunSpec.NaryOKBL (gul := gul) (gneed (Drv.get Q)) T.code b nm s)
    (hsame : NeedSame c.nary (Drv.get Q))
    (hcl : ∀ b nm, Drv.get c0.nary b = Option.none → T.inl b = some nm → ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ b nm, Drv.get c0.nary b = Option.none → T.inl b = some nm → ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∀ (out : MemOut TM) (pes : Option NeedOrd)
        (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
        capeNorm S.cape = true) :
    ∀ b s nm, gjoin c.nary Q b = some s → T.inl b = some nm →
      RunSpec.NaryOKBL (gul := gul) (gneed (gjoin c.nary Q)) T.code b nm s := by
  have hkeep := compileAll_keep hhot htb l _ _ c log hls hcov hpart hw hc0 (fun _ h => by cases h)
    (fun _ h => by cases h) h
  intro b s nm hg hinl
  unfold gjoin at hg
  cases hcb : Drv.get c.nary b with
  | none =>
    rw [hcb, Option.or] at hg
    exact naryOKBL_mono (hQ b s nm hg hinl) (gneed_join hsame)
  | some s1 =>
    rw [hcb, Option.or] at hg
    cases hg
    cases h0 : Drv.get c0.nary b with
    | some s0 =>
      have h1 := hkeep b s0 h0
      rw [hcb] at h1
      cases h1
      exact naryOKBL_mono (hQ b s nm (hsub b s h0) hinl) (gneed_join hsame)
    | none =>
      exact naryOKBL_mono
        (naryOKBL_of_run_made hhot htb hls hcov hpart hw hc0 h hen hK hcb h0 hinl (hcl b nm h0 hinl)
          (hrest b nm h0 hinl))
        (tabNeed_join c Q)

/-- **`MonoOKBL` of the code by subject that the driver builds**: `monoOKB_of_unary` (`BwdProgTop.lean`) with
`Env2` of the compiles of the log at every library; the environment of the witness is that of the compile by
subject, the same at every library. -/
theorem monoOKBL_of_unary {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {func : Bell} {c c' : Drv.Cache}
    {log log' : List Drv.Ev} {s : Straight TM}
    (h : Drv.compileUnary T fuel scc order func c log = some (s, c', log'))
    {need : Bell → Option NeedOrd}
    (hen : ∀ e ∈ log', ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ T e gul)
    (hK : ∀ e ∈ log', RunSpec.KonstL (e.env T) T.code)
    (hle : ∀ e ∈ log', e.kind = Kind.unary → ∀ a nd, (e.env T).need a = some nd → need a = some nd) :
    ∃ nm, T.code func = some nm ∧ RunSpec.MonoOKBL (gul := gul) need T.code nm s := by
  obtain ⟨e, nm, he, hk, -, hc, hu⟩ := compileUnary_ev h
  exact ⟨nm, hc, e.env T, sndOf T.code, hle e he hk, fun lib' => (hen e he lib').1.1, hu, (hen e he libS).2.1,
    (hen e he libS).2.2, hK e he⟩

#print axioms naryOKB_mono
#print axioms monoOKBL_of_unary
#print axioms NaryOKBL.toNaryOKL
#print axioms naryOKBL_of_run_made
#print axioms naryOKBL_ghost_step
#print axioms naryOKB_of_run_made
#print axioms naryOKB_ghost_step

end Formalization.SkaModel.Total
