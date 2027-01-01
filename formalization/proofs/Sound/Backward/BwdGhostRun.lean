import proofs.Total.GhostRun
import proofs.Sound.Backward.BwdProgTop
import proofs.Sound.Backward.BwdLiftTop
import proofs.Sound.Compile.FinRetsLog

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The run of the driver at the ghost table, with what the converse takes

`NaryBorn` (`proofs/Sound/Compile/FinGhostTab.lean`) says of an entry of the ghost table that it is `RunSpec.NaryOK` of
its nomm at the table read off the state.  The backward half of the contract takes more of the environment of the
compile, (PURE-T) and (SURE-READ-T), and takes ONE environment that is right at every library: `NaryOKBL`
(`BwdLiftTop.lean`, used by the backward clause at every gate, `BwdLiftContract.lean`).  The environment of the
witness is `ovr (e.env T) b ..` of a compile `e` of the log, which does not depend on the library or on the gate.

* `naryOKBL_mono`: `NaryOKBL` is monotone in the needs and in the shapes of the two tables.
* `naryOKBL_of_run_made`: an entry that a run of the driver made is `NaryOKBL` at the needs of the cache behind the
  run and the table of shapes of the cache it started from (the driver does not write `rets.cache`, and every
  compile of the log read it: `compileAll_env_rets`, `proofs/Sound/Compile/FinRetsLog.lean`).  The shape `mine` of
  the member is an entry of that table, so it is true of the products of the bell at every library when the table
  is (`hrs0`, P1 of the start cache; `compileAll_mine_sound`).  The premise on the environments is `Env2` of every compile of the log at every library (`envT_of_run_tabX`
  at each library, from the joint invariant and (SURE-READ), (SURE-READ-T) of the start cache at each library).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.Compiler (TreapMap)

variable {gul : Noun}

/-! ## One environment at every library -/

/-- **`NaryOKBL` is monotone in the needs and in the shapes of the two tables.** -/
theorem naryOKBL_mono {need need' : Bell → Option NeedOrd} {rts rts' : Bell → Option Rets}
    {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {s : Straight TM} (h : RunSpec.NaryOKBL (gul := gul) need rts code b nm s)
    (hle : ∀ a nd, need a = some nd → need' a = some nd) (hrl : ∀ a r, rts a = some r → rts' a = some r) :
    RunSpec.NaryOKBL (gul := gul) need' rts' code b nm s := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, fun a nd ha => hle a nd (h1 a nd ha), h2, h3, h4, h5,
    h6, h7, h8, h9, h10, fun a r ha => hrl a r (h11 a r ha), h12⟩

/-- **`MonoOKBL` is monotone in the needs and in the shapes of the two tables.** -/
theorem monoOKBL_mono {need need' : Bell → Option NeedOrd} {rts rts' : Bell → Option Rets}
    {code : Bell → Option Nomm} {nm : Nomm}
    {s : Straight TM} (h : RunSpec.MonoOKBL (gul := gul) need rts code nm s)
    (hle : ∀ a nd, need a = some nd → need' a = some nd) (hrl : ∀ a r, rts a = some r → rts' a = some r) :
    RunSpec.MonoOKBL (gul := gul) need' rts' code nm s := by
  obtain ⟨env, snd, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨env, snd, fun a nd ha => hle a nd (h1 a nd ha), h2, h3, h4, h5, h6, fun a r ha => hrl a r (h7 a r ha)⟩

/-- **`RunSpec.NaryOKBL` of an entry that the run made**, from `Env2` of the compiles of the
log at every library; the environment of the witness is the same at every library.  The table of shapes is the one
of the start cache. -/
theorem naryOKBL_of_run_made {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0) (hrs0 : ∀ lib' : Lib, RetsAllSound lib' (Drv.get c0.rets))
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hen : ∀ e ∈ log, ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ T e gul)
    (hK : ∀ e ∈ log, RunSpec.KonstL (e.env T) T.code)
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    RunSpec.NaryOKBL (gul := gul) (Drv.tabNeed c) (Drv.get c0.rets) T.code b nm s := by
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
        rw [ite_eq_left rfl]
        obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
        rw [h1, h2]
      · rw [ite_eq_right hab]
    have hm' : memberDone (ovr (e.env T) e.b (Drv.tabNeed c e.b)) (sndOf T.code) e.b nm (T.held e.b).1 (T.held e.b).2 e.keep
        (Drv.get e.c.sure e.b)
        (Drv.get e.ml e.b) NeedOrd.none = some out := by
      unfold ovr
      rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
      exact hm
    refine ⟨ovr (e.env T) e.b (Drv.tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, _, _, out, ?_, fun lib' => ?_,
      fun lib' => (hen e he lib').1.2, hc', hm', rfl, fun pes S => ?_, (hen e he libS).2.1, (hen e he libS).2.2,
      fun lib' b n trap hk => hK e he lib' b n trap hk,
      fun a r ha => Drv.compileAll_env_rets h e he a r ha,
      fun lib' => Drv.compileAll_mine_sound h (hrs0 lib') e he⟩
    · intro a nd hn'
      rw [ovr_need] at hn'
      by_cases hab : a = e.b
      · rw [ite_eq_left hab] at hn'; rw [hab]; exact hn'
      · rw [ite_eq_right hab] at hn'; exact htab.1 a nd hab hn'
    · refine @envOK_ovr lib' ⟨⟩ gul _ _ _ _ _ (hen e he lib').1.1 (hen e he lib').1.2 (fun n hn' => ?_)
        (cacheOK_sure (hlok e he).c e.b)
      rw [htb'] at hn'
      cases hn'
      exact hcok.nary e.b out.str hg
    · exact ⟨hrest e he hk rfl out pes S, fun _ => by rw [ovr_need, ite_eq_left rfl]; exact htb'⟩

end Formalization.SkaModel.Total
