import proofs.Sound.Compile.FinGhostJ
import proofs.Sound.Backward.BwdEnvTab
import proofs.Sound.Compile.FinMeanKonst
import proofs.Total.RetsShapeSt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step of the joint ghost table with the births of the backward clause

The step of the joint ghost table over a poke, for the births `NaryBornL` / `MonoBornL`
(`proofs/Sound/Backward/BwdGhostJ.lean`): ONE environment that is right at every library, with (PURE-T) and (SURE-READ-T) of
it.  The proof has two parts: the run and the table once (`Total.ghost_poke_run`, free of library and gate), the gated facts at
every library, the run given.

The step carries ONE more clause of the invariant of the state: **(GK-READ-T)**, `ReadStT`:
every entry of `sure.cache` is (SURE-READ-T) at the code table of the state (the total form of the clause `rd` of
`GhostTab`).  The environment of a compile of a run reads `sure.cache` of the start cache, so (SURE-READ-T) of the
environment needs it of the start cache (`Drv.ReadOK2`, `envT_of_run_tabX`).  It is kept by the pokes
(`readStT_old`: the old entries at the code table behind, `nommF_grow`; `runAt_readT`: the entries of the run,
`compileAll_rd2`), so the step below takes it at the state before and gives it at the state behind:
`ReadStTJ` at every library and gate.

* `sureReadAtT_scan`: (SURE-READ-T) of an entry across the scan.
* `naryOKBL_made_pure`: `NaryOKBL` of an entry that a run made, with the nomm `+inlined` gives its bell.
* `runAt_ghostL`: an entry a run `RunAt` made is `NaryOKBL` at every table read off the state.
* `monoOKBL_of_unary_start`, `monoCert_monoOKBL`: the straight of a certificate is `MonoOKBL`.
* `ghost_pokeL`: the step over a `%dire` or `%full` poke, with `NaryBornL` / `MonoBornL` at every gate.
* `ghost_fastL`: the `.fast` clause with (GK-READ-T).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-! ## (GK-READ-T) -/

/-- **(GK-READ-T)**: every entry of `sure.cache` is (SURE-READ-T) at the code table of the state. -/
def ReadStT (st : CSt M TM (JX M Total.Regs) H (CRX M)) (gul : Noun := A 0) : Prop :=
  ∀ b sur, Treap.get st.cache.rest.sure b = some sur → Drv.SureReadAtT (gul := gul) (realOf st.long.code) b sur

/-- (GK-READ-T) at every library and scry gate. -/
def ReadStTJ (st : CSt M TM (JX M Total.Regs) H (CRX M)) : Prop :=
  ∀ (lib' : Lib) (gul : Noun), haveI : Comp.LibAt lib' := ⟨⟩; ReadStT (libS := lib') (gul := gul) st

/-- (SURE-READ) and (SURE-READ-T) of every entry of `sure.cache` of a cache of the driver, at a code table, at
every library. -/
def ReadL (code : Bell → Option Nomm) (c0 : Drv.Cache) (gul : Noun) : Prop :=
  ∀ lib' : Lib, haveI : Comp.LibAt lib' := ⟨⟩
    ∀ b sur, Drv.get c0.sure b = some sur →
      Drv.SureReadAt (libS := lib') (gul := gul) code b sur ∧ Drv.SureReadAtT (libS := lib') (gul := gul) code b sur

/-- **(SURE-READ-T) of an entry of `sure.cache` across the scan**: the total counterpart of `Total.sureReadAt_scan`. -/
theorem sureReadAtT_scan {L L' : LongB M}
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) {b : Bell} {sur : NeedOrd} (hb : ∃ e, Treap.get L.code b = some e)
    (h : Drv.SureReadAtT (gul := gul) (realOf L.code) b sur) :
    Drv.SureReadAtT (gul := gul) (realOf L'.code) b sur := by
  have hext : ∀ b nb, realOf L.code b = some nb → realOf L'.code b = some nb := by
    intro b nb hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp [realOf, hold b e he]
  intro nb hnb x hx z a hz hs t
  obtain ⟨e0, he0⟩ := hb
  have hnb0 : realOf L.code b = some e0.nomm := by simp [realOf, he0]
  rw [hext b _ hnb0] at hnb
  cases hnb
  obtain ⟨m, hm⟩ := h e0.nomm hnb0 x hx z a hz hs t
  exact ⟨m, by rw [nommF_grow libT gul hext (codeIn_real hcov hin) m e0.nomm (codeIn_real hcov hin b _ hnb0) t x]; exact hm⟩

/-- **An entry of `sure.cache` before a `%dire` or a `%full` poke is (SURE-READ-T) at the code table behind.** -/
theorem readStT_old (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    {st st' : StX M H} {o : Ovum} {p : Prod TM}
    (hI : InvM (gul := gul) libT st) (hRT : ReadStT (gul := gul) st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    ∀ b sur, Drv.get (cacheOf st.cache).sure b = some sur →
      Drv.SureReadAtT (gul := gul) (realOf st'.long.code) b sur := by
  obtain ⟨hG, hkeep, -⟩ := pokeRunI A0 st o p st' hI ho hp
  have hJ := hI.w.inv.inv.inv.inv
  intro b sur h
  have h1 : Treap.get st.cache.rest.sure b = some sur := by rw [← h]; exact (get_tap _ _).symm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hI.w.dom b (by rw [h]; rfl))
  have h3 : Treap.get st.cache.nary b = some s := by rw [← hs]; exact (get_tap _ _).symm
  exact sureReadAtT_scan hG.code hJ.cover hJ.callsIn (hI.n.inv.naryK b s h3) (hRT b sur h1)

/-! ## (1): an entry that a run made -/

/-- **`RunSpec.NaryOKBL` of an entry that the run made**, at the needs of the cache behind the run and the table
of shapes of the start cache, with the nomm
that `+inlined` gives its bell: `Total.naryOK_made_pure` at one environment for every library. -/
theorem naryOKBL_made_pure {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0) (hrs0 : ∀ lib' : Lib, RetsAllSound lib' (Drv.get c0.rets))
    (h : Drv.compileAll T fuel l c0 [] = some (c, log))
    (hen : ∀ e ∈ log, ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ T e gul)
    (hK : ∀ e ∈ log, RunSpec.KonstL (e.env T) T.code) {b : Bell} {s : Straight TM}
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none) :
    ∃ nm, T.inl b = some nm ∧ RunSpec.NaryOKBL (gul := gul) (Drv.tabNeed c) (Drv.get c0.rets) T.code b nm s := by
  have hT : HotOK T :=
    ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
  have hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2 := fun so hso => (hcov so hso).mem
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm, out, hinl, hm, rfl⟩
  · rw [hnew] at ho
    cases ho
  · subst hb
    refine ⟨nm, hinl, Total.naryOKBL_of_run_made hhot htb hls hcov hpart hw hc0 hrs0 h hen hK hg hnew hinl ?_ ?_⟩
    · intro e' he' hk' hb'
      have htb' : Drv.tabNeed c e'.b = some out.str.need := by rw [hb']; unfold Drv.tabNeed; rw [hg]; rfl
      have hinl' : T.inl e'.b = some nm := by rw [hb']; exact hinl
      have hcl := cls_of_run (gul := gul) hT htb hn hmem hls hc0 h he' hk' hinl' htb'
      rw [hb'] at hcl
      exact hcl
    · intro e' he' hk' hb' out' pes S
      exact capeNorm_of_run htb hn hmem hls h he hk S

/-- **(K) at every environment of a compile on the table read off a state of the pokes**, at every library:
`mackRel_tabX`. -/
theorem konstL_tabX {L : LongB M} {j : JX M Total.Regs}
    (hP : ∀ lib' : Lib, haveI : Comp.LibAt lib' := ⟨⟩; InvPS (libS := lib') (gul := gul) L)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) (e : Drv.Ev) :
    RunSpec.KonstL (e.env (tabX sccFuelX L j sccs scc inl)) (tabX sccFuelX L j sccs scc inl).code := by
  intro lib' b n trap hk hb hfit hcell
  obtain ⟨nb, hb⟩ := hb
  obtain ⟨t0, hcell⟩ := hcell
  haveI : Comp.LibAt lib' := ⟨⟩
  -- the constant of `+mean-konst` does not read the shape `mine` of the member
  have hk' : meanKonst (Drv.envOf (tabX sccFuelX L j sccs scc inl) e.scc e.ml e.top e.c) b = some n := hk
  exact mackRel_tabX (libS := lib') (gul := gul) (hP lib') sccFuelX sccs scc inl hk' hb hfit hcell

/-- **(1) Behind a run at a state with `InvPS` at every library**, from a start cache with
(SURE-READ) and (SURE-READ-T) at every library: an entry the run made is `NaryOKBL` at the needs of the cache
behind and any table `P` that has the shapes the run reads (`DrvRetsLe`: the table `rt` of the `RunAt`), at every
table read off the state. -/
theorem runAt_ghostL {L : LongB M} {j : JX M Total.Regs}
    (hP : ∀ lib' : Lib, haveI : Comp.LibAt lib' := ⟨⟩; InvPS (libS := lib') (gul := gul) L)
    {c0 c : Drv.Cache} {l : List (List Bell × List Bell)} (h : RunAt L j c0 l c)
    (hr0 : ReadL (realOf L.code) c0 gul)
    (hrs0 : ∀ lib' : Lib, RetsAllSound lib' (Drv.get c0.rets)) {P : RetsOf} (hle : DrvRetsLe L j c0.rets P)
    {b : Bell} {s : Straight TM}
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) (hi : InlInv L j inl)
    (hT' : SccT L.code (sccX sccFuelX L sccs scc)) :
    ∃ nm : Nomm, (tabX sccFuelX L j sccs scc inl).inl b = some nm ∧
      RunSpec.NaryOKBL (gul := gul) (Drv.tabNeed c) P (tabX sccFuelX L j sccs scc inl).code b nm s := by
  obtain ⟨sccs0, scc0, fuel, log, rt, hT, hl, hrt, hls, hcv, hpart, hwh, hc0, hrun⟩ := h
  have hrs : ∀ lib' : Lib, RetsAllSound lib' (Drv.get rt) := fun lib' => by
    haveI : Comp.LibAt lib' := ⟨⟩
    exact drvRets_soundX (libS := lib') (hP lib').invP.invK (hrs0 lib') hrt
  have hi0 : InlInv L j (Treap.empty : M Bell Nomm) := inlInv_empty L j
  have hE : tabX sccFuelX L j sccs0 scc0 (Treap.empty : M Bell Nomm) = tabX0 sccFuelX L j sccs0 scc0 :=
    tabX_eq hi0 hT
  rw [← hE] at hls hcv hrun
  have hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2 := fun so hso => (hcv so hso).mem
  have hPs : InvPS (gul := gul) L := hP libS
  have htb := tabOK_tabX hPs.invP.invK.invB (j := j) sccFuelX sccs0 scc0 (Treap.empty : M Bell Nomm)
  have hen : ∀ e ∈ log, ∀ lib' : Lib,
      @Drv.Env2 lib' ⟨⟩ (tabX sccFuelX L j sccs0 scc0 (Treap.empty : M Bell Nomm)) e gul := by
    intro e he lib'
    haveI : Comp.LibAt lib' := ⟨⟩
    exact envT_of_run_tabX (libS := lib') (gul := gul) (hP lib') hi0 hT hsame hls hc0
      ⟨⟨fun b sur hb => (hr0 lib' b sur hb).1,
          RunSpec.envRets_of_sound (libS := lib')
            (codeOKS_tabX (hP lib').invP.invK sccFuelX j sccs0 scc0 _).toCodeOK (hrs lib') gul⟩,
        fun b sur hb => (hr0 lib' b sur hb).2⟩ hrun e he
  rw [tabX_eq hi hT', tabX0_scc hT hT', ← hE]
  obtain ⟨nm, hnm, hok⟩ := naryOKBL_made_pure (tabX_hot sccFuelX L j sccs0 scc0 _)
    (sockNorm_tabX hPs.invP.invK.invB sccFuelX j sccs0 scc0 _) htb hls hcv hpart hwh hc0 hrs hrun hen
    (fun e _ => konstL_tabX hP sccs0 scc0 _ e) hg hnew
  exact ⟨nm, hnm, Total.naryOKBL_mono hok (fun _ _ h => h) (hle sccs0 scc0 rt hT hrt)⟩

/-- **Behind a run at a state with `InvPS`**, from a start cache with (SURE-READ) and (SURE-READ-T): the cache
behind has (SURE-READ-T).  At the section's library and gate. -/
theorem runAt_readT {L : LongB M} {j : JX M Total.Regs} (hP : InvPS (gul := gul) L) {c0 c : Drv.Cache}
    {l : List (List Bell × List Bell)} (h : RunAt L j c0 l c)
    (hr0 : ∀ b sur, Drv.get c0.sure b = some sur → Drv.SureReadAt (gul := gul) (realOf L.code) b sur)
    (hr0T : ∀ b sur, Drv.get c0.sure b = some sur → Drv.SureReadAtT (gul := gul) (realOf L.code) b sur)
    (hrs0 : RetsAllSound libT (Drv.get c0.rets)) :
    ∀ b sur, Drv.get c.sure b = some sur → Drv.SureReadAtT (gul := gul) (realOf L.code) b sur := by
  obtain ⟨sccs0, scc0, fuel, log, rt, hT, hl, hrt, hls, hcv, hpart, hwh, hc0, hrun⟩ := h
  have hrs : RetsAllSound libT (Drv.get rt) := drvRets_soundX hP.invP.invK hrs0 hrt
  have hi0 : InlInv L j (Treap.empty : M Bell Nomm) := inlInv_empty L j
  have hE : tabX sccFuelX L j sccs0 scc0 (Treap.empty : M Bell Nomm) = tabX0 sccFuelX L j sccs0 scc0 :=
    tabX_eq hi0 hT
  rw [← hE] at hls hcv hrun
  have hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2 := fun so hso => (hcv so hso).mem
  have htb := tabOK_tabX hP.invP.invK.invB (j := j) sccFuelX sccs0 scc0 (Treap.empty : M Bell Nomm)
  exact (compileAll_rd2 (gul := gul) (rdHyp2_tabX hP hi0 hT) htb l ⟨c0.nary, c0.sure, rt⟩ [] c log hc0
    (fun _ h => by cases h)
    ⟨⟨hr0, RunSpec.envRets_of_sound (codeOKS_tabX hP.invP.invK sccFuelX j sccs0 scc0 _).toCodeOK hrs gul⟩, hr0T⟩
    (fun _ h => by cases h) hsame hls hrun).2.1.2

/-! ## (2): the straight of a certificate -/

/-- **`MonoOKBL` of the code by subject that the driver builds**, at the needs of the cache behind and a table that
has the shapes its compiles read:
`monoOK_of_unary_start` at one environment for every library. -/
theorem monoOKBL_of_unary_start {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {c : Drv.Cache} {log : List Drv.Ev} {scc order : List Bell}
    {func : Bell} {s : Straight TM} {c' : Drv.Cache} {log' : List Drv.Ev}
    (hu : Drv.compileUnary T fuel scc order func c log = some (s, c', log'))
    (hen : ∀ e ∈ log', ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ T e gul)
    (hK : ∀ e ∈ log', RunSpec.KonstL (e.env T) T.code) {rts : Bell → Option Rets}
    (hrl : ∀ e ∈ log', ∀ a r, (e.env T).rets a = some r → rts a = some r) :
    ∃ nm, T.code func = some nm ∧ RunSpec.MonoOKBL (gul := gul) (Drv.tabNeed c') rts T.code nm s := by
  unfold Drv.compileUnary at hu
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨⟨fin, c1, log1⟩, h1, nm, hnm, hu⟩ := hu
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨s', hs', rfl, rfl, rfl⟩ := hu
  exact ⟨nm, hnm, _, sndOf T.code, compileUnary_tab hhot h1, fun lib' => (hen _ List.mem_cons_self lib').1.1, hs',
    (hen _ List.mem_cons_self libS).2.1, (hen _ List.mem_cons_self libS).2.2, hK _ List.mem_cons_self,
    hrl _ List.mem_cons_self⟩

/-- **(2) The gated fact of a certificate at one environment for every library**: under `InvPS` of
the state at every library and (SURE-READ), (SURE-READ-T) of the start cache at every library, the straight of the
certificate is `MonoOKBL` of the nomm of `func` in the code table, at the needs of the run's cache and any table
`P` that has the shapes the run reads (`DrvRetsLe`). -/
theorem monoCert_monoOKBL {L : LongB M} {j : JX M Total.Regs} {c0 cf : Drv.Cache}
    {l' : List (List Bell × List Bell)} {func : Bell} {s : Straight TM} (h : MonoCert L j c0 l' cf func s)
    (hP : ∀ lib' : Lib, haveI : Comp.LibAt lib' := ⟨⟩; InvPS (libS := lib') (gul := gul) L)
    (hr0 : ReadL (realOf L.code) c0 gul)
    (hrs0 : ∀ lib' : Lib, RetsAllSound lib' (Drv.get c0.rets)) {P : RetsOf} (hle : DrvRetsLe L j c0.rets P) :
    ∃ nm, realOf L.code func = some nm ∧
      RunSpec.MonoOKBL (gul := gul) (Drv.tabNeed cf) P (realOf L.code) nm s := by
  obtain ⟨sccs, scc, inl, fuel, l, sc, order, cq, logq, log', rt, -, hi, hT, hrt, hsame, hls, hc0, h, hu⟩ := h
  have hrs : ∀ lib' : Lib, RetsAllSound lib' (Drv.get rt) := fun lib' => by
    haveI : Comp.LibAt lib' := ⟨⟩
    exact drvRets_soundX (libS := lib') (hP lib').invP.invK (hrs0 lib') hrt
  have hen : ∀ e ∈ log', ∀ lib' : Lib, @Drv.Env2 lib' ⟨⟩ (tabX sccFuelX L j sccs scc inl) e gul := by
    intro e he lib'
    haveI : Comp.LibAt lib' := ⟨⟩
    exact envT_of_unary_tabX (libS := lib') (gul := gul) (hP lib') hi hT hsame hls hc0
      ⟨⟨fun b sur hb => (hr0 lib' b sur hb).1,
          RunSpec.envRets_of_sound (libS := lib')
            (codeOKS_tabX (hP lib').invP.invK sccFuelX j sccs scc inl).toCodeOK (hrs lib') gul⟩,
        fun b sur hb => (hr0 lib' b sur hb).2⟩ h hu e he
  obtain ⟨nm, hnm, hm⟩ := monoOKBL_of_unary_start (tabX_hot sccFuelX L j sccs scc inl) hu hen
    (fun e _ => konstL_tabX hP sccs scc inl e) (Drv.compileUnary_env_rets h hu)
  exact ⟨nm, hnm, Total.monoOKBL_mono hm (fun _ _ h => h) (hle sccs scc rt hT hrt)⟩

/-! ## (GK-READ-T) of the state behind a poke -/

/-- **(GK-READ-T) of the state behind a `%dire` or a `%full` poke whose cache is the cache before.** -/
theorem readStT_same (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    {st st' : StX M H} {o : Ovum} {p : Prod TM}
    (hI : InvM (gul := gul) libT st) (hRT : ReadStT (gul := gul) st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st'))
    (e : cacheOf st'.cache = cacheOf st.cache) : ReadStT (gul := gul) st' := by
  have rdOldT := readStT_old A0 hI hRT ho hp
  intro b sur h
  have h' : Drv.get (cacheOf st'.cache).sure b = some sur := by rw [← h]; exact get_tap _ _
  rw [e] at h'
  exact rdOldT b sur h'

/-- **(GK-READ-T) of the state behind a `%dire` or a `%full` poke, the run GIVEN**: an old entry by
`readStT_old`, an entry of the run by `runAt_readT`.  At the section's library and gate. -/
theorem readStT_at (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvM (gul := gul) libT st) (hI' : InvM (gul := gul) libT st')
    (hQ : GhostAt (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    (hRd : ReadSt (gul := gul) st) (hRT : ReadStT (gul := gul) st)
    (hRt : RetsAllSound libT (Drv.get (cacheOf st.cache).rets))
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st'))
    {l2 : List (List Bell × List Bell)} {c2 : Drv.Cache}
    (R2 : RunAt st'.long st'.jets (cacheOf st.cache) l2 c2)
    (hnew : ∀ b s, Drv.get (cacheOf st'.cache).nary b = some s →
      Drv.get (cacheOf st.cache).nary b = some s ∨
      ((∃ so ∈ l2, b ∈ so.1) ∧ Drv.get c2.nary b = some s ∧
        Drv.get (cacheOf st'.cache).sure b = Drv.get c2.sure b)) :
    ReadStT (gul := gul) st' := by
  obtain ⟨entOld, rdOld⟩ := ghost_old A0 hI hQ hRd ho hp
  have rdOldT := readStT_old A0 hI hRT ho hp
  obtain ⟨hG, hkeep, -⟩ := pokeRunI A0 st o p st' hI ho hp
  have rd2 := runAt_readT hI'.ps R2 rdOld rdOldT hRt
  intro b sur h
  have h' : Drv.get (cacheOf st'.cache).sure b = some sur := by rw [← h]; exact get_tap _ _
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hI'.w.dom b (by rw [h']; rfl))
  rcases hnew b s hs with h1 | ⟨-, -, hsu⟩
  · rw [(hkeep b s h1).2] at h'
    exact rdOldT b sur h'
  · rw [hsu] at h'
    exact rd2 b sur h'

/-- (GK-READ-T) of a state whose cache is dropped. -/
theorem readStT_fast_drop {st st' : StX M H} (hc : st'.cache = dropCache st.cache) : ReadStT (gul := gul) st' := by
  intro b sur h
  rw [hc] at h
  simp [dropCache, Treap.get_empty] at h

/-- (GK-READ-T) of a state with the same `long-ska` and the same cache. -/
theorem readStT_fast_same {st st' : StX M H} (hR : ReadStT (gul := gul) st) (hl : st'.long = st.long)
    (hc : st'.cache = st.cache) : ReadStT (gul := gul) st' := by
  intro b sur h
  rw [hc] at h
  rw [hl]
  exact hR b sur h

/-! ## The step -/

/-- **A table of shapes that does not read `reg.jets`**: the state with another `reg` has the same table.  At
the instance the table is `Total.shapeSt`, which reads `long-ska`, `cole.jets`, `held.jets` and two caches
(`shapeSt_reg`). -/
def TabReg (tab : StX M H → RetsOf) : Prop :=
  ∀ (st : StX M H) (r : Total.Regs), tab ({ st with jets := ⟨r, st.jets.cole, st.jets.held⟩ } : StX M H) = tab st

/-- **The table of shapes of the instance does not read `reg.jets`.** -/
theorem shapeSt_reg : TabReg (M := M) (H := H) Total.shapeSt := fun st r => rfl

/-- **A `%fast` poke of the instance, with a table of shapes**: it empties the caches of straights, or it keeps
the cache, `long-ska`, the needs a `%dire` answers with and every table of shapes that does not read `reg.jets`.
(The text of `Total.fast_needOf`, `proofs/Total/DireReg.lean`, with two more conjuncts; from P4.) -/
theorem fast_needOf_tab (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) {tab : StX M H → RetsOf} (hTab : TabReg tab)
    {st st' : StX M H} {reset : Bool} {p : Noun} {out : Prod TM}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) :
    st'.cache = dropCache st.cache ∨
      (st'.cache = st.cache ∧ st'.long = st.long ∧
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) opt) st' =
          SkaModel.needOf (pokeSF (armsI A0 env fold frozen) opt) st ∧ tab st' = tab st) := by
  have hp' : (fastPokeN st reset p).map (fun q => ((Prod.nil : Prod TM),
      ({ st with jets := q.1, cache := q.2 } : StX M H))) = some (out, st') := hp
  simp only [Option.map_eq_some_iff] at hp'
  obtain ⟨q, hq, he⟩ := hp'
  have hst : st' = { st with jets := q.1, cache := q.2 } := (congrArg Prod.snd he).symm
  subst hst
  unfold fastPokeN at hq
  simp only [Option.bind_eq_some_iff] at hq
  obtain ⟨reg, -, hq⟩ := hq
  by_cases hr : reset = true
  · rw [ite_eq_left hr] at hq
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨cole, -, rfl⟩ := hq
    by_cases ht : Treap.tap cole = Treap.tap st.jets.cole
    · right
      have hc : cole = st.jets.cole := treap_eq_of_tap ht
      subst hc
      refine ⟨ite_eq_left rfl, rfl, ?_⟩
      simp only [ite_eq_left]
      exact ⟨Total.needOf_reg A0 env fold frozen opt st _, hTab st _⟩
    · left
      exact ite_eq_right ht
  · rw [ite_eq_right hr] at hq
    cases hq
    exact Or.inr ⟨rfl, rfl, Total.needOf_reg A0 env fold frozen opt st _, hTab st _⟩

/-- **The `.fast` clause of the step of the joint ghost table, with (GK-READ-T)**, at a table of shapes that does
not read `reg.jets`. -/
theorem ghost_fastL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    {tab : StX M H → RetsOf} (hTab : TabReg tab)
    {st st' : StX M H} {Q : Bell → Option (Straight TM)} {reset : Bool} {p : Noun} {out : Prod TM}
    (hQ : GhostTabJ st Q) (hRT : ReadStTJ st)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast reset p) = some (out, st')) :
    ∃ Q', (GhostTabJ st' Q' ∧ ReadStTJ st') ∧
      (Q' = (fun _ => none) ∨ (Q' = Q ∧
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' =
          SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ tab st' = tab st)) := by
  rcases fast_needOf_tab A0 env fold frozen _ hTab hp with hc | ⟨hc, hl, hn, ht⟩
  · refine ⟨fun _ => none, ⟨fun lib' gul => ?_, fun lib' gul => ?_⟩, Or.inl rfl⟩
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact ghost_fast_drop (libS := lib') (gul := gul) hc
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact readStT_fast_drop (libS := lib') (gul := gul) hc
  · refine ⟨Q, ⟨fun lib' gul => ?_, fun lib' gul => ?_⟩, Or.inr ⟨rfl, hn, ht⟩⟩
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact ghost_fast_same (libS := lib') (gul := gul) (hQ lib' gul) hl hc
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact readStT_fast_same (libS := lib') (gul := gul) (hRT lib' gul) hl hc

/-- **The step of the joint ghost table over a `%dire` or a `%full` poke, with the births of the backward
clause**: (GK-READ-T) is taken at the state before and given at the state behind, and the births are
`NaryBornL` / `MonoBornL` at every gate (ONE environment for every library, (PURE-T) and (SURE-READ-T) of it), at
any table of shapes `P'` that has the shapes the poke's run reads (`hP'`, `DrvRetsLe`: the table that `+rets-scc`
at the SCCs of all bells of the code table gives from `rets.cache` of the state before). -/
theorem ghost_pokeL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q) (hRT : ReadStTJ st)
    {P' : RetsOf} (hP' : DrvRetsLe st'.long st'.jets (cacheOf st.cache).rets P')
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    ∃ Q', GhostTabJ st' Q' ∧ ReadStTJ st' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ ∀ gul, NaryBornL st' Q' P' a s gul) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s →
        Treap.get st.cache.mono a = some s ∨ ∀ gul, MonoBornL st' Q' P' a s gul := by
  have hI' : InvJ st' := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · exact (pokeKeepsJ A0 hsoft hW hWN hF _).dire st b2 m2 p st' hI hp
    · exact (pokeKeepsJ A0 hsoft hW hWN hF _).full st s f p st' hI hp
  -- the run and the table, ONCE: at the row library and the gate `A 0` (the conclusion names neither)
  have once := by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact ghost_poke_run (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) (hQ Comp.libRow (A 0)) ho hp
  -- the two reads of the cache before, at the code table behind, at every library
  have rdL : ∀ gul, ReadL (realOf st'.long.code) (cacheOf st.cache) gul := fun gul lib' => by
    haveI : Comp.LibAt lib' := ⟨⟩
    intro b sur h
    exact ⟨(ghost_old (libS := lib') (gul := gul) A0 (hI lib' gul) (hQ lib' gul) (hQ lib' gul).rd ho hp).2
        b sur h,
      readStT_old (libS := lib') (gul := gul) A0 (hI lib' gul) (hRT lib' gul) ho hp b sur h⟩
  have hPs : ∀ gul, ∀ lib' : Lib, haveI : Comp.LibAt lib' := ⟨⟩
      InvPS (libS := lib') (gul := gul) st'.long := fun gul lib' => by
    haveI : Comp.LibAt lib' := ⟨⟩
    exact (hI' lib' gul).ps
  have hRt : ∀ lib' : Lib, RetsAllSound lib' (Drv.get (cacheOf st.cache).rets) :=
    fun lib' => @InvM.r lib' ⟨⟩ M _ H lib' st (A 0) (hI lib' (A 0))
  rcases once with ⟨e, hms⟩ | ⟨l2, c2, R2, hnew, hmb, ha, hneed, split, hle⟩
  · refine ⟨Q, fun lib' gul => ?_, fun lib' gul => ?_, fun a nd h => Or.inl h, fun a s h => Or.inl h,
      fun a s h => Or.inl (hms a s h)⟩
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact ghost_poke_same (libS := lib') (gul := gul) A0 (hI lib' gul) (hQ lib' gul) (hQ lib' gul).rd ho hp e
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact readStT_same (libS := lib') (gul := gul) A0 (hI lib' gul) (hRT lib' gul) ho hp e
  · have hle2 : ∀ a nd, Drv.tabNeed c2 a = some nd →
        gneed (fun b => (Drv.get c2.nary b).or (Q b)) a = some nd := by
      intro a nd ha
      unfold Drv.tabNeed at ha
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ha
      show ((Drv.get c2.nary a).or (Q a)).map (·.need) = some s'.need
      rw [hs']
      rfl
    refine ⟨fun b => (Drv.get c2.nary b).or (Q b), fun lib' gul => ?_, fun lib' gul => ?_, hneed,
      fun b s hq => ?_, fun a s h => ?_⟩
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact (ghost_poke_at (libS := lib') (gul := gul) A0 (hI lib' gul) (hI' lib' gul) (hQ lib' gul)
        (hQ lib' gul).rd ho hp R2 hnew ha split hle hP').1
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact readStT_at (libS := lib') (gul := gul) A0 (hI lib' gul) (hI' lib' gul) (hQ lib' gul)
        (hQ lib' gul).rd (hRT lib' gul) (hRt lib') ho hp R2 hnew
    · rcases split b s hq with h | h
      · exact Or.inl h
      · refine Or.inr (fun gul => ?_)
        have ⟨sccs0, scc0, _, _, _, hT0, _⟩ := R2
        have hJ' := (hI' libS gul).w.inv.inv.inv.inv
        obtain ⟨nm, h1, h3⟩ := runAt_ghostL (hPs gul) R2 (rdL gul) hRt hP' h.1 h.2 sccs0 scc0 _ hJ'.inl hT0
        exact ⟨sccs0, scc0, hT0, nm, h1, Total.naryOKBL_mono h3 hle2 (fun _ _ h => h)⟩
    · rcases hmb a s h with h | h
      · exact Or.inl h
      · refine Or.inr (fun gul => ?_)
        obtain ⟨nm, hnm, hM⟩ := monoCert_monoOKBL h (hPs gul) (rdL gul) hRt hP'
        exact ⟨nm, hnm, Total.monoOKBL_mono hM hle2 (fun _ _ h => h)⟩

/-! ## The top -/

/-- **The step of the joint ghost table with (GK-READ-T) and the births that both halves of the contract take.**
(GK-READ-T) is taken at every library and gate before the poke and given behind it.  `tab` is the table of shapes
that code is compiled against, read off a state (the `tab` of `Sound`, `proofs/Sound/Interpreter/Contract.lean`): a
birth behind a poke is at the table of the state behind. -/
structure GhostKeepsLT (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (tab : StX M H → RetsOf) : Prop where
  dire : ∀ st Q b m p st', InvJ st → GhostJ pk st Q → ReadStTJ st → pk st (Ovum.dire b m) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧ ReadStTJ st' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ ∀ gul, NaryBornL st' Q' (tab st') a s gul) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s →
        Treap.get st.cache.mono a = some s ∨ ∀ gul, MonoBornL st' Q' (tab st') a s gul
  full : ∀ st Q s f p st', InvJ st → GhostJ pk st Q → ReadStTJ st → pk st (Ovum.full s f) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧ ReadStTJ st' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ ∀ gul, NaryBornL st' Q' (tab st') a s gul) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s →
        Treap.get st.cache.mono a = some s ∨ ∀ gul, MonoBornL st' Q' (tab st') a s gul
  fast : ∀ st Q r q p st', InvJ st → GhostJ pk st Q → ReadStTJ st → pk st (Ovum.fast r q) = some (p, st') →
    ∃ Q', (GhostTabJ st' Q' ∧ ReadStTJ st') ∧
      (Q' = (fun _ => none) ∨ (Q' = Q ∧ SkaModel.needOf pk st' = SkaModel.needOf pk st ∧ tab st' = tab st))

/-- **The step with (GK-READ-T) and the births of the backward clause, at the instance**: a THEOREM.  `hsoft` is taken at
every library.

The truth of every entry of `rets.cache` at every library (P1) is the clause `r` of `InvM`.

`tab` is any table of shapes that does not read `reg.jets` (`hReg`) and that has, behind a `%dire` or a `%full`
poke, the shapes the run of the poke reads (`hTab`, (GK-TAB)).  Both are facts of the table of the instance,
`Total.shapeSt`: `shapeSt_reg` above, and `DrvRetsLe` at `shapeSt` of the state behind.  Neither reaches the top:
`Sound` of the instance is proved from the laws of the instance, which give them. -/
theorem ghostKeepsLT (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {tab : StX M H → RetsOf} (hReg : TabReg tab)
    (hTab : ∀ (st st' : StX M H) (o : Ovum) (p : Prod TM), InvJ st →
      ((∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f) →
      pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st') →
      DrvRetsLe st'.long st'.jets (cacheOf st.cache).rets (tab st')) :
    GhostKeepsLT (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) tab where
  dire := fun st Q b m p st' hI hQ hR hp =>
    ghost_pokeL A0 hsoft hW hWN hF hI hQ hR (hTab st st' _ p hI (Or.inl ⟨b, m, rfl⟩) hp)
      (Or.inl ⟨b, m, rfl⟩) hp
  full := fun st Q s f p st' hI hQ hR hp =>
    ghost_pokeL A0 hsoft hW hWN hF hI hQ hR (hTab st st' _ p hI (Or.inr ⟨s, f, rfl⟩) hp)
      (Or.inr ⟨s, f, rfl⟩) hp
  fast := fun st Q r q p st' _ hQ hR hp => ghost_fastL A0 env fold frozen hReg hQ.tab hR hp

/-- (GK-READ-T) of a state whose `sure.cache` has no entry. -/
theorem readStTJ_of_empty {st : StX M H}
    (h : ∀ b, Treap.get st.cache.rest.sure b = Option.none) : ReadStTJ st :=
  fun lib' gul b sur hb => by rw [h b] at hb; cases hb

end QRet
end SkaModel
end Formalization
