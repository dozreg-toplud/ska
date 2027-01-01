import proofs.Total.NeedKeepsI
import proofs.Total.DireReg
import proofs.Total.NommGrow
import proofs.Sound.Compile.FinCapeNorm
import proofs.Sound.Compile.FinDetPoke
import proofs.Sound.Optimizer.OptArm
import proofs.Sound.Compile.FinGhostTab
import proofs.Sound.Compile.FinMonoPoke
import proofs.Sound.Compile.FinRetsAt
import proofs.Sound.Compile.FinRetsLog

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step of the ghost table over the pokes of the instance

The final theorem needs, for each of the three pokes, a table `Q'` with the
clauses (a) to (c) of the ghost table (`GhostTab`) at the state behind, and a clause on its needs.  This file proves
it at the instance, with two choices:

* **(GK-READ)** the clause `ReadSt st` (every entry of `sure.cache` is `SureReadAt` at the code table of the
  state) travels with the ghost table: it is a hypothesis at the state before and a conclusion at the state behind.
* **(GK-BORN)** the step says of
  every entry of the new table that it is an entry of the old one or is BORN at the state behind
  (`QRet.NaryBorn`).
* **(M)** the step says of every entry of `mono.cache` behind a `%dire` or a `%full`
  poke that it is an entry before or is `QRet.MonoBorn` at the state behind, at the needs of the new table (the
  run's cache holds the needs the compile by subject read; the poke prunes `nary.cache` behind it).

What is proved:

* `naryOK_made_pure`: `NaryOK` at an entry the run MADE, with no premise on the entries of the start
  cache (`hold`);
* `RunAt.ghost`: behind a run at a state with `InvPS`, from a start cache with (SURE-READ): the cache behind has
  (SURE-READ), and an entry the run made is an entry of the table of trees and is `NaryOK` at every table read off
  the state, at the needs of the cache behind;
* `fast_shape`: the `.fast` clause (the empty table, or the same table with the same answers);
* (THE SPLIT, for the joint ghost table) `ghost_poke_run`: the run of the poke and the new table, with every fact of
  them that names NO library and NO scry gate (the conclusion is free of both); `ghost_old`, `ghost_poke_same`,
  `ghost_poke_at`: the gated facts, the run GIVEN.  `ghostKeepsLT` (`proofs/Sound/Backward/BwdGhostL.lean`) reads
  the first once and the others at every library and gate.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt Formalization.SkaModel.QRet
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-! ## The clause (GK-READ) -/

/-- **(GK-READ)**: every entry of `sure.cache` is (SURE-READ) at the code table of the state. -/
def ReadSt (st : CSt M TM (JX M Regs) H (CRX M)) (gul : Noun := A 0) : Prop :=
  ∀ b sur, Treap.get st.cache.rest.sure b = some sur → Drv.SureReadAt (gul := gul) (realOf st.long.code) b sur

/-- (a), (c) and (GK-READ) make `GhostTab`, with `ReadSt` beside it.  (`ReadSt` is the field `rd` of `GhostTab`; this
lemma serves the four places below that build a `GhostTab`.) -/
theorem ghostTab_rd {st : CSt M TM (JX M Regs) H (CRX M)} {Q : Bell → Option (Straight TM)}
    (sub : ∀ b s, Treap.get st.cache.nary b = some s → Q b = some s)
    (ent : ∀ b s, Q b = some s → TreeEnt (realOf st.long.code) (gneed Q) (PureS (realOf st.long.code)) b s.need)
    (rd : ReadSt (gul := gul) st) : GhostTab (gul := gul) st Q ∧ ReadSt (gul := gul) st :=
  ⟨⟨sub, ent, rd⟩, rd⟩

/-! ## An entry that a run made -/

/-- **`RunSpec.NaryOK` of an entry that the run made**, at the needs of the cache behind the run and the table of
shapes of the start cache (the driver does not write `rets.cache`, and every compile of the log read it:
`Drv.compileAll_env_rets`, `FinRetsLog.lean`), with the nomm that `+inlined` gives its bell, with no premise on the
entries of `nary.cache` of the start cache.  The shape `mine` of the member is the entry of the bell in that table,
or `~`, so it is true of the products of the bell by the second half of `Drv.ReadOK` at the start cache. -/
theorem naryOK_made_pure {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hp : PureTab (gul := gul) T)
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0) (hr0 : Drv.ReadOK (gul := gul) T c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {s : Straight TM}
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none) :
    ∃ nm, T.inl b = some nm ∧ RunSpec.NaryOK (gul := gul) (Drv.tabNeed c) (Drv.get c0.rets) T.code b nm s := by
  have hT : HotOK T :=
    ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
  have hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2 := fun so hso => (hcov so hso).mem
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm, out, hinl, hm, rfl⟩
  · rw [hnew] at ho
    cases ho
  · subst hb
    refine ⟨nm, hinl, ?_⟩
    obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
    have htab : TabAt T (Drv.tabNeed c) e := compileAll_tab_start hhot htb hls hcov hpart hw hc0 h e he hk
    obtain ⟨henv, hsr⟩ := env_of_run_pure_start hT hc hn hp hi htb hmem hls hc0 hr0 h e he
    have htb' : Drv.tabNeed c e.b = some out.str.need := by unfold Drv.tabNeed; rw [hg]; rfl
    obtain ⟨sf, hc'⟩ := cls_of_run hT htb hn hmem hls hc0 h he hk hinl htb'
    have hcong : ∀ a ∈ callsOf nm, (if a = e.b then Drv.tabNeed c e.b else (e.env T).need a) = (e.env T).need a := by
      intro a ha
      by_cases hab : a = e.b
      · subst hab
        rw [ite_eq_left rfl]
        obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
        rw [h1, h2]
      · rw [ite_eq_right hab]
    have hm' : memberDone (ovr (e.env T) e.b (Drv.tabNeed c e.b)) (sndOf T.code) e.b nm (T.held e.b).1 (T.held e.b).2
        e.keep (Drv.get e.c.sure e.b) (Drv.get e.ml e.b) NeedOrd.none = some out := by
      unfold ovr
      rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
      exact hm
    refine ⟨ovr (e.env T) e.b (Drv.tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, _, _, out, ?_, ?_, hsr, hc', hm',
      rfl, fun pes S => ?_, Drv.compileAll_env_rets h e he, ?_⟩
    · intro a nd hn'
      rw [ovr_need] at hn'
      by_cases hab : a = e.b
      · rw [ite_eq_left hab] at hn'; rw [hab]; exact hn'
      · rw [ite_eq_right hab] at hn'; exact htab.1 a nd hab hn'
    · refine envOK_ovr henv hsr (fun n hn' => ?_) (cacheOK_sure (hlok e he).c e.b)
      rw [htb'] at hn'
      cases hn'
      exact hcok.nary e.b out.str hg
    · exact ⟨capeNorm_of_run htb hn hmem hls h he hk S, fun _ => by rw [ovr_need, ite_eq_left rfl]; exact htb'⟩
    · -- the shape `mine` of the member: the entry of the bell in the table of the start cache, or `~`
      show RetsAt (libS := libS) T.code e.b e.mine gul
      have hmi : e.mine = (Drv.mineOf e.c e.b).getD Rets.one := by
        unfold Drv.Ev.mine
        rw [hk]
      rw [hmi]
      cases hq : Drv.mineOf e.c e.b with
      | none => exact RetsAt.one _ _ _
      | some r =>
        have hq' : Drv.get c0.rets e.b = some r := by
          rw [← Drv.compileAll_log_rets h e he]
          exact hq
        exact hr0.2 e.b r hq'

/-- Two pairs of `sccs.cache` and SCC handed that give every bell its class give one table. -/
theorem tabX0_scc {L : LongB M} {j : JX M Regs} {sccs sccs' : M Bell (M Bell Unit)} {scc scc' : M Bell Unit}
    (h : SccT L.code (sccX sccFuelX L sccs scc)) (h' : SccT L.code (sccX sccFuelX L sccs' scc')) :
    tabX0 sccFuelX L j sccs' scc' = tabX0 sccFuelX L j sccs scc := by
  unfold tabX0 ordX
  rw [sccT_unique h' h]

/-- A bell of an SCC of the list of a run has code. -/
theorem RunAt.code {L : LongB M} {j : JX M Regs} {c0 c : Drv.Cache} {l : List (List Bell × List Bell)}
    (h : RunAt L j c0 l c) {a : Bell} (ha : ∃ so ∈ l, a ∈ so.1) : ∃ e, Treap.get L.code a = some e := by
  obtain ⟨sccs, scc, fuel, log, rt, hT, hl, -⟩ := h
  obtain ⟨so, hso, ha⟩ := ha
  obtain ⟨x, hx, rfl⟩ := hl so hso
  obtain ⟨m, hm⟩ := sccIs_code (sccT_is hT) x (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hx)) a ha
  exact Option.isSome_iff_exists.mp (realOf_some_iff.mp (by rw [hm]; rfl))

/-- **Behind a run at a state with `InvPS`**, from a start cache with (SURE-READ) and true entries of `rets.cache`
(`hrs0`; with it the cache the driver runs at has `Drv.ReadOK`: its table of shapes is true by `drvRets_soundX`):
the cache behind has (SURE-READ); an entry the run made is an entry of the table of trees at the needs of the cache
behind, and is `NaryOK` at those needs and at every table of shapes `P` that has the shapes the run read
(`DrvRetsLe`), at every table read off the state. -/
theorem RunAt.ghost {L : LongB M} {j : JX M Regs} (hP : InvPS (gul := gul) L) {c0 c : Drv.Cache}
    {l : List (List Bell × List Bell)} (h : RunAt L j c0 l c)
    (hr0 : ∀ b sur, Drv.get c0.sure b = some sur → Drv.SureReadAt (gul := gul) (realOf L.code) b sur)
    (hrs0 : RetsAllSound libT (Drv.get c0.rets)) {P : Bell → Option Rets} (hle : DrvRetsLe L j c0.rets P) :
    (∀ b sur, Drv.get c.sure b = some sur → Drv.SureReadAt (gul := gul) (realOf L.code) b sur) ∧
    ∀ b s, Drv.get c.nary b = some s → Drv.get c0.nary b = Option.none →
      TreeEnt (realOf L.code) (Drv.tabNeed c) (PureS (realOf L.code)) b s.need ∧
      ∀ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm), InlInv L j inl →
        SccT L.code (sccX sccFuelX L sccs scc) → ∃ nm : Nomm,
          (tabX sccFuelX L j sccs scc inl).inl b = some nm ∧
          RunSpec.NaryOK (gul := gul) (Drv.tabNeed c) P (tabX sccFuelX L j sccs scc inl).code b nm s := by
  obtain ⟨sccs0, scc0, fuel, log, rt, hT, hl, hrt, hls, hcv, hpart, hwh, hc0, hrun⟩ := h
  have hi0 : InlInv L j (Treap.empty : M Bell Nomm) := inlInv_empty L j
  have hE : tabX sccFuelX L j sccs0 scc0 (Treap.empty : M Bell Nomm) = tabX0 sccFuelX L j sccs0 scc0 :=
    tabX_eq hi0 hT
  have hrs : RetsAllSound libT (Drv.get rt) := drvRets_soundX hP.invP.invK hrs0 hrt
  rw [← hE] at hls hcv hrun
  have hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2 := fun so hso => (hcv so hso).mem
  have htb := tabOK_tabX hP.invP.invK.invB (j := j) sccFuelX sccs0 scc0 (Treap.empty : M Bell Nomm)
  have hrt0 : RunSpec.EnvRets (libS := libS) (Drv.get rt)
      (tabX sccFuelX L j sccs0 scc0 (Treap.empty : M Bell Nomm)).code gul :=
    RunSpec.envRets_of_sound (codeOKS_tabX hP.invP.invK sccFuelX j sccs0 scc0 _).toCodeOK hrs gul
  refine ⟨?_, fun b s hg hnew => ⟨?_, ?_⟩⟩
  · exact (compileAll_rd (rdHyp_tabP hP.invP hi0 hT) htb l ⟨c0.nary, c0.sure, rt⟩ [] c log hc0
      (fun _ h => by cases h) ⟨hr0, hrt0⟩ (fun _ h => by cases h) hsame hls hrun).2.1.1
  · exact (treeEnt_of_run_tabP hP hi0 hT hls hcv hpart hwh hc0 hrun hg hnew).mono (fun _ _ h => h)
      (fun _ _ h => h) (fun a ha => pureS_tabX hP sccFuelX sccs0 scc0 _ ha)
  · intro sccs scc inl hi hT'
    rw [tabX_eq hi hT', tabX0_scc hT hT', ← hE]
    obtain ⟨nm, hnm, hok⟩ := naryOK_made_pure (tabX_hot sccFuelX L j sccs0 scc0 _)
      (codeOKS_tabX hP.invP.invK sccFuelX j sccs0 scc0 _).toCodeOK
      (sockNorm_tabX hP.invP.invK.invB sccFuelX j sccs0 scc0 _) (pureTab_tabX hP.invP sccFuelX sccs0 scc0 _)
      (inlAnnot_tabX hP.invP.invK hi0 hT) htb hls hcv hpart hwh hc0 ⟨hr0, hrt0⟩ hrun hg hnew
    exact ⟨nm, hnm, naryOK_mono hok (fun _ _ h => h) (hle sccs0 scc0 rt hT hrt)⟩

/-! ## The `.fast` clause -/

/-- **A `%fast` poke of the instance, the state behind**: `long-ska` stays; the cache is emptied (`dropCache`), or
the state behind is the state before with another `reg.jets`. -/
theorem fast_shape (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) {st st' : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    {out : Prod TM} (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) :
    st'.long = st.long ∧
      (st'.cache = dropCache st.cache ∨
        ∃ r, st' = { st with jets := ⟨r, st.jets.cole, st.jets.held⟩ }) := by
  have hp' : (fastPokeN st reset p).map (fun q => ((Prod.nil : Prod TM),
      ({ st with jets := q.1, cache := q.2 } : CSt M TM (JX M Regs) H (CRX M)))) = some (out, st') := hp
  simp only [Option.map_eq_some_iff] at hp'
  obtain ⟨q, hq, he⟩ := hp'
  have hst : st' = { st with jets := q.1, cache := q.2 } := (congrArg Prod.snd he).symm
  subst hst
  refine ⟨rfl, ?_⟩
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
      refine ⟨XN.fresh reg, ?_⟩
      simp only [ite_eq_left]
    · left
      exact ite_eq_right ht
  · rw [ite_eq_right hr] at hq
    cases hq
    exact Or.inr ⟨_, rfl⟩

/-! ## The `.dire` and `.full` clauses -/

/-- **The two facts of the old table at the state behind a `%dire` or a `%full` poke**, at the section's library
and gate: an old entry is an entry of the table of trees at the code table behind (`treeEnt_scan`), and an entry of
`sure.cache` before the poke is (SURE-READ) at the code table behind (`sureReadAt_scan`). -/
theorem ghost_old (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvM (gul := gul) libT st)
    (hQ : GhostAt (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q) (hRd : ReadSt (gul := gul) st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    (∀ b s, Q b = some s →
      TreeEnt (realOf st'.long.code) (gneed Q) (PureS (realOf st'.long.code)) b s.need) ∧
    ∀ b sur, Drv.get (cacheOf st.cache).sure b = some sur →
      Drv.SureReadAt (gul := gul) (realOf st'.long.code) b sur := by
  obtain ⟨hG, hkeep, -⟩ := pokeRunI A0 st o p st' hI ho hp
  have hJ := hI.w.inv.inv.inv.inv
  have entOld : ∀ b s, Q b = some s →
      TreeEnt (realOf st'.long.code) (gneed Q) (PureS (realOf st'.long.code)) b s.need :=
    fun b s h => treeEnt_scan hJ.cover hJ.callsIn hG.code (hQ.ent b s h)
  have rdOld : ∀ b sur, Drv.get (cacheOf st.cache).sure b = some sur →
      Drv.SureReadAt (gul := gul) (realOf st'.long.code) b sur := by
    intro b sur h
    have h1 : Treap.get st.cache.rest.sure b = some sur := by rw [← h]; exact (get_tap _ _).symm
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hI.w.dom b (by rw [h]; rfl))
    have h3 : Treap.get st.cache.nary b = some s := by rw [← hs]; exact (get_tap _ _).symm
    exact sureReadAt_scan hG.code hJ.cover hJ.callsIn (hI.n.inv.naryK b s h3) (hRd b sur h1)
  exact ⟨entOld, rdOld⟩

/-- **The run of a `%dire` or a `%full` poke and its new ghost table, FREE OF LIBRARY AND SCRY GATE** (for the joint
ghost table): the cache behind is the cache before (and `mono.cache` has no new entry), or there is ONE run `l2`, `c2`
at the state behind, from the cache before, with: the entries of `nary.cache` behind; the certificate of every new
entry of `mono.cache` (`MonoCert`); the clause (a) of the new table `fun b => (Drv.get c2.nary b).or (Q b)`; the
clause on its needs; the side of each of its entries (an old entry, or one the run made); and the needs of the old
table are needs of the new one.  The hypotheses are read at the section's library and gate; no conclusion names
either, so the run and the table are obtained ONCE. -/
theorem ghost_poke_run (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvM (gul := gul) libT st)
    (hQ : GhostAt (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    (cacheOf st'.cache = cacheOf st.cache ∧
        ∀ x s, Treap.get st'.cache.mono x = some s → Treap.get st.cache.mono x = some s) ∨
      ∃ l2 c2, RunAt st'.long st'.jets (cacheOf st.cache) l2 c2 ∧
        (∀ b s, Drv.get (cacheOf st'.cache).nary b = some s →
          Drv.get (cacheOf st.cache).nary b = some s ∨
          ((∃ so ∈ l2, b ∈ so.1) ∧ Drv.get c2.nary b = some s ∧
            Drv.get (cacheOf st'.cache).sure b = Drv.get c2.sure b)) ∧
        (∀ x s, Treap.get st'.cache.mono x = some s → Treap.get st.cache.mono x = some s ∨
          MonoCert st'.long st'.jets (cacheOf st.cache) l2 c2 x s) ∧
        (∀ b s, Treap.get st'.cache.nary b = some s → (Drv.get c2.nary b).or (Q b) = some s) ∧
        (∀ a nd, gneed (fun b => (Drv.get c2.nary b).or (Q b)) a = some nd → gneed Q a = some nd ∨
          SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' a false = some nd) ∧
        (∀ b s, (Drv.get c2.nary b).or (Q b) = some s →
          Q b = some s ∨ (Drv.get c2.nary b = some s ∧ Drv.get (cacheOf st.cache).nary b = Option.none)) ∧
        ∀ a nd, gneed Q a = some nd → gneed (fun b => (Drv.get c2.nary b).or (Q b)) a = some nd := by
  have hI' : InvM (gul := gul) libT st' := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · exact (pokeKeepsM A0 hsoft hW hWN hF _).dire st b2 m2 p st' hI hp
    · exact (pokeKeepsM A0 hsoft hW hWN hF _).full st s f p st' hI hp
  obtain ⟨hG, hkeep, -⟩ := pokeRunI A0 st o p st' hI ho hp
  have hJ := hI.w.inv.inv.inv.inv
  have hJ' := hI'.w.inv.inv.inv.inv
  have hgs : RetsGoodX st'.long st'.jets st.cache.rest.rets :=
    retsGoodX_scan hJ.scan.invB hJ.cover hJ.callsIn hJ'.scan.invB hJ'.cover hG.code
      (sccRead_sccT sccFuelX_ok hJ.sccs hJ.callsIn) hJ.rets
  have hsub0 : ∀ b s, Drv.get (cacheOf st.cache).nary b = some s → Q b = some s :=
    fun b s h => hQ.sub b s (by rw [← h]; exact (get_tap _ _).symm)
  obtain ⟨-, -, hrun⟩ := pokeRunM A0 st o p st' hI ho hp
  rcases hrun with ⟨e, hms⟩ | ⟨l2, c2, R2, hnew, hmb⟩
  · exact Or.inl ⟨e, hms⟩
  · right
    obtain ⟨hK2, -, hN2⟩ := R2.facts hJ'.scan.invB
    -- (NEED-SAME): a bell the run compiled again has the need the old table has
    have same : NeedSame c2.nary Q := by
      intro b s s' hs hq
      rcases Option.eq_none_or_eq_some (Drv.get (cacheOf st.cache).nary b) with h0 | ⟨s0, h0⟩
      · have hm2 := hN2 b h0 (by rw [hs]; rfl)
        have hn : SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st b false =
            some s'.need := hQ.ask b s'.need (by unfold gneed; rw [hq]; rfl)
        rcases needRunI A0 env fold frozen st b s'.need hI hn with
          ⟨s1, hs1, -⟩ | ⟨-, l1, c1, s1, R1, hm1, hg1, hsn⟩
        · have : Drv.get (cacheOf st.cache).nary b = some s1 := by rw [← hs1]; exact get_tap _ _
          rw [h0] at this
          cases this
        · obtain ⟨hK, -, -⟩ := R1.facts hJ.scan.invB
          have := (runAt_agree hJ.scan.invB hJ.cover hJ.callsIn hJ'.scan.invB hJ'.cover hJ'.callsIn
            hG R1 R2 hI.w.dom hI.w.dom hJ.rets rfl hgs rfl (fun _ _ h => ⟨h, rfl⟩)
            (fun so _ y _ s h => ⟨(hK y s h).1, (hK y s h).2.symm⟩) hm1 hm2).1
          rw [hs, hg1] at this
          cases this
          exact hsn
      · have h1 := (hK2 b s0 h0).1
        rw [hs] at h1
        cases h1
        have h2 := hsub0 b s h0
        rw [hq] at h2
        cases h2
        rfl
    -- an entry of the new table is an entry of the old one or one the run made
    have split : ∀ b s, (Drv.get c2.nary b).or (Q b) = some s →
        Q b = some s ∨ (Drv.get c2.nary b = some s ∧ Drv.get (cacheOf st.cache).nary b = Option.none) := by
      intro b s hq
      rcases Option.eq_none_or_eq_some (Drv.get c2.nary b) with h2 | ⟨s1, h2⟩
      · rw [h2] at hq
        exact Or.inl hq
      · rw [h2] at hq
        have e1 : s1 = s := Option.some.inj hq
        subst e1
        rcases Option.eq_none_or_eq_some (Drv.get (cacheOf st.cache).nary b) with h0 | ⟨s0, h0⟩
        · exact Or.inr ⟨h2, h0⟩
        · have h1 := (hK2 b s0 h0).1
          rw [h2] at h1
          cases h1
          exact Or.inl (hsub0 b s1 h0)
    have hle : ∀ a nd, gneed Q a = some nd →
        gneed (fun b => (Drv.get c2.nary b).or (Q b)) a = some nd := by
      intro a nd ha
      unfold gneed at ha
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ha
      show ((Drv.get c2.nary a).or (Q a)).map (·.need) = some s'.need
      rcases Option.eq_none_or_eq_some (Drv.get c2.nary a) with h2 | ⟨s1, h2⟩
      · rw [h2]
        show (Q a).map (·.need) = some s'.need
        rw [hs']
        rfl
      · rw [h2]
        show some s1.need = some s'.need
        rw [same a s1 s' h2 hs']
    refine ⟨l2, c2, R2, hnew, hmb, ?_, ?_, split, hle⟩
    · -- (a)
      intro b s h
      have h' : Drv.get (cacheOf st'.cache).nary b = some s := by rw [← h]; exact get_tap _ _
      show (Drv.get c2.nary b).or (Q b) = some s
      rcases hnew b s h' with h1 | ⟨-, hg2, -⟩
      · rw [(hK2 b s h1).1]
        rfl
      · rw [hg2]
        rfl
    · -- the needs
      intro a nd h
      unfold gneed at h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      rcases split a s hs with hq2 | ⟨h2, h0⟩
      · left
        unfold gneed
        rw [hq2]
        rfl
      · right
        have hm2 : ∃ so ∈ l2, a ∈ so.1 := hN2 a h0 (by rw [h2]; rfl)
        obtain ⟨r, hr⟩ := direAnswersN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft)
          (memberOpt_of hWN hF) hI'.n (R2.code hm2) false
        obtain ⟨p', st2⟩ := r
        obtain ⟨-, ⟨c', hc'⟩, -⟩ := dire_code (stepArms_I A0 env fold frozen) hI'.n hr
        subst hc'
        have hn' : SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' a false =
            some c'.need := needOf_of_poke hr
        rw [hn']
        congr 1
        rcases needRunI A0 env fold frozen st' a c'.need hI' hn' with
          ⟨s', hs2, hsn'⟩ | ⟨-, l3, c3, s3, R3, hm3, hg3, hsn'⟩
        · have hs2' : Drv.get (cacheOf st'.cache).nary a = some s' := by rw [← hs2]; exact get_tap _ _
          rcases hnew a s' hs2' with h1 | ⟨-, hg2, -⟩
          · rw [h0] at h1
            cases h1
          · rw [h2] at hg2
            cases hg2
            exact hsn'.symm
        · have := (runAt_agree hJ'.scan.invB hJ'.cover hJ'.callsIn hJ'.scan.invB hJ'.cover
            hJ'.callsIn ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ R2 R3 hI.w.dom hI'.w.dom
            hgs rfl hJ'.rets rfl hkeep
            (fun so _ y _ s h => by
              rcases hnew y s h with h1 | ⟨-, hg2, hs2⟩
              · exact ⟨(hK2 y s h1).1, (hkeep y s h1).2.trans (hK2 y s h1).2.symm⟩
              · exact ⟨hg2, hs2⟩)
            hm2 hm3).1
          rw [hg3, h2] at this
          cases this
          exact hsn'.symm

/-- **The cache behind the poke is the cache before: the old table is a ghost table of the state behind**, at the
section's library and gate. -/
theorem ghost_poke_same (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvM (gul := gul) libT st)
    (hQ : GhostAt (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q) (hRd : ReadSt (gul := gul) st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st'))
    (e : cacheOf st'.cache = cacheOf st.cache) : GhostTab (gul := gul) st' Q := by
  obtain ⟨entOld, rdOld⟩ := ghost_old A0 hI hQ hRd ho hp
  refine (ghostTab_rd ?_ entOld ?_).1
  · intro b s h
    have h' : Drv.get (cacheOf st'.cache).nary b = some s := by rw [← h]; exact get_tap _ _
    rw [e] at h'
    exact hQ.sub b s (by rw [← h']; exact (get_tap _ _).symm)
  · intro b sur h
    have h' : Drv.get (cacheOf st'.cache).sure b = some sur := by rw [← h]; exact get_tap _ _
    rw [e] at h'
    exact rdOld b sur h'

/-- **The gated facts of the new ghost table, the run GIVEN**, at the section's library and gate: for a run `l2`,
`c2` at the state behind with the lib-free facts of `ghost_poke_run`, the table
`fun b => (Drv.get c2.nary b).or (Q b)` is a ghost table of the state behind; an entry the run made is BORN at the
state behind (`QRet.NaryBorn`); an entry by subject with a certificate at the run is `QRet.MonoBorn`. -/
theorem ghost_poke_at (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvM (gul := gul) libT st) (hI' : InvM (gul := gul) libT st')
    (hQ : GhostAt (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q) (hRd : ReadSt (gul := gul) st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st'))
    {l2 : List (List Bell × List Bell)} {c2 : Drv.Cache}
    (R2 : RunAt st'.long st'.jets (cacheOf st.cache) l2 c2)
    (hnew : ∀ b s, Drv.get (cacheOf st'.cache).nary b = some s →
      Drv.get (cacheOf st.cache).nary b = some s ∨
      ((∃ so ∈ l2, b ∈ so.1) ∧ Drv.get c2.nary b = some s ∧
        Drv.get (cacheOf st'.cache).sure b = Drv.get c2.sure b))
    (ha : ∀ b s, Treap.get st'.cache.nary b = some s → (Drv.get c2.nary b).or (Q b) = some s)
    (split : ∀ b s, (Drv.get c2.nary b).or (Q b) = some s →
      Q b = some s ∨ (Drv.get c2.nary b = some s ∧ Drv.get (cacheOf st.cache).nary b = Option.none))
    (hle : ∀ a nd, gneed Q a = some nd → gneed (fun b => (Drv.get c2.nary b).or (Q b)) a = some nd)
    {P : Bell → Option Rets} (hP : DrvRetsLe st'.long st'.jets (cacheOf st.cache).rets P) :
    GhostTab (gul := gul) st' (fun b => (Drv.get c2.nary b).or (Q b)) ∧
    (∀ b s, Drv.get c2.nary b = some s → Drv.get (cacheOf st.cache).nary b = Option.none →
      NaryBorn (gul := gul) st' (fun b => (Drv.get c2.nary b).or (Q b)) P b s) ∧
    ∀ a s, MonoCert st'.long st'.jets (cacheOf st.cache) l2 c2 a s →
      MonoBorn (gul := gul) st' (fun b => (Drv.get c2.nary b).or (Q b)) P a s := by
  obtain ⟨entOld, rdOld⟩ := ghost_old A0 hI hQ hRd ho hp
  obtain ⟨hG, hkeep, -⟩ := pokeRunI A0 st o p st' hI ho hp
  have hJ' := hI'.w.inv.inv.inv.inv
  obtain ⟨rd2, made2⟩ := R2.ghost hI'.ps rdOld hI.r hP
  have hle2 : ∀ a nd, Drv.tabNeed c2 a = some nd →
      gneed (fun b => (Drv.get c2.nary b).or (Q b)) a = some nd := by
    intro a nd ha
    unfold Drv.tabNeed at ha
    obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ha
    show ((Drv.get c2.nary a).or (Q a)).map (·.need) = some s'.need
    rw [hs']
    rfl
  refine ⟨(ghostTab_rd ha ?_ ?_).1, ?_, ?_⟩
  · -- (c)
    intro b s hq
    rcases split b s hq with hq2 | ⟨h2, h0⟩
    · exact (entOld b s hq2).mono (fun _ _ h => h) hle (fun _ h => h)
    · exact (made2 b s h2 h0).1.mono (fun _ _ h => h) hle2 (fun _ h => h)
  · -- (GK-READ)
    intro b sur h
    have h' : Drv.get (cacheOf st'.cache).sure b = some sur := by rw [← h]; exact get_tap _ _
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hI'.w.dom b (by rw [h']; rfl))
    rcases hnew b s hs with h1 | ⟨-, -, hsu⟩
    · rw [(hkeep b s h1).2] at h'
      exact rdOld b sur h'
    · rw [hsu] at h'
      exact rd2 b sur h'
  · -- an entry the run made is born at the state behind
    intro b s h2 h0
    have ⟨sccs0, scc0, _, _, _, hT0, _⟩ := R2
    obtain ⟨nm, h1, h3⟩ := (made2 b s h2 h0).2 sccs0 scc0 _ hJ'.inl hT0
    exact ⟨sccs0, scc0, hT0, nm, h1, naryOK_mono h3 hle2 (fun _ _ h => h)⟩
  · -- (M): an entry by subject with a certificate at the run is born at the state behind
    intro a s hc
    obtain ⟨nm, hnm, hok⟩ := hc.monoOK hI'.ps.invP rdOld hI.r hP
    exact ⟨nm, hnm, monoOK_mono hok hle2 (fun _ _ h => h)⟩

end Formalization.SkaModel.Total
