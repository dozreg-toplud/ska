import proofs.Total.PokeGlue
import proofs.Sound.Compile.FinMonoStart
import proofs.Sound.Compile.FinRetsAt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The entry a poke writes into `mono.cache` is born at the poke's run

The clause (M) of `GhostKeepsLT` (`proofs/Sound/Backward/BwdGhostL.lean`) asks, of every entry of `mono.cache` behind
a `%dire` or a `%full` poke, that it is an entry before the poke or is `MonoOK` of the nomm of its bell at the needs
of the new ghost table.  The new ghost table of `ghost_poke_run` is the cache of THE RUN of the poke, then the old table;
so the fact must speak of the same run as `PokeRun` (`proofs/Total/NeedKeeps.lean`).  This file is the chain
`unaryArmX_run` -> `stepRun` -> `pokeRunI` (`proofs/Total/PokeGlue.lean`) once more, each statement WITH ONE MORE
CONCLUSION about `mono.cache` and two more premises (`InvP` of the state and (SURE-READ) of the start cache, which the
run theorems of `proofs/Sound/Compile` take).  The statements of `proofs/Total` are not changed; the proofs here
repeat theirs and add the last part.

* `unaryArmX_mono_eq`, `sccArmX_mono_eq`: the two arms of the instance leave `mono.cache` as it is;
* `MonoCert L j c0 l cf func s` (THE SPLIT): the certificate of an entry by subject at a run: the two equations of the
  run and the statics, exactly the premises of `monoOK_of_unary_tabP` (`proofs/Sound/Compile/FinMonoStart.lean`) that
  name NO library and NO scry gate; `MonoCert.monoOK`: the gated fact (under `InvP` and (SURE-READ) of the start
  cache, the straight is `MonoOK` of the nomm of `func` in the code table, at the needs of the run's cache);
* `unaryArmX_runM`: `unaryArmX_run`, and the certificate of the straight handed back;
* `stepRunM`: `stepRun`, and every entry of `mono.cache` behind the compile step is an entry before it, or (the
  step ran the driver) has its certificate at the run handed back;
* `pokeRunM`: `PokeRun` of the instance with that clause.  Its premises are those of `pokeRunI`; its conclusion
  names no library and no gate, so the run under its `∃` is obtained ONCE and read at every library and gate
  (`ghostKeepsLT`, `proofs/Sound/Backward/BwdGhostL.lean`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-- `+compile-unary` of the instance leaves `mono.cache` as it is. -/
theorem unaryArmX_mono_eq {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {func : Bell} {fU : UnaFuel M Regs} {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX fU func scc L j h c = some u) : u.2.mono = c.mono := by
  obtain ⟨rt, w, rs, -, -, -, rfl⟩ := unaryArmX_some.mp hu
  rfl

/-- `+compile-scc` of the instance leaves `mono.cache` as it is. -/
theorem sccArmX_mono_eq {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {fC : UnaFuel M Regs} {h : H} {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hu : sccArmX sccFuelX fC scc L j h c = some u) : u.2.mono = c.mono := by
  cases hh : (tapKeys scc).head? with
  | none =>
    unfold sccArmX at hu
    simp only [hh, Option.some.injEq] at hu
    subst hu
    rfl
  | some func =>
    obtain ⟨rt, w, rs, -, -, -, rfl⟩ := (sccArmX_some hh).mp hu
    rfl

/-- **The certificate of an entry by subject**: `s` is what `+compile-unary` of `func` hands back behind the run
`l'` of the driver from the start cache `c0`, with the cache `cf` behind.  Exactly the premises of
`QRet.monoOK_of_unary_tabP` (`proofs/Sound/Compile/FinMonoStart.lean`) that name NO library and NO scry gate: the two
equations of the run and the statics of the table and of the list.  The gated fact is `MonoCert.monoOK`.

As in `RunAt` (`proofs/Total/NeedKeeps.lean`), the cache the driver runs at is `c0` with the table of shapes `rt` in
the place of its `rets`: `rt` is what `drvRets` gives from `c0.rets`. -/
def MonoCert (L : LongB M) (j : JX M Regs) (c0 : Drv.Cache) (l' : List (List Bell × List Bell)) (cf : Drv.Cache)
    (func : Bell) (s : Straight TM) : Prop :=
  ∃ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) (fuel : Nat)
    (l : List (List Bell × List Bell)) (sc order : List Bell) (cq : Drv.Cache) (logq log' : List Drv.Ev)
    (rt : RTbl),
    l' = l ++ [(sc, order)] ∧ InlInv L j inl ∧ SccT L.code (sccX sccFuelX L sccs scc) ∧
    drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (tapKeys L.code) c0.rets = some rt ∧
    (∀ so ∈ l ++ [(sc, order)], ∀ b ∈ so.1, b ∈ so.2) ∧
    Drv.ListStat (tabX sccFuelX L j sccs scc inl) (l ++ [(sc, order)]) ⟨c0.nary, c0.sure, rt⟩ ∧
    Drv.CacheOK ⟨c0.nary, c0.sure, rt⟩ ∧
    Drv.compileAll (tabX sccFuelX L j sccs scc inl) fuel l ⟨c0.nary, c0.sure, rt⟩ [] = some (cq, logq) ∧
    Drv.compileUnary (tabX sccFuelX L j sccs scc inl) fuel sc order func cq logq = some (s, cf, log')

/-- **The gated fact of a certificate**: under `InvP` of the state, (SURE-READ) of the start cache and P1 of its
table of shapes, at the section's library and scry gate, the straight of the certificate is `MonoOK` of the nomm
of `func` in the code table, at the needs of the run's cache and at any table of shapes `P` that has the entries
of the driver's table (`DrvRetsLe`, `proofs/Total/NeedKeeps.lean`). -/
theorem MonoCert.monoOK {L : LongB M} {j : JX M Regs} {c0 cf : Drv.Cache} {l' : List (List Bell × List Bell)}
    {func : Bell} {s : Straight TM} (h : MonoCert L j c0 l' cf func s) (hP : QRet.InvP (gul := gul) L)
    (hr0 : ∀ b sur, Drv.get c0.sure b = some sur → Drv.SureReadAt (gul := gul) (realOf L.code) b sur)
    (hrs0 : RetsAllSound libT (Drv.get c0.rets)) {P : RetsOf} (hle : DrvRetsLe L j c0.rets P) :
    ∃ nm, realOf L.code func = some nm ∧
      RunSpec.MonoOK (gul := gul) (Drv.tabNeed cf) P (realOf L.code) nm s := by
  obtain ⟨sccs, scc, inl, fuel, l, sc, order, cq, logq, log', rt, -, hi, hT, hrt, hsame, hls, hc0, h, hu⟩ := h
  have hrs : RetsAllSound libT (Drv.get rt) := drvRets_soundX hP.invK hrs0 hrt
  have hrd : Drv.ReadOK (gul := gul) (tabX sccFuelX L j sccs scc inl) ⟨c0.nary, c0.sure, rt⟩ :=
    ⟨hr0, envRets_of_sound (QRet.codeOKS_tabX hP.invK sccFuelX j sccs scc inl).toCodeOK hrs gul⟩
  obtain ⟨nm, hnm, hm⟩ := QRet.monoOK_of_unary_tabP hP hi hT hsame hls hc0 hrd h hu
  exact ⟨nm, hnm, Drv.monoOK_mono hm (fun _ _ ha => ha) (hle sccs scc rt hT hrt)⟩

/-- **`+compile-unary` of the instance as a run, with the straight it hands back**: `unaryArmX_run`, and the
certificate of the straight at that run (`MonoCert`: no library, no scry gate). -/
theorem unaryArmX_runM {lib : Lib} {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {func : Bell} {fU : UnaFuel M Regs} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hfc : (Treap.get L.code func).isSome = true) (hinl : InlInv L j c.rest.inl)
    (hn : NaryOK (Treap.tap c.nary)) (hw : WholeX L.code c.nary) (hc0 : Drv.CacheOK (cacheOf c))
    (hg : RetsGoodX L j c.rest.rets)
    (hd : SureDom (cacheOf c)) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX fU func scc L j h c = some u) :
    ∃ l cf, RunAt L j (cacheOf c) l cf ∧
      (∀ x s, Drv.get (cacheOf c).nary x = some s →
        Drv.get (cacheOf u.2).nary x = some s ∧ Drv.get (cacheOf u.2).sure x = Drv.get (cacheOf c).sure x) ∧
      (∀ x s, Drv.get (cacheOf u.2).nary x = some s → Drv.get (cacheOf c).nary x = some s ∨
        ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
          Drv.get (cacheOf u.2).sure x = Drv.get cf.sure x)) ∧
      MonoCert L j (cacheOf c) l cf func u.1.1 := by
  have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : sccX sccFuelX L c.sccs scc func = tapKeys scc := by simp [sccX, hfm]
  have eo : (tapKeys scc, (ordX sccFuelX L j c.sccs scc func).2) = ordX sccFuelX L j c.sccs scc func :=
    Prod.ext ef.symm rfl
  have hmf := membersX (j := j) hI hcov hin hS hscc hinl hfc
  obtain ⟨rt, w, rs, hrt, hw', -, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw'
  unfold demandRun at hw'
  obtain ⟨q, hq, hw'⟩ := Option.bind_eq_some_iff.mp hw'
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have e := congrArg (Option.map Prod.fst) hq
  rw [compileAllD_fst] at e
  have ec : cacheX sccFuelX L j scc c = ⟨(cacheOf c).nary, (cacheOf c).sure, rt⟩ := by
    unfold cacheX
    rw [hrt]
    rfl
  rw [ec] at e
  obtain ⟨log1, ev, hall, -, -⟩ := Drv.compileUnary_all (s := v.1) (c' := v.2.1) (log' := v.2.2) (c := q.1.1) (log := q.1.2) e hv
  rw [eo] at hall
  have hcands : ∀ x, x ∈ asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
      asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func) →
      (Treap.get L.code x).isSome = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨nm, hnm, hxi, -, -⟩ := asksU_mem hx
      obtain ⟨m, hm⟩ := (QRet.tabOK_tabX hI sccFuelX c.sccs scc c.rest.inl).closed func nm hnm x hxi
      exact realOf_some_iff.mp (by rw [show realOf L.code x = some m from hm]; rfl)
    · obtain ⟨m, hm⟩ := asksOf_code hmf hx
      exact realOf_some_iff.mp (by rw [show realOf L.code x = some m from hm]; rfl)
  have hR : RunAt L j (cacheOf c) (planU (tabX sccFuelX L j c.sccs scc c.rest.inl)
      (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length func ++ [ordX sccFuelX L j c.sccs scc func])
      v.2.1 := by
    refine runAt_of hI hcov hin hS hscc hinl hn
      (fun a k h1 h2 h3 => isSome_tap (hw a k h1 h2 (tap_isSome h3))) hc0 hg rfl hrt ?_ ?_ hall
    · intro so hso
      rcases List.mem_append.mp hso with hso | hso
      · unfold planU at hso
        obtain ⟨x, hx, hso⟩ := List.mem_flatMap.mp hso
        exact planX_code hI hcov hin hS hscc hinl _ (hcands x hx) so hso
      · exact ⟨func, hfc, List.mem_singleton.mp hso⟩
    · refine listOrder_append _ _ _ ?_ ?_
      · unfold planU
        exact listOrder_flatMap _ _ (fun k _ P => planX_order hI hcov hin hS hscc hinl k P) _
      · refine ⟨fun m hm nm hi k hk hh hsn => Or.inr ?_, trivial⟩
        refine ⟨ordX sccFuelX L j c.sccs scc k, ?_, sccIs_self hs k⟩
        unfold planU
        exact List.mem_flatMap.mpr ⟨k, List.mem_append_right _ (mem_asksOf hm hi hk hh hsn), plan_last _ _ _ k⟩
  obtain ⟨hK, -, hN⟩ := hR.facts hI
  obtain ⟨g1, g2⟩ := prune_glue (cx := cacheX sccFuelX L j scc c) rfl rfl hK hN hd (wanted q.2 (tapKeys scc ++
    askedU (tabX sccFuelX L j c.sccs scc c.rest.inl) (fU func scc L j c) (tapKeys scc)
      (ordX sccFuelX L j c.sccs scc func).2 func
      (asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
        asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func)) q.1.1))
  refine ⟨_, _, hR, g1, g2, ?_⟩
  -- the straight handed back: `monoOK_of_unary_tabP` at the two halves of the run
  have hT := sccX_sccT sccFuelX_ok hS hin hscc
  obtain ⟨sccs0, scc0, fuel0, log0, rt0, hT0, -, hrt0, hls0, hcv0, -⟩ := hR
  have eT : tabX0 sccFuelX L j sccs0 scc0 = tabX sccFuelX L j c.sccs scc c.rest.inl := by
    rw [tabX_eq (j := j) hinl hT]
    unfold tabX0 ordX
    rw [sccT_unique hT0 hT]
  have eO : ordX sccFuelX L j sccs0 scc0 = ordX sccFuelX L j c.sccs scc := by
    unfold ordX
    rw [sccT_unique hT0 hT]
  -- the table of shapes of the `RunAt` is the table `retsX` of the arm
  have hrt1 : drvRets (tabX0 sccFuelX L j c.sccs scc) (ordX sccFuelX L j c.sccs scc)
      ((Treap.tap L.code).length + 1) (tapKeys L.code) (cacheOf c).rets = some rt := by
    unfold retsX at hrt
    rw [tabX_eq (j := j) hinl hT] at hrt
    exact hrt
  have ert : rt0 = rt := by
    rw [eT, eO, tabX_eq (j := j) hinl hT, hrt1] at hrt0
    exact (Option.some.inj hrt0).symm
  rw [ert] at hls0
  rw [eT] at hls0 hcv0
  rw [← eo] at hls0 hcv0
  exact ⟨c.sccs, scc, c.rest.inl, fU func scc L j c,
    planU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length func,
    tapKeys scc, (ordX sccFuelX L j c.sccs scc func).2, q.1.1, q.1.2, v.2.2, rt, by rw [eo], hinl, hT, hrt1,
    fun so hso => (hcv0 so hso).mem, hls0, ⟨hc0.nary, hc0.sure⟩, e, hv⟩

/-- **The compile step of a poke as a run, with `mono.cache`**: `stepRun`, and every entry of `mono.cache` behind
the step is an entry before it, or (the step ran the driver) has its certificate at the run handed back
(`MonoCert`).  The conclusion names no library and no scry gate. -/
theorem stepRunM {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXW (M := M) (H := H) libT st)
    {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M Regs) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    p.2.long = st.long ∧ p.2.jets = st.jets ∧
    (∀ x s, Drv.get (cacheOf st.cache).nary x = some s →
      Drv.get (cacheOf p.2.cache).nary x = some s ∧
      Drv.get (cacheOf p.2.cache).sure x = Drv.get (cacheOf st.cache).sure x) ∧
    ((cacheOf p.2.cache = cacheOf st.cache ∧
        ∀ x s, Treap.get p.2.cache.mono x = some s → Treap.get st.cache.mono x = some s) ∨
      ∃ l cf, RunAt st.long st.jets (cacheOf st.cache) l cf ∧
        (∀ x s, Drv.get (cacheOf p.2.cache).nary x = some s → Drv.get (cacheOf st.cache).nary x = some s ∨
          ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
            Drv.get (cacheOf p.2.cache).sure x = Drv.get cf.sure x)) ∧
        ∀ x s, Treap.get p.2.cache.mono x = some s → Treap.get st.cache.mono x = some s ∨
          MonoCert st.long st.jets (cacheOf st.cache) l cf x s) := by
  have hb := step_code hA hI.inv.inv h
  have hbs : (Treap.get st.long.code b).isSome = true := by
    obtain ⟨e, he⟩ := hb
    rw [he]; rfl
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv.inv
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hb hq'
  refine ⟨rfl, rfl, ?_⟩
  show (∀ x s, Drv.get (cacheOf st.cache).nary x = some s →
      Drv.get (cacheOf p0.2).nary x = some s ∧ Drv.get (cacheOf p0.2).sure x = Drv.get (cacheOf st.cache).sure x) ∧
    ((cacheOf p0.2 = cacheOf st.cache ∧
        ∀ x s, Treap.get p0.2.mono x = some s → Treap.get st.cache.mono x = some s) ∨
      ∃ l cf, RunAt st.long st.jets (cacheOf st.cache) l cf ∧
        (∀ x s, Drv.get (cacheOf p0.2).nary x = some s → Drv.get (cacheOf st.cache).nary x = some s ∨
          ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
            Drv.get (cacheOf p0.2).sure x = Drv.get cf.sure x)) ∧
        ∀ x s, Treap.get p0.2.mono x = some s → Treap.get st.cache.mono x = some s ∨
          MonoCert st.long st.jets (cacheOf st.cache) l cf x s)
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact ⟨fun x s hx => ⟨hx, rfl⟩, Or.inl ⟨rfl, fun _ _ hx => hx⟩⟩
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      obtain ⟨l, cf, hR, g1, g2, hmo⟩ := unaryArmX_runM
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.scan.invB hJ.cover hJ.callsIn
        hS' hcls hbs hJ.inl hJ.nary hI.whole (cacheOK_of hI.inv) hJ.rets hI.dom hu
      refine ⟨g1, Or.inr ⟨l, cf, hR, g2, ?_⟩⟩
      intro x s hx
      have hx' : Treap.get (Treap.put u.2.mono b u.1.1) x = some s := hx
      rw [Treap.get_put] at hx'
      by_cases hxb : x = b
      · rw [ite_eq_left hxb] at hx'
        cases hx'
        subst hxb
        exact Or.inr hmo
      · rw [ite_eq_right hxb, unaryArmX_mono_eq hu] at hx'
        exact Or.inl hx'
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact ⟨fun x s hx => ⟨hx, rfl⟩, Or.inl ⟨rfl, fun _ _ hx => hx⟩⟩
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨l, cf, hR, -, -, g1, g2⟩ := sccArmX_run
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.scan.invB hJ.cover hJ.callsIn
        hS' hcls hbs hJ.inl hJ.nary hI.whole (cacheOK_of hI.inv) hJ.rets hI.dom hu
      refine ⟨g1, Or.inr ⟨l, cf, hR, g2, fun x s hx => Or.inl ?_⟩⟩
      have hx' : Treap.get u.2.mono x = some s := hx
      rw [sccArmX_mono_eq hu] at hx'
      exact hx'

/-- **(POKE-RUN) at the instance, with `mono.cache`**: `PokeRun` (`pokeRunI`), and every entry of `mono.cache` behind
a `%dire` or a `%full` poke is an entry before it, or (the poke ran the driver) has its certificate at the run handed
back (`MonoCert`).  The premises are those of `pokeRunI`; THE CONCLUSION NAMES NO LIBRARY AND NO SCRY GATE, so the run
`l`, `c` under the `∃` is obtained once and the gated facts (`MonoCert.monoOK`) are read off it at every library and
gate. -/
theorem pokeRunM (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (st : CSt M TM (JX M Regs) H (CRX M)) (o : Ovum) (p : Prod TM)
    (st' : CSt M TM (JX M Regs) H (CRX M)) (hI : QRet.InvM (gul := gul) libT st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    GrowS st.long st.jets st'.long st'.jets ∧
    (∀ b s, Drv.get (cacheOf st.cache).nary b = some s →
      Drv.get (cacheOf st'.cache).nary b = some s ∧
        Drv.get (cacheOf st'.cache).sure b = Drv.get (cacheOf st.cache).sure b) ∧
    ((cacheOf st'.cache = cacheOf st.cache ∧
        ∀ x s, Treap.get st'.cache.mono x = some s → Treap.get st.cache.mono x = some s) ∨
      ∃ l c, RunAt st'.long st'.jets (cacheOf st.cache) l c ∧
        (∀ b s, Drv.get (cacheOf st'.cache).nary b = some s →
          Drv.get (cacheOf st.cache).nary b = some s ∨
          ((∃ so ∈ l, b ∈ so.1) ∧ Drv.get c.nary b = some s ∧
            Drv.get (cacheOf st'.cache).sure b = Drv.get c.sure b)) ∧
        ∀ x s, Treap.get st'.cache.mono x = some s → Treap.get st.cache.mono x = some s ∨
          MonoCert st'.long st'.jets (cacheOf st.cache) l c x s) := by
  rcases ho with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · simp only [pokeSF] at hp
    obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    obtain ⟨e1, e2, -, -⟩ := stepRun (stepArms_I A0 env fold frozen) _ hI.w hp1
    obtain ⟨-, -, g1, g2⟩ := stepRunM (stepArms_I A0 env fold frozen) _ hI.w hp1
    rw [e1, e2]
    exact ⟨⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, g1, g2⟩
  · simp only [pokeSF] at hp
    obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
    have hk' : scanArmX env (jetX XN) fold frozen (anaFuel env (regX XN)) bakeFuel XN s f st.long st.jets st.hot
        = some r := hk
    have hJ := hI.w.inv.inv.inv.inv
    have hG := scanArmX_grow hJ.scan.invB hJ.cover hJ.callsIn hk'
    obtain ⟨-, -, -, -, hold, -, -⟩ := scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hk'
    have hI1 : InvXW libT ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M Regs) H (CRX M)) :=
      ⟨⟨scanKeepsD _ hI.w.inv.inv hk, hI.w.inv.sure⟩,
        wholeX_scan hold hJ.callsIn hI.w.inv.inv.naryK hI.w.whole, hI.w.dom, hI.w.one⟩
    split at hp
    · cases hp
      exact ⟨hG, fun x s hx => ⟨hx, rfl⟩, Or.inl ⟨rfl, fun _ _ hx => hx⟩⟩
    · obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
      cases hp2
      obtain ⟨e1, e2, -, -⟩ := stepRun (stepArms_I A0 env fold frozen) _ hI1 hp1
      obtain ⟨-, -, g1, g2⟩ := stepRunM (stepArms_I A0 env fold frozen) _ hI1 hp1
      rw [e1, e2]
      exact ⟨hG, g1, g2⟩

end Formalization.SkaModel.Total
