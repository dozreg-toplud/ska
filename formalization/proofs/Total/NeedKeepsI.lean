import proofs.Total.PokeGlue
import proofs.Total.RetsGrow

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-KEEPS) at the instance

**`needKeepsI : NeedKeeps pk`** for the poke of the instance: the needs a `%dire` answers with only grow over a
`%dire` and a `%full` poke, under `InvM`.  It is the second half of `PokeSteps` (`QRet.NeedKeeps` is the same text:
`NeedKeeps.toFin`).

The proof is the plan of `NeedKeeps.lean`:

* a `%dire` by subject answers with the need `this` at every state (`stepMono_need`, from the clause `one` of
  `InvXW` and `unaryArmX_this`);
* a `%dire` by arguments answers with the need of the cached straight, or of the straight that a run at the state
  leaves (`needRunI`); the poke keeps the cached straights and adds only straights of a run at the state behind
  (`pokeRunI`); and two runs agree at an SCC of both (**`runAt_agree`**: `runAgree'` with `tabStable` for the two
  tables and for the SCCs that share a bell);
* that a `%dire` still answers behind the poke is `needOf_live`.

Premises: those of `needOf_live` and `pokeKeepsM` ((SOFT-RET), `WalkPre`, `WalkPreN`, `FinishOpt`); they serve only
"the poke behind answers" and "`InvM` holds behind the poke".
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-- **Two runs agree at a bell of an SCC of both.**  The first at `L`, `j` from `c0`, the second at `L'`, `j'`
from `c0'`, with `GrowS` from the first state to the second; the second start cache holds the first with the same
sure needs, and what it holds at a bell of the first list is what the first run leaves there.  The `rets` of the
two start caches are two tables with (RETS-GOOD), each at its state: the tables of shapes the two runs compile
with then agree at every bell with code of the first state (`drvRets_grow`, `drvRets_hasX`). -/
theorem runAt_agree {lib : Lib} {L L' : LongB M} {j j' : JX M Regs}
    (hB : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hB' : InvB lib L') (hcov' : CallsCover L'.code) (hin' : CallsIn L'.code)
    (hG : GrowS L j L' j') {c0 c c0' c' : Drv.Cache} {l l' : List (List Bell × List Bell)}
    (hR : RunAt L j c0 l c) (hR' : RunAt L' j' c0' l' c') (hd : SureDom c0) (hd' : SureDom c0')
    {rets rets' : M Bell Rets} (hg : RetsGoodX L j rets) (er : c0.rets = Treap.tap rets)
    (hg' : RetsGoodX L' j' rets') (er' : c0'.rets = Treap.tap rets')
    (hold : ∀ b s, Drv.get c0.nary b = some s →
      Drv.get c0'.nary b = some s ∧ Drv.get c0'.sure b = Drv.get c0.sure b)
    (hnew : ∀ so ∈ l, ∀ b ∈ so.1, ∀ s, Drv.get c0'.nary b = some s →
      Drv.get c.nary b = some s ∧ Drv.get c0'.sure b = Drv.get c.sure b)
    {b : Bell} (hb : ∃ so ∈ l, b ∈ so.1) (hb' : ∃ so ∈ l', b ∈ so.1) :
    Drv.get c'.nary b = Drv.get c.nary b ∧ Drv.get c'.sure b = Drv.get c.sure b := by
  obtain ⟨sccs, scc, fuel, log, rt, hT, hl, hrt, hls, hcv, hpart, hwh, hc0, hrun⟩ := hR
  obtain ⟨sccs', scc', fuel', log', rt', hT', hl', hrt', hls', hcv', hpart', hwh', hc0', hrun'⟩ := hR'
  rw [er] at hrt
  rw [er'] at hrt'
  have hinc : ∀ a v, Drv.get rt a = some v → Drv.get rt' a = some v :=
    drvRets_grow hB hcov hin hB' hcov' hin' hG hT hT' hg hg' hrt hrt'
  obtain ⟨hS1, hS2⟩ := tabStable lib L L' j j' sccs sccs' scc scc' hB hcov hin hB' hcov' hin' hG hT hT'
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccT_is hT
  have hs' : SccIs L'.code (sccX sccFuelX L' sccs' scc') := sccT_is hT'
  have hsame : ∀ so ∈ l, ∀ so' ∈ l', (∃ a, a ∈ so.1 ∧ a ∈ so'.1) → so' = so := by
    intro so hso so' hso' ⟨a, ha, ha'⟩
    obtain ⟨x, hx, rfl⟩ := hl so hso
    obtain ⟨y, hy, rfl⟩ := hl' so' hso'
    have hac : (Treap.get L.code a).isSome = true := by
      obtain ⟨m, hm⟩ := sccIs_code hs x (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hx)) a ha
      exact realOf_some_iff.mp (by rw [hm]; rfl)
    have e1 : ordX sccFuelX L j sccs scc a = ordX sccFuelX L j sccs scc x := by
      unfold ordX sccOrd
      rw [sccIs_cls hs x a ha]
    have e2 : ordX sccFuelX L' j' sccs' scc' a = ordX sccFuelX L' j' sccs' scc' y := by
      unfold ordX sccOrd
      rw [sccIs_cls hs' y a ha']
    rw [← e2, hS1 a hac, e1]
  obtain ⟨so, hso, hbso⟩ := hb
  obtain ⟨so', hso', hbso'⟩ := hb'
  have e := hsame so hso so' hso' ⟨b, hbso, hbso'⟩
  have hso2 : so ∈ l' := e ▸ hso'
  refine runAgree' _ _ fuel fuel' l l' ⟨c0.nary, c0.sure, rt⟩ c ⟨c0'.nary, c0'.sure, rt'⟩ c' log log'
    (fun _ => rfl) (tabOK_tabX0 hB sccs scc) hls hcv
    hpart hwh hc0 hd (fun _ => rfl) (tabOK_tabX0 hB' sccs' scc') hls' hcv' hpart' hwh' hc0' hd' hrun hrun'
    ?_ hsame hold hnew ?_ so hso hso2 b hbso
  · intro so1 hso1
    refine hS2 _ ?_
    intro k hk
    obtain ⟨x, hx, rfl⟩ := hl so1 hso1
    unfold Drv.sccBells at hk
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨m, hm⟩ := sccIs_code hs x (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hx)) k hk
      exact realOf_some_iff.mp (by rw [hm]; rfl)
    · obtain ⟨m, hm, hk⟩ := List.mem_flatMap.mp hk
      obtain ⟨-, nm, hi, -, hcall⟩ := hls.mem _ hso1 m ((hcv _ hso1).mem m hm)
      rw [hi] at hk
      simp only [Option.map_some, Option.getD_some] at hk
      obtain ⟨m', hm'⟩ := hcall k hk
      exact realOf_some_iff.mp (by rw [show realOf L.code k = some m' from hm']; rfl)
  · -- the two tables of shapes agree at the bells whose shape the compile of an SCC of the first list reads
    intro so1 hso1 _ k hk
    have hkc : ∃ m, realOf L.code k = some m := by
      obtain ⟨x, hx, rfl⟩ := hl so1 hso1
      unfold Drv.retBells at hk
      rcases List.mem_append.mp hk with hk | hk
      · exact sccIs_code hs x (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hx)) k hk
      · obtain ⟨m, hm, hk⟩ := List.mem_flatMap.mp hk
        obtain ⟨-, nm, hi, -, hcall⟩ := hls.mem _ hso1 m ((hcv _ hso1).mem m hm)
        rw [hi] at hk
        simp only [Option.map_some, Option.getD_some] at hk
        exact hcall k (infoB_sub_callB nm k hk)
    obtain ⟨m, hm⟩ := hkc
    obtain ⟨v, hv⟩ := drvRets_hasX hB hcov hT hg hrt hm
    show Drv.get rt' k = Drv.get rt k
    rw [hv, hinc k v hv]

/-- **The straight of a compile step by subject** is `opt` of a straight with the need `this`. -/
theorem stepMono_need {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXW (M := M) (H := H) lib st) {b : Bell}
    {p : Straight TM × CSt M TM (JX M Regs) H (CRX M)} (h : compileStepF A opt st b true = some p) :
    ∃ s0, opt s0 = some p.1 ∧ s0.need = NeedOrd.this := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', hs', h⟩ := Option.map_eq_some_iff.mp h
  cases h
  refine ⟨p0.1, hs', ?_⟩
  simp only [ite_true] at hp0
  unfold compiledMono at hp0
  split at hp0
  · rename_i s0 hs0
    cases hp0
    exact (hI.one b s0 hs0).1
  · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
    cases hp0
    rw [hA.unary] at hu
    exact (unaryArmX_this hu).1

/-- A `%dire` by subject of the instance answers with the need `this`. -/
theorem needOf_mono (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : QRet.InvM (gul := gul) libT st) {b : Bell} {nd : NeedOrd}
    (hn : SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st b true = some nd) :
    nd = NeedOrd.this := by
  obtain ⟨b', c, new, st1, hd, hc⟩ := needOf_some hn
  simp only [pokeSF] at hd
  obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hd
  cases hp2
  obtain ⟨s0, ho, h0⟩ := stepMono_need (stepArms_I A0 env fold frozen) _ hI.w hp1
  rw [← hc, (Opt.optArm_need ho).1, h0]

/-- **(NEED-KEEPS) over one poke of the instance.** -/
theorem needKeeps_poke (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st st' : CSt M TM (JX M Regs) H (CRX M)} {o : Ovum} {p : Prod TM}
    (hI : QRet.InvM (gul := gul) libT st) (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ≤
      SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' := by
  intro b m nd hn
  obtain ⟨nd', hn'⟩ := QRet.needOf_live A0 hsoft hW hWN hF hI ho hp b m nd hn
  have hI' : QRet.InvM (gul := gul) libT st' := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · exact (QRet.pokeKeepsM A0 hsoft hW hWN hF _).dire st b2 m2 p st' hI hp
    · exact (QRet.pokeKeepsM A0 hsoft hW hWN hF _).full st s f p st' hI hp
  rw [hn']
  congr 1
  cases m with
  | true => rw [needOf_mono A0 env fold frozen hI hn, needOf_mono A0 env fold frozen hI' hn']
  | false =>
    obtain ⟨hG, hkeep, hrun⟩ := pokeRunI A0 st o p st' hI ho hp
    have hJ := hI.w.inv.inv.inv.inv
    have hJ' := hI'.w.inv.inv.inv.inv
    -- `rets.cache` before the poke has (RETS-GOOD) at the tables behind it
    have hgs : RetsGoodX st'.long st'.jets st.cache.rest.rets :=
      retsGoodX_scan hJ.scan.invB hJ.cover hJ.callsIn hJ'.scan.invB hJ'.cover hG.code
        (sccRead_sccT sccFuelX_ok hJ.sccs hJ.callsIn) hJ.rets
    -- two runs from the cache before agree
    have agree2 : ∀ {l1 c1 l2 c2} (_ : RunAt st.long st.jets (cacheOf st.cache) l1 c1)
        (_ : RunAt st'.long st'.jets (cacheOf st.cache) l2 c2) {x : Bell} (_ : ∃ so ∈ l1, x ∈ so.1)
        (_ : ∃ so ∈ l2, x ∈ so.1),
        Drv.get c2.nary x = Drv.get c1.nary x ∧ Drv.get c2.sure x = Drv.get c1.sure x := by
      intro l1 c1 l2 c2 R1 R2 x hx1 hx2
      obtain ⟨hK, -, -⟩ := R1.facts hJ.scan.invB
      exact runAt_agree hJ.scan.invB hJ.cover hJ.callsIn hJ'.scan.invB hJ'.cover hJ'.callsIn
        hG R1 R2 hI.w.dom hI.w.dom hJ.rets rfl hgs rfl (fun _ _ h => ⟨h, rfl⟩)
        (fun so _ y _ s h => ⟨(hK y s h).1, (hK y s h).2.symm⟩) hx1 hx2
    rcases needRunI A0 env fold frozen st b nd hI hn with ⟨s, hs, hsn⟩ | ⟨h0, l1, c1, s1, R1, hm1, hg1, hsn⟩
    · -- the straight is cached before the poke: it is cached behind it
      have hs' : Treap.get st'.cache.nary b = some s := by
        rw [← get_tap]
        exact (hkeep b s (by rw [← hs]; exact get_tap _ _)).1
      rcases needRunI A0 env fold frozen st' b nd' hI' hn' with ⟨s', hs2, hsn'⟩ | ⟨h0', -⟩
      · rw [hs'] at hs2
        cases hs2
        rw [← hsn, ← hsn']
      · rw [hs'] at h0'
        cases h0'
    · have hb0 : Drv.get (cacheOf st.cache).nary b = Option.none := by
        rw [← h0]
        exact get_tap _ _
      rcases needRunI A0 env fold frozen st' b nd' hI' hn' with
        ⟨s', hs2, hsn'⟩ | ⟨h0', l3, c3, s3, R3, hm3, hg3, hsn'⟩
      · -- cached behind the poke: the poke's own run made it
        have hs2' : Drv.get (cacheOf st'.cache).nary b = some s' := by
          rw [← hs2]
          exact get_tap _ _
        rcases hrun with e | ⟨l2, c2, R2, hnew⟩
        · rw [e, hb0] at hs2'
          cases hs2'
        · rcases hnew b s' hs2' with h | ⟨hm2, hg2, -⟩
          · rw [hb0] at h
            cases h
          · have := (agree2 R1 R2 hm1 hm2).1
            rw [hg2, hg1] at this
            cases this
            rw [← hsn, ← hsn']
      · -- not cached behind the poke: a run from the cache behind
        obtain ⟨hK, -, -⟩ := R1.facts hJ.scan.invB
        have := (runAt_agree hJ.scan.invB hJ.cover hJ.callsIn hJ'.scan.invB hJ'.cover hJ'.callsIn
          hG R1 R3 hI.w.dom hI'.w.dom hJ.rets rfl hJ'.rets rfl hkeep
          (fun so hso y hy s h => by
            rcases hrun with e | ⟨l2, c2, R2, hnew⟩
            · rw [e] at h ⊢
              exact ⟨(hK y s h).1, (hK y s h).2.symm⟩
            · rcases hnew y s h with h1 | ⟨hm2, hg2, hs2⟩
              · have hk := hkeep y s h1
                exact ⟨(hK y s h1).1, hk.2.trans (hK y s h1).2.symm⟩
              · obtain ⟨a1, a2⟩ := agree2 R1 R2 ⟨so, hso, hy⟩ hm2
                exact ⟨a1 ▸ hg2, hs2.trans a2⟩)
          hm1 hm3).1
        rw [hg3, hg1] at this
        cases this
        rw [← hsn, ← hsn']

/-- **(NEED-KEEPS) at the instance**: the statement `NeedKeeps` of `NeedKeeps.lean`. -/
theorem needKeepsI (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) :
    NeedKeeps (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) where
  dire := fun _ b m _ _ hI hp => needKeeps_poke A0 hsoft hW hWN hF hI (Or.inl ⟨b, m, rfl⟩) hp
  full := fun _ s f _ _ hI hp => needKeeps_poke A0 hsoft hW hWN hF hI (Or.inr ⟨s, f, rfl⟩) hp

end Formalization.SkaModel.Total
