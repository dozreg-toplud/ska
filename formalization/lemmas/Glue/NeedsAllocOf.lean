import lemmas.Glue.TabFrame
import lemmas.Glue.Answers17
import lemmas.Glue.SweepNormal
import lemmas.Compiler.PokeLinkTop5

/-!
# `CalleeNeedsAlloc` from the top's other hypotheses (track T7b, 2026-12-07)

The hypothesis `hA : CalleeNeedsAlloc (UnaryRun ArP)` of `Glue.full17_linked` asks, of EVERY record
`GateRestAt` at a `UnaryRun` pair (any `need`, `sure`, `sof`, `inl`, `D`), that the need the record's
environment gives a callee the mono run reads (`hintKeyBells`) is `Comp.OrdAlloc`.  It follows from
`hD` and `hL.rest` alone (`calleeNeedsAlloc_of`, at the theorem `spRestReach17`), with no premise of
its own:

* the need is PINNED by the pill (`recNeed_eq`): two records at the same pair give the same need at
  every read callee.  `+compile-scc-in` is one Nock run, so both records hold the same `NM`, `CA`
  (`csi`); a member of the SCC is read from `NM` or `top` (`NeedRead`, one value: `needRead_unique`);
  a bell outside with an entry in `CA`'s `nary.cache` has the entry's need (`agree`); a bell outside
  with no entry is compiled by the mono run, and the record's `table` gives that compile
  (`calleeCompiled_heights0DS`) at the rest `cuRest CA`, whose `+scc-of` and `+compile-scc-in` are
  Nock runs again (`CccMiss`, one value: `cccMiss_unique`);
* the record the leaves give (`gateLeavesAll_of_rest`, `gateRestAt_of_leaves`: the record of
  `hT.env` in `finTabOK_of_left`) is at the table's environment `envTab`, whose needs are
  `OrdAlloc` (`envTab_need_alloc`, track W12).

So the old-cache needs, the needs of the map `+compile-scc-in` returns and those of the nested
compiles are all the table's: no model form of a straight is read (T7's plan through
`finishLFCS2_need_alloc` and the table's `pes` is not needed).  NOT WIRED: `Glue/Linked17.lean` is
the coordinator's; the rewiring is in the report (`reports-2026-12-07/track-T7b.md`, section 7).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

/-- **`+callee-need` reads one need** in its read-only cases: two reads of the same callee at the
same context and rest give the same need (`NeedRead` is a function of the nouns). -/
theorem needRead_unique {ctx : Noun} {x : GenRest} {b : Bell} {n1 n2 : NeedOrd}
    (h1 : NeedRead ctx x b n1) (h2 : NeedRead ctx x b n2) : n1 = n2 := by
  cases h1 with
  | @loc S ML u hS hh hML hg hu =>
    cases h2 with
    | @loc S' ML' u' hS' hh' hML' hg' hu' =>
      obtain rfl := Option.some.inj (hML.symm.trans hML')
      obtain rfl : u = u' := by simpa using hg.symm.trans hg'
      exact needOrd_toNoun_inj (Option.some.inj (hu.symm.trans hu'))
    | @top S' ML' TP hS' hh' hML' hg' hTP hgt =>
      obtain rfl := Option.some.inj (hML.symm.trans hML')
      simp [hg] at hg'
    | @nary S' N u' hS' hh' hN hg' hu' =>
      obtain rfl := Option.some.inj (hS.symm.trans hS')
      simp [hh] at hh'
  | @top S ML TP hS hh hML hg hTP hgt =>
    cases h2 with
    | @loc S' ML' u' hS' hh' hML' hg' hu' =>
      obtain rfl := Option.some.inj (hML.symm.trans hML')
      simp [hg] at hg'
    | @top S' ML' TP' hS' hh' hML' hg' hTP' hgt' =>
      obtain rfl := Option.some.inj (hTP.symm.trans hTP')
      rcases hgt with h | ⟨h, rfl⟩ <;> rcases hgt' with h' | ⟨h', rfl⟩
      · exact needOrd_toNoun_inj (by simpa using h.symm.trans h')
      · simp [h] at h'
      · simp [h] at h'
      · rfl
    | @nary S' N u' hS' hh' hN hg' hu' =>
      obtain rfl := Option.some.inj (hS.symm.trans hS')
      simp [hh] at hh'
  | @nary S N u hS hh hN hg hu =>
    cases h2 with
    | @loc S' ML' u' hS' hh' hML' hg' hu' =>
      obtain rfl := Option.some.inj (hS.symm.trans hS')
      simp [hh] at hh'
    | @top S' ML' TP hS' hh' hML' hg' hTP hgt =>
      obtain rfl := Option.some.inj (hS.symm.trans hS')
      simp [hh] at hh'
    | @nary S' N' u' hS' hh' hN' hg' hu' =>
      obtain rfl := Option.some.inj (hN.symm.trans hN')
      obtain rfl : u = u' := by simpa using hg.symm.trans hg'
      exact needOrd_toNoun_inj (Option.some.inj (hu.symm.trans hu'))

/-- **The compile of a miss returns one need**: `+scc-of` and `+compile-scc-in` on the subjects of
the miss are Nock runs, so two `CccMiss` at the same nouns give the same need. -/
theorem cccMiss_unique {ctx : Noun} {b : Bell} {n1 n2 : NeedOrd} {NR MO SC RS SO SS CA1 CA2 : Noun}
    (h1 : CccMiss ctx b n1 NR MO SC RS SO SS CA1) (h2 : CccMiss ctx b n2 NR MO SC RS SO SS CA2) : n1 = n2 := by
  obtain ⟨NS, SC', M, u, hs, hc, hg, hu⟩ := h1
  obtain ⟨NS', SC'', M', u', hs', hc', hg', hu'⟩ := h2
  have e1 := (hs Comp.gen0).symm.trans (hs' Comp.gen0)
  simp only [Option.some.injEq, Noun.cell.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := (hc Comp.gen0).symm.trans (hc' Comp.gen0)
  simp only [Option.some.injEq, Noun.cell.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain rfl : u = u' := by simpa using hg.symm.trans hg'
  exact needOrd_toNoun_inj (Option.some.inj (hu.symm.trans hu'))

/-- **What a record `GateRestAt` says of the callees the mono run reads**, at either flag of the
key's nomm (`hintKeyBells`: at a hint-free nomm it is `keyBells`, `dirOk_hint`): the rest predicate
`RK`, the table `table` and the field `callees`, at the record's own `inl` and `D`. -/
theorem gateRestAt_reads {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {env : Comp.CallEnv} (H : GateRestAt flagsOf st b e NM CA COLE env e.nomm.noHint) :
    ∃ (inl : Noun → Option Nomm) (D : Bell → Prop),
      Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest CA) ∧
      (∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
        ∀ b', D b' → CalleeHSDSw env (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
          (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot inl ht D b') ∧
      ∀ b' ∈ hintKeyBells e.nomm, AnyCalleeH env (FinMap.setNoun (sccSet st.long.code b)) D
        (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
          (C st.jets (callsNoun st.long)) st.hot NM) (cuRest CA) b' := by
  cases hd : e.nomm.noHint with
  | true =>
    rw [hd] at H
    obtain ⟨inl, D, H⟩ := H
    obtain ⟨-, ek⟩ := dirOk_hint e.nomm H.dir
    exact ⟨inl, D, H.rest, H.table, fun b' hb' => H.callees b' (ek ▸ hb')⟩
  | false =>
    rw [hd] at H
    obtain ⟨inl, D, H⟩ := H
    exact ⟨inl, D, H.rest, H.table, H.callees⟩

/-- **What one record pins of the need of a read callee** `b'` (with `env.need b' = some n`), at
the cache `CA = [NR MO SC INL SU]` after `+compile-scc-in`: a member of the SCC is read
(`NeedRead`); outside, an entry `u` of `NR` holds `n` (`agree`); outside with no entry, the mono
run's compile of the miss returns `n` (`CccMiss`, from `table` by `calleeCompiled_heights0DS`). -/
theorem recNeed_pin {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun} {env : Comp.CallEnv}
    (hg : PGood6 OptTotal st) (H : GateRestAt flagsOf st b e NM CA COLE env e.nomm.noHint)
    {NR MO SC INL SU : Noun} (hc : CA = cacheN NR MO SC INL SU)
    {b' : Bell} (hb' : b' ∈ hintKeyBells e.nomm) {n : NeedOrd} (hn : env.need b' = some n) :
    (hasInF mugF b'.toNoun (FinMap.setNoun (sccSet st.long.code b)) = some true →
      NeedRead (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
        (C st.jets (callsNoun st.long)) st.hot NM) (cuRest CA) b' n) ∧
    (∀ u, getF mugF b'.toNoun NR = some (C (A 0) u) → slot? 2 u = some n.toNoun) ∧
    (hasInF mugF b'.toNoun (FinMap.setNoun (sccSet st.long.code b)) = some false →
      getF mugF b'.toNoun NR = some (A 0) →
      ∃ CA', CccMiss (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
        (C st.jets (callsNoun st.long)) st.hot NM) b' n NR MO SC (C INL SU) (A 0) (A 0) CA') := by
  obtain ⟨-, -, hagr, -, hdec, -⟩ := gateRestAt_shared H
  obtain ⟨inl, D, hrk, htab, hcal⟩ := gateRestAt_reads H
  subst hc
  have hagr' := hagr
  obtain ⟨-, NR', MO', SC', INL', SU', hc', -, -, hNR, -⟩ := hagr'
  have e' : cacheN NR MO SC INL SU = cacheN NR' MO' SC' INL' SU' := hc'
  simp only [cacheN, Noun.cell.injEq] at e'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e'
  refine ⟨fun ht => ?_, fun u hu => ?_, fun ht h0 => ?_⟩
  · rcases hcal b' hb' with ⟨nb, hnb, hr, -⟩ | ⟨hout, -⟩
    · rw [hn] at hnb
      cases hnb
      exact hr
    · rw [ht] at hout
      cases hout
  · obtain ⟨⟨nb, hnb, h2⟩, -⟩ := hNR b' u hu
    rw [hn] at hnb
    cases hnb
    exact h2
  · rcases hcal b' hb' with ⟨nb, hnb, hr, -⟩ | ⟨-, hD, -⟩
    · exfalso
      cases hr with
      | @loc S ML u hS hh _ _ _ =>
        obtain rfl : FinMap.setNoun (sccSet st.long.code b) = S := by simpa [cuCtx, nock_exec] using hS
        rw [ht] at hh
        cases hh
      | @top S ML TP hS hh _ _ _ _ =>
        obtain rfl : FinMap.setNoun (sccSet st.long.code b) = S := by simpa [cuCtx, nock_exec] using hS
        rw [ht] at hh
        cases hh
      | @nary S N u _ _ hN hu _ =>
        have hN' : slot? 2 (cacheN NR MO SC INL SU) = some N := hN
        rw [cacheN_slot2] at hN'
        obtain rfl := Option.some.inj hN'
        rw [h0] at hu
        cases hu
    · have hg5 := hg.good5
      obtain ⟨ht', hrank, hht⟩ := heights_good5 hg5
      have hcc := calleeCompiled_heights0DS (pgoodK_sccs hg5.good4.good3.good2.cache.sccs)
        (pgoodK_calls st.long) hht (fun c hc => htab ht' hrank hht c hc) (fun _ _ => kindLeafAt_noun) hD
        (ctxK_cu b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code) st.jets
          (callsNoun st.long) st.hot NM) hn
      obtain ⟨CA', hm, -⟩ := hcc (cuRest (cacheN NR MO SC INL SU)) NR MO SC (C INL SU) hagr
        ⟨rKP_empty.2 hrk, hdec⟩ rfl h0
      exact ⟨CA', hm⟩

/-- **THE NEED A RECORD GIVES A READ CALLEE IS PINNED BY THE PILL**: two records `GateRestAt` at
the same key of the same state (any environments, `inl`, `D`) give the same need at every callee
the mono run reads.  Both hold the `NM`, `CA` of the one run of `+compile-scc-in` (`csi`), and each
of the three cases of `recNeed_pin` is a function of the nouns (`needRead_unique`, the entry,
`cccMiss_unique`). -/
theorem recNeed_eq {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM1 CA1 NM2 CA2 COLE : Noun}
    {env1 env2 : Comp.CallEnv} (hg : PGood6 OptTotal st)
    (H1 : GateRestAt flagsOf st b e NM1 CA1 COLE env1 e.nomm.noHint)
    (H2 : GateRestAt flagsOf st b e NM2 CA2 COLE env2 e.nomm.noHint)
    {b' : Bell} (hb' : b' ∈ hintKeyBells e.nomm) {n1 n2 : NeedOrd}
    (h1 : env1.need b' = some n1) (h2 : env2.need b' = some n2) : n1 = n2 := by
  obtain ⟨-, hcsi1, hagr1, -⟩ := gateRestAt_shared H1
  obtain ⟨-, hcsi2, -⟩ := gateRestAt_shared H2
  have e := hcsi1.symm.trans hcsi2
  simp only [Option.some.injEq, Noun.cell.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨-, NR, MO, SC, INL, SU, hc, hNR, -⟩ := hagr1
  have hc' : CA1 = cacheN NR MO SC INL SU := hc
  obtain ⟨p1, q1, r1⟩ := recNeed_pin hg H1 hc' hb' h1
  obtain ⟨p2, q2, r2⟩ := recNeed_pin hg H2 hc' hb' h2
  obtain ⟨t, ht, -⟩ := hasInF_spec mugF (FinMap.setNoun (sccSet st.long.code b)) b'.toNoun
    (FinMap.isSet_setNoun _)
  cases t with
  | true => exact needRead_unique (p1 ht) (p2 ht)
  | false =>
    rcases getF_cases (k := b'.toNoun) hNR with h0 | ⟨u, hu⟩
    · obtain ⟨_, m1⟩ := r1 ht h0
      obtain ⟨_, m2⟩ := r2 ht h0
      exact cccMiss_unique m1 m2
    · exact needOrd_toNoun_inj (Option.some.inj ((q1 u hu).symm.trans (q2 u hu)))

/-- **`hA` OF THE TOP FROM `hD` AND `hL.rest`** (track T7b): `CalleeNeedsAlloc (UnaryRun ArP)` with
no premise of its own (`hS` is the theorem `spRestReach17` of `Glue/Linked17.lean`, a premise here so
that `Linked17` may import this file).  At a `UnaryRun` pair the leaves give a record at the table's environment
(`gateLeavesAll_of_rest`, `gateRestAt_of_leaves`, `inl0` by `agree0_of_run`: the record of `hT.env`
in `finTabOK_of_left`); every other record gives the same need at every read callee
(`recNeed_eq`), and the table's needs are `OrdAlloc` (`envTab_need_alloc`).  Executed before as a
whole (`tools/hoon/ordalloc.hoon`, `gatefields.py`, `checks/Glue/TopAllocCheck.lean`). -/
theorem calleeNeedsAlloc_of {F : FinData} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hP : RestAll (FinRest F) (UnaryRun ArP)) : CalleeNeedsAlloc (UnaryRun ArP) := by
  intro st b e COLE NM CA need sure sof hw hg hh he hcole H b' hb' nb hnb
  obtain ⟨sof0, lv⟩ := gateLeavesAll_of_rest hD hS frameGood17 hP st b e COLE hw hg hh he hcole
  obtain ⟨NM0, CA0, H0⟩ := gateRestAt_of_leaves sof0 hg hh (flagsLoob_good st hg) he hcole (inSc_of_run hw)
    (agree0_of_run hD hS frameGood17 hP hw).1 lv
  obtain ⟨_, _, _, _, hcal0⟩ := gateRestAt_reads H0
  obtain ⟨n0, hn0⟩ : ∃ n0, (envTab st.long COLE (A 0) sof0).need b' = some n0 := by
    rcases hcal0 b' hb' with ⟨n0, h, -⟩ | ⟨-, -, n0, h⟩
    · exact ⟨n0, h⟩
    · exact ⟨n0, h⟩
  obtain rfl := recNeed_eq hg H H0 hb' hnb hn0
  exact envTab_need_alloc st.long COLE (A 0) sof0 b' nb hn0

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.needRead_unique
open Formalization SkaModel Glue in
#check @Glue.cccMiss_unique
open Formalization SkaModel Glue in
#check @Glue.gateRestAt_reads
open Formalization SkaModel Glue in
#check @Glue.recNeed_pin
open Formalization SkaModel Glue in
#check @Glue.recNeed_eq
open Formalization SkaModel Glue in
#check @Glue.calleeNeedsAlloc_of
open Formalization SkaModel Glue in
#print axioms Glue.calleeNeedsAlloc_of
