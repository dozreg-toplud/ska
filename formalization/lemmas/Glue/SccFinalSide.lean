import lemmas.Glue.SccFinalOf
import lemmas.Compiler.CompSccOfDecDefs

/-!
# The side facts of the loop gate's sample, derived (track I14, LEDGER 10 row 17)

`LoopHyp` (`Glue/SccFinalOf.lean`) extends `LoopSide`: eighteen facts about the nouns of the sample
of `+compile-scc-in`, the configuration and the start state (nineteen since track I18: `hot`).  Here ALL of them are derived, at the
start state `St.empty`, at any bells in progress `P` that hold no member (track K35: `hPS`; it
was `P := fun _ => False`, which is the instance of `loopSide_at17`), at the environment
`r.env` and at a rest `x` whose cache is the sample's:

* **`loopSide_of`**: `LoopSide` from
  - the sample's sets (`SCC` a set of bells, `calls` a jug),
  - the choice of the configuration (`r.scc` the `+tap:in` of `SCC`, `kids` the lists of the pill's
    `kids`, `order` the DFS, `xs.cod` the nomms of the code noun),
  - the invariant of the cache the run starts from: `AgreeIP` (no bell in progress) and the
    rest predicate `R` of the gate (track I16: any with `RestOK`, so it implies `RK`: `sccs`
    fixed, `nary` closed under `sccs`),
  - `sccs` good, with the entry `SCC` at ONE member that misses in `nary.cache`,
  - `call.cole` a map whose rings are ring nouns, and `r.env.ring` its reading.
  Every member then misses in `nary.cache` (`members_miss`) and in `sure.cache`
  (`sure_miss_of_agree`), so the start state of the model is the empty one.

* **`loopSide_at17`** (track I15): the same at a state of `I17`, on the sample after `+scc-of`:
  only `AgreeE` and `RInl` at that cache, one member that misses, and the choice of the
  configuration stay hypotheses; the rest predicate `R` holds there when `RK` does (`hRx`: at
  `RNest` it is `rNest_start`, the sample's `nary.cache` and `mono.cache` being the state's).

What stays a leaf of `LoopHyp` after this file: `ranked`, `sweepMay`, `sweepMust`, `doneCall`,
`fdata` (the record `LoopOwn`; `nested` is a theorem since track I16, `loop` a case since I17).

* **`loop_or_one`**, **`sccCase_split`** (track I16): the three cases of a run are exhaustive, so
  `LoopHyp.loop` is the case that is left, with a member that misses (`hk0`, `hm0`).

* **`sccGate_one`**: the gate fact of `SccCase.one` (the SCC of one bell with no self call) from
  the VALUE of the gate as `csi_gate_one_soft` gives it, in the shape of `sccGate_loop`: the entry
  of the bell is a `FinW` by the leaf `hF`, the other pairs by the leaf `hnest`, `mono.cache` by
  `hmono`.  The hypotheses of `csi_gate_one_soft` itself (the gate `+inlined`, the run link, the
  model's answers: `OneRunS`, tracks K18, K19, N2) are not discharged here.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **THE SIDE FACTS of the loop gate's sample**, from the invariant of the cache, the `sccs`
entry of the SCC and the rings of `call.cole`. -/
theorem loopSide_of {snd : Nomm → NeedOrd → Bool} {SCC CODE JETS CALLS JH NARY CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {SC0 : Noun} {inl : Noun → Option Nomm} {R : GenRest → Prop}
    [RestOK SC0 inl R] {P : Noun → Prop} {x : GenRest} {COLE k0 : Noun}
    (hPS : ∀ k ∈ tapList SCC, ¬ P k)
    (hS : IsSet mugF SCC) (hbell : ∀ k ∈ tapList SCC, ∃ b' : Bell, b'.toNoun = k)
    (hcalls : IsMap mugF CALLS) (hjug : ∀ k v, Get CALLS k v → IsSet mugF v)
    (hrs : r.scc = tapList SCC) (hkids : kids = kidsL (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)))
    (hord : order = dfsOrder kids r.scc) (hcod : xs.cod = nommOf CODE)
    (hxc : x.cache = C NARY CR)
    (hA : AgreeIP r.env P x) (hRx : R x)
    (hsg : SccsGood SC0) (hk0 : k0 ∈ tapList SCC) (hsc : getF mugF k0 SC0 = some (C (A 0) SCC))
    (hm0 : getF mugF k0 NARY = some (A 0))
    (hcole : slot? 190 (C JETS CALLS) = some COLE) (hcm : IsMap mugF COLE)
    (hring : r.env.ring = ringOf COLE) (hrin : ∀ b, RinOk (ringOf COLE b))
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u JH = some (A 0)) :
    LoopSide snd SCC CODE JETS CALLS JH NARY CR r xs order kids r.env R P x
      (St.empty : St Noun NeedOrd) COLE := by
  obtain ⟨hns, NR, MO, SC, INL, SU, hc, hNR, hSU, hn, hsu⟩ := hA
  have hca : C NARY CR = cacheN NR MO SC INL SU := hxc.symm.trans hc
  have e1 : NARY = NR := by
    simp only [cacheN, Noun.cell.injEq] at hca; exact hca.1
  subst e1
  have hNC : SccClosed SC0 NARY := by
    obtain ⟨NR', h2, hcl⟩ := (RestOK.rk x hRx).2
    rw [hc] at h2
    have : NR' = NARY := by simpa [cacheN, nock_exec] using h2.symm
    subst this; exact hcl
  have hmiss : ∀ k ∈ tapList SCC, getF mugF k NARY = some (A 0) := members_miss hsg hsc hNC hNR hm0
  have hfresh : ∀ k ∈ tapList SCC, ∀ N u, slot? 31 x.cache = some N → getF mugF k N ≠ some (C (A 0) u) :=
    sure_miss_of_agree (env := r.env) (P := P) (S := SCC)
      ⟨hns, NARY, MO, SC, INL, SU, hc, hNR, hSU, hn, hsu⟩ hPS
      hbell (fun N hN k hk => by
        rw [hc] at hN
        have : N = NARY := by simpa [cacheN, nock_exec] using hN.symm
        subst this; exact hmiss k hk)
  have h31 : slot? 31 (C NARY CR) = some SU := by rw [hca]; simp [cacheN, nock_exec]
  refine
    { sam := ⟨hS, hcalls, hjug, hNR⟩
      miss := ⟨k0, hk0, hm0⟩
      cfg := ⟨hrs, hkids, hord⟩
      bell := hbell
      mem := fun b hb => hrs ▸ hb
      fresh := fun b hb => hfresh b (hrs ▸ hb)
      scc := hrs
      prog := hPS
      envEq := rfl
      ring := fun b => by rw [hring]; exact hrin b
      cole := hcole
      coleEnv := fun b => by rw [hring]; exact cole_ringOf hcm b
      hot := fun b u h => hhot b u (hring ▸ h)
      set := fun k => ?_
      code := by rw [hcod]; exact codeNomms_nommOf CODE
      cell := fun CA hq => ?_
      ml0 := fun _ => rfl
      sure0 := ⟨SU, h31, fun b hb => Or.inr ⟨rfl, ?_⟩⟩
      q0 := ⟨?_, ?_, ?_, NARY, CR, rfl, hmiss⟩ }
  · obtain ⟨t, ht, htk⟩ := hasInF_spec mugF SCC k hS
    rw [ht, hrs]
    congr 1
    cases t with
    | true => exact (decide_eq_true ((mem_tapList_set hS k).2 (htk.1 rfl))).symm
    | false =>
      refine (decide_eq_false fun hk => ?_).symm
      have := htk.2 ((mem_tapList_set hS k).1 hk)
      cases this
  · obtain ⟨hA', -, -, NR', REST, rfl, -⟩ := hq
    obtain ⟨-, NR2, MO2, SC2, INL2, SU2, hc2, hNR2, -⟩ := hA'
    have : NR' = NR2 := by
      simp only [cacheN, Noun.cell.injEq] at hc2; exact hc2.1
    subst this
    exact ⟨NR', REST, rfl, hNR2⟩
  · rcases getF_cases (k := b) hSU with h | ⟨u, h⟩
    · exact h
    · exact absurd h (hfresh b (hrs ▸ hb) SU u (by rw [hxc]; exact h31))
  · have ex : (⟨C NARY CR, x.soft, x.sofs⟩ : GenRest) = x := by
      cases x; simp only at hxc; subst hxc; rfl
    rw [ex]
    exact ⟨hns, NARY, MO, SC, INL, SU, hc, hNR, hSU, hn, fun b v hg hP => hsu b v hg fun h => hP (Or.inl h)⟩
  · have ex : (⟨C NARY CR, x.soft, x.sofs⟩ : GenRest) = x := by
      cases x; simp only at hxc; subst hxc; rfl
    rw [ex]; exact ext_refl x
  · have ex : (⟨C NARY CR, x.soft, x.sofs⟩ : GenRest) = x := by
      cases x; simp only at hxc; subst hxc; rfl
    rw [ex]; exact hRx

/-! ## At a reached state -/

/-- **THE SIDE FACTS AT A REACHED STATE** (track I15): `loopSide_of` at a `PGood6` state with
`jets-hot = ~` (track I23: until then a state of `I17`, of which only these two were read; so the
state of a `%full` poke after `+ska-poke` is inside, the second kind of `UnaryRun` pair), on the
sample of the `+compile-scc-in` that follows `+scc-of` at a bell `b` (the cache is the state's
with the `sccs` the arm returned, `q.2`; the SCC is `q.1`).  Discharged from the state: the sets
of the sample, `calls` a jug (`pgoodK_calls`), `sccs` good after `+scc-of` (`sccOfKeeps_of`,
`pgoodK_sccs`) with the entry `q.1` at every member (the arm's answer is the entry of `b`:
`sccOfP_hit`, `sccOfP_miss`), `nary.cache` closed under the new `sccs` (`CacheGood.nary`, old
entries kept), the miss of the member as a noun, the rings of `call.cole` (`cole17`,
`rinOk_cole17`).  What stays a hypothesis:
* the choice of the configuration (`hrs`, `hkids`, `hord`, `hcod`, `hring`), free to make;
* `hk0`, `hm0`: one member of the SCC misses in `nary.cache` (the case is not `SccCase.hit`);
* `hA`: `AgreeE r.env` at the cache after `+scc-of` (the field `agree` of K's gate record, at the
  cache the state holds: the values of `sure.cache` are the environment's);
* `hR`: `RInl` there (the `inl` half of the record's `rest`);
* `hRx`: the gate's rest predicate holds there when `RK` does (`id` at `RK`, `rNest_start` at `RNest`). -/
theorem loopSide_at17 {Ar : ArmsP} (hS : Ar.sccOf = sccOfP) {Cls : Straight (TreapMap mugF) → Prop} {st : PSt}
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hq : Ar.sccOf b st.long st.cache.sccs = some q)
    {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun} {inl : Noun → Option Nomm}
    {R : GenRest → Prop} [RestOK (sccsNoun q.2) inl R] {COLE : Noun} {k0 : Bell}
    (hrs : r.scc = tapList (FinMap.setNoun q.1))
    (hkids : kids = kidsL (kidsOf (FinMap.setNoun q.1) (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long)))
      st.hot (cacheNoun { st.cache with sccs := q.2 })))
    (hord : order = dfsOrder kids r.scc) (hcod : xs.cod = nommOf (codeNoun flagsOf st.long.code))
    (hA : AgreeE r.env (cuRest (cacheNoun { st.cache with sccs := q.2 })))
    (hR : RInl (sccsNoun q.2) inl (cuRest (cacheNoun { st.cache with sccs := q.2 })))
    (hRx : Compiler.RK (sccsNoun q.2) inl (cuRest (cacheNoun { st.cache with sccs := q.2 })) →
      R (cuRest (cacheNoun { st.cache with sccs := q.2 })))
    (hk0 : FinMap.get q.1 k0 = some ()) (hm0 : FinMap.get st.cache.nary k0 = none)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (hring : r.env.ring = ringOf COLE) :
    LoopSide (snP st.long) (FinMap.setNoun q.1) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
      (st.cache.nary.toNoun Straight.toNoun)
      (C (st.cache.mono.toNoun Straight.toNoun) (C (q.2.toNoun FinMap.setNoun) (C st.cache.rest.1 st.cache.rest.2)))
      r xs order kids r.env R (fun _ => False)
      (cuRest (cacheNoun { st.cache with sccs := q.2 })) (St.empty : St Noun NeedOrd) COLE := by
  have hg3 := hg6.good5.good4.good3
  obtain ⟨hsgM, hx, -⟩ := sccOfKeeps_of hS b st.long st.cache.sccs q hg3.good2.cache.sccs hq
  have hcg := cacheGood_sccs hg3.good2.cache hsgM hx
  rw [hS] at hq
  have hb : FinMap.get q.2 b = some q.1 := by
    cases e : st.cache.sccs.get b with
    | some v =>
      rw [sccOfP_hit e, Option.some.injEq] at hq
      subst hq
      exact e
    | none => exact (sccOfP_miss e hq).1
  have hk : FinMap.get q.2 k0 = some q.1 := (hsgM b q.1 hb).2 k0 hk0
  have hsc : getF mugF k0.toNoun (sccsNoun q.2) = some (C (A 0) (FinMap.setNoun q.1)) := by
    have e := FinMap.getF_toNoun FinMap.setNoun q.2 k0
    rw [show q.2.get k0 = some q.1 from hk] at e
    exact e
  have hmn : getF mugF k0.toNoun (st.cache.nary.toNoun Straight.toNoun) = some (A 0) := by
    have e := FinMap.getF_toNoun Straight.toNoun st.cache.nary k0
    rw [show st.cache.nary.get k0 = none from hm0] at e
    exact e
  exact loopSide_of (fun _ _ h => h) (FinMap.isSet_setNoun q.1)
    (fun k hk' => by
      obtain ⟨b', -, rfl⟩ := (FinMap.has_setNoun q.1 _).1 ((mem_tapList_set (FinMap.isSet_setNoun q.1) _).1 hk')
      exact ⟨b', rfl⟩)
    (pgoodK_calls st.long).1 (pgoodK_calls st.long).2 hrs hkids hord hcod rfl
    (agreeIP_of_E _ hA) (hRx ⟨hR, pgoodK_nary (c := { st.cache with sccs := q.2 }) hcg.nary⟩) (pgoodK_sccs hsgM)
    ((mem_tapList_set (FinMap.isSet_setNoun q.1) _).2 ((FinMap.has_setNoun q.1 _).2 ⟨k0, hk0, rfl⟩)) hsc hmn
    hcole (cole17 hg6 hcole).1 hring (rinOk_cole17 hg6 hcole) (fun _ _ _ => by rw [hh]; rfl)

/-- `hRx` of `loopSide_at17` at the rest predicate `RNest` of `LoopHyp` (the sample's `nary.cache`
and `mono.cache` are the state's): `rNest_start`. -/
example {F : FinData} {st : PSt} {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} {inl : Noun → Option Nomm}
    (hk : Compiler.RK (sccsNoun q.2) inl (cuRest (cacheNoun { st.cache with sccs := q.2 }))) :
    RNest F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun) (sccsNoun q.2) inl
      (cuRest (cacheNoun { st.cache with sccs := q.2 })) :=
  rNest_start hk rfl

/-! ## The case split of a run -/

/-- **`loop` OR `one`** (track I16): an SCC noun is not one bell or is one bell that calls itself
(the field `LoopHyp.loop`), or it is `setOne n` with `NoSelfCall` (the premises `hone`, `hself` of
`SccCase.one`): `calls` is a map of sets. -/
theorem loop_or_one {CALLS : Noun} (hcalls : IsMap mugF CALLS) (hjug : ∀ k v, Get CALLS k v → IsSet mugF v)
    (SCC : Noun) :
    ((∀ n, SCC ≠ C n (C (A 0) (A 0))) ∨ ∃ n, SCC = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n) ∨
      ∃ n, SCC = setOne n ∧ NoSelfCall n CALLS := by
  by_cases h : ∃ n, SCC = C n (C (A 0) (A 0))
  · obtain ⟨n, rfl⟩ := h
    by_cases hc : CalleeIn CALLS n n
    · exact Or.inl (Or.inr ⟨n, rfl, hc⟩)
    · refine Or.inr ⟨n, rfl, ?_⟩
      rcases getF_cases (k := n) hcalls with h0 | ⟨CB, hCB⟩
      · exact Or.inl h0
      · have hg : Get CALLS n CB := getF_get_map hcalls hCB
        exact Or.inr ⟨CB, hCB, hjug n CB hg, fun hh => hc ⟨CB, hg, hh⟩⟩
  · exact Or.inl (Or.inl fun n e => h ⟨n, e⟩)

/-- **THE THREE CASES OF A RUN, EXHAUSTIVE** (track I16): at any state, an SCC and a cache are a hit
(the premise of `SccCase.hit`), or the SCC is one bell with no self call (`hone`, `hself` of
`SccCase.one`), or the field `loop` of `LoopHyp` holds and one member misses in `nary.cache` (`hk0`,
`hm0` of `loopSide_at17`).  So `LoopHyp.loop` is no leaf: it is the case that is left. -/
theorem sccCase_split (st : PSt) (sc : FinMap Bell Unit) (c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)) :
    (∀ b, sc.1 b = some () → (c0.nary.1 b).isSome) ∨
      (∃ n, FinMap.setNoun sc = setOne n ∧ NoSelfCall n (callsNoun st.long)) ∨
      (((∀ n, FinMap.setNoun sc ≠ C n (C (A 0) (A 0))) ∨
          ∃ n, FinMap.setNoun sc = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun st.long) n n) ∧
        ∃ k0, FinMap.get sc k0 = some () ∧ FinMap.get c0.nary k0 = none) := by
  by_cases hh : ∀ b, sc.1 b = some () → (c0.nary.1 b).isSome
  · exact Or.inl hh
  · refine Or.inr ?_
    rcases loop_or_one (pgoodK_calls st.long).1 (pgoodK_calls st.long).2 (FinMap.setNoun sc) with hl | ho
    · refine Or.inr ⟨hl, ?_⟩
      refine Classical.byContradiction fun hno => hh fun b hb => ?_
      cases e : c0.nary.1 b with
      | some v => rfl
      | none => exact absurd ⟨b, hb, e⟩ hno
    · exact Or.inl ho

/-! ## The three cases at a reached state -/

/-- **What the loop case takes at a state of `I17`, each leaf named** (track I17): a configuration
(`sccEq`, `kidsEq`, `ordEq`, `codEq`, `cole`, `ring`: free to choose, they fix `r.scc`, `kids`, `order`,
`xs.cod`, `r.env.ring`), the two facts of the cache after `+scc-of` (`agree`: `AgreeE`, the values
of `sure.cache` and `nary.cache` are the environment's; `rinl`: `RInl`, the `inl` half of K's rest
predicate), and the gate's own leaves `own` (`LoopOwn`: `ranked`, `sweepMay`, `doneCall`,
`sweepMust`, `fdata`) at the environment `r.env`, no bell in progress, the cache after `+scc-of`
and the empty start state. -/
structure LoopLeaves (F : FinData) (st : PSt) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (r : RealCfg)
    (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun) (nout : Noun → NeedOrd) (inl : Noun → Option Nomm)
    (COLE : Noun) : Prop where
  sccEq : r.scc = tapList (FinMap.setNoun q.1)
  kidsEq : kids = kidsL (kidsOf (FinMap.setNoun q.1) (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long)))
    st.hot (cacheNoun { st.cache with sccs := q.2 }))
  ordEq : order = dfsOrder kids r.scc
  codEq : xs.cod = nommOf (codeNoun flagsOf st.long.code)
  cole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE
  ring : r.env.ring = ringOf COLE
  agree : AgreeE r.env (cuRest (cacheNoun { st.cache with sccs := q.2 }))
  rinl : RInl (sccsNoun q.2) inl (cuRest (cacheNoun { st.cache with sccs := q.2 }))
  own : LoopOwn F st (FinMap.setNoun q.1) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
    (st.cache.nary.toNoun Straight.toNoun)
    (C (st.cache.mono.toNoun Straight.toNoun) (C (q.2.toNoun FinMap.setNoun) (C st.cache.rest.1 st.cache.rest.2)))
    r xs order kids nout r.env inl
    (RNest F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun) (sccsNoun q.2) inl)
    (RNest F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun) (sccsNoun q.2) inl)
    (fun _ => False)
    (cuRest (cacheNoun { st.cache with sccs := q.2 })) (St.empty : St Noun NeedOrd)

/-- **`LoopHyp` AT A REACHED STATE from `LoopLeaves`** (track I17): the side facts by
`loopSide_at17` at the rest predicate `RNest` (`rNest_start`), `loop` and the member that misses
from the case split. -/
theorem loopHyp_at17 {Ar : ArmsP} (hS : Ar.sccOf = sccOfP) {Cls : Straight (TreapMap mugF) → Prop} {F : FinData}
    {st : PSt} (hg6 : PGood6 Cls st) (hh : st.hot = A 0) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hq : Ar.sccOf b st.long st.cache.sccs = some q)
    {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun} {nout : Noun → NeedOrd}
    {inl : Noun → Option Nomm} {COLE : Noun} (L : LoopLeaves F st q r xs order kids nout inl COLE)
    (hl : (∀ n, FinMap.setNoun q.1 ≠ C n (C (A 0) (A 0))) ∨
      ∃ n, FinMap.setNoun q.1 = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun st.long) n n)
    {k0 : Bell} (hk0 : FinMap.get q.1 k0 = some ()) (hm0 : FinMap.get st.cache.nary k0 = none) :
    LoopHyp F st (FinMap.setNoun q.1) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
      (st.cache.nary.toNoun Straight.toNoun)
      (C (st.cache.mono.toNoun Straight.toNoun) (C (q.2.toNoun FinMap.setNoun) (C st.cache.rest.1 st.cache.rest.2)))
      r xs order kids nout r.env inl
      (RNest F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun) (sccsNoun q.2) inl)
      (fun _ => False)
      (cuRest (cacheNoun { st.cache with sccs := q.2 })) (St.empty : St Noun NeedOrd) COLE :=
  { toLoopSide := loopSide_at17 hS hg6 hh hq L.sccEq L.kidsEq L.ordEq L.codEq L.agree L.rinl (fun hk => rNest_start hk rfl)
      hk0 hm0 L.cole L.ring
    toLoopOwn := L.own
    loop := hl }

/-- **`SccCase` AT A REACHED STATE** (track I17): at a `PGood6` state with `jets-hot = ~` (track
I23; a state of `I17` until then), for the SCC and the cache
`+scc-of` returns at a bell, the case of the run from two NAMED leaves and nothing else.  The hit
is no leaf.  `hone`: the gate fact of an SCC of one bell with no self call (`sccGate_one` decodes
it from `csi_gate_one_soft`).  `hloop`: in the case that is left (`LoopHyp.loop`, and a member that
misses), a configuration with `LoopLeaves`.  By `sccCase_split`.  Track I22: at ANY model `inl`
of `inl.cache` (a parameter of `SccCase` now); `hloop` gives the leaves at that `inl`.  Track I23:
at any environment `env` (a parameter of `SccCase` too); `hloop` gives a configuration whose
environment is `env`, and with `LoopLeaves` the model fact `LoopEnvIs` (`env` reads at the members
what the model's loop ends with: NAMED, not proved). -/
theorem sccCase_at17 {Ar : ArmsP} (hS : Ar.sccOf = sccOfP) {Cls : Straight (TreapMap mugF) → Prop} {F : FinData}
    {st : PSt} (hg6 : PGood6 Cls st) (hh : st.hot = A 0) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hq : Ar.sccOf b st.long st.cache.sccs = some q)
    {inl : Noun → Option Nomm} {env : Comp.CallEnv}
    (hone : ∀ n, FinMap.setNoun q.1 = setOne n → NoSelfCall n (callsNoun st.long) →
      SccGate F st q.1 { st.cache with sccs := q.2 })
    (hloop : ((∀ n, FinMap.setNoun q.1 ≠ C n (C (A 0) (A 0))) ∨
        ∃ n, FinMap.setNoun q.1 = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun st.long) n n) →
      (∃ k0, FinMap.get q.1 k0 = some () ∧ FinMap.get st.cache.nary k0 = none) →
      ∃ r xs order kids nout COLE, r.env = env ∧ LoopLeaves F st q r xs order kids nout inl COLE ∧
        LoopEnvIs env (snP st.long) r xs order kids (St.empty : St Noun NeedOrd)) :
    SccCase F (sccsNoun q.2) inl env st q.1 { st.cache with sccs := q.2 } := by
  rcases sccCase_split st q.1 { st.cache with sccs := q.2 } with hh' | ⟨n, hn, hself⟩ | ⟨hl, k0, hk0, hm0⟩
  · exact SccCase.hit hh'
  · exact SccCase.one n hn hself (hone n hn hself)
  · obtain ⟨r, xs, order, kids, nout, COLE, rfl, L, henv⟩ := hloop hl ⟨k0, hk0, hm0⟩
    exact SccCase.loop r xs order kids nout St.empty COLE (loopHyp_at17 hS hg6 hh hq L hl hk0 hm0) henv

/-- **THE CASE AT THE STATE OF THE GATE OF `+compile-unary`** (track I22; restated by track I23):
the leaf `scc` of `Glue.GateLeaves`, word for word, at ANY pair where the gate record is asked: a
`PGood6` state `st` with `jets-hot = ~` (the two hypotheses the class `GateRest8All` hands over at
each pair) whose key `b` has an `sccs.cache` entry (`Glue.inSc_of_run` at a `UnaryRun` pair), from
the two leaves of `sccCase_at17` AT `st` ITSELF and at the model `inl` the record uses.
Until I23 this asked `I17` of the state BEFORE `+scc-of` and concluded at the state after it; at
the second kind of `UnaryRun` pair that state is `midSt st0 r` of a `%full` poke, which no poke
reaches, so `I17` (whose first half is `PokeReach`) was not to be had there.  WHAT HOLDS AT THE MID
STATE AND IS ALL THAT IS READ: `PGood6` and `jets-hot = ~` (`loopSide_at17` read of `I17` its
`PGood6`, for `cole17` and the cache clauses, and `hot`).  And the state after `+scc-of` is its
own "before": the key has its entry `S`, so `+scc-of` is a hit and returns `[S sccs.cache]`
(`sccOfP_hit`), `S` is `sccSet ..` (`SccsIs`), and the cache with `sccs := sccs` is the cache.  So
no state before is named, `F` is not weakened to `fun _ => F st`, and `sccCase_cache` is not
needed.  Track I23 (aim 4): at the environment `env` of the gate record, with the model fact
`LoopEnvIs` beside `LoopLeaves` (as `sccCase_at17`). -/
theorem sccCase_run17 {Ar : ArmsP} (hS : Ar.sccOf = sccOfP) {Cls : Straight (TreapMap mugF) → Prop} {F : FinData}
    {st : PSt} (hg6 : PGood6 Cls st) (hh : st.hot = A 0) {b : Bell} {S : FinMap Bell Unit}
    (hin : FinMap.get st.cache.sccs b = some S) {inl : Noun → Option Nomm} {env : Comp.CallEnv}
    (hone : ∀ n, FinMap.setNoun (sccSet st.long.code b) = setOne n → NoSelfCall n (callsNoun st.long) →
      SccGate F st (sccSet st.long.code b) st.cache)
    (hloop : ((∀ n, FinMap.setNoun (sccSet st.long.code b) ≠ C n (C (A 0) (A 0))) ∨
        ∃ n, FinMap.setNoun (sccSet st.long.code b) = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun st.long) n n) →
      (∃ k0, FinMap.get (sccSet st.long.code b) k0 = some () ∧ FinMap.get st.cache.nary k0 = none) →
      ∃ r xs order kids nout COLE, r.env = env ∧ LoopLeaves F st (sccSet st.long.code b, st.cache.sccs) r xs order kids nout inl COLE ∧
        LoopEnvIs env (snP st.long) r xs order kids (St.empty : St Noun NeedOrd)) :
    SccCase F (sccsNoun st.cache.sccs) inl env st (sccSet st.long.code b) st.cache := by
  have eS : S = sccSet st.long.code b := hg6.good5.sccsIs b S hin
  subst eS
  have hq : Ar.sccOf b st.long st.cache.sccs = some (sccSet st.long.code b, st.cache.sccs) := by
    rw [hS]
    exact sccOfP_hit hin
  exact sccCase_at17 hS hg6 hh hq hone hloop

/-- **`SccFinal` at `I17` from the two leaves** (track I17): `sccFinal_of` with the three gates
(`sccCase_split`: `sccGate_hit`, the leaf `hone`, `sccGate_loop` at `loopHyp_at17`).  Track I23: no
longer through `SccCase`, whose loop case now carries the model fact `LoopEnvIs` of the gate
record's environment.  Track K55: the leaf `doneCall` of `LoopLeaves` is asked at the states of the
final pass only (the `sure` entries of the members are the environment's), and the loop gate proves
that premise from `LoopEnvIs`, so `hloop` gives it beside the leaves (at the configuration's own
`r.env`); until then the statement asked `doneCall` at every state and no `LoopEnvIs`. -/
theorem sccFinal_at17 {Ar : ArmsP} (hAr : Ar.compileScc = compileSccP flagsOf) (hS : Ar.sccOf = sccOfP) {F : FinData}
    (hone : ∀ (st : PSt) (b : Bell) q, I17 st → Ar.sccOf b st.long st.cache.sccs = some q →
      ∀ n, FinMap.setNoun q.1 = setOne n → NoSelfCall n (callsNoun st.long) →
      SccGate F st q.1 { st.cache with sccs := q.2 })
    (hloop : ∀ (st : PSt) (b : Bell) q, I17 st → Ar.sccOf b st.long st.cache.sccs = some q →
      ((∀ n, FinMap.setNoun q.1 ≠ C n (C (A 0) (A 0))) ∨
        ∃ n, FinMap.setNoun q.1 = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun st.long) n n) →
      (∃ k0, FinMap.get q.1 k0 = some () ∧ FinMap.get st.cache.nary k0 = none) →
      ∃ r xs order kids nout inl COLE, LoopLeaves F st q r xs order kids nout inl COLE ∧
        LoopEnvIs r.env (snP st.long) r xs order kids (St.empty : St Noun NeedOrd)) :
    SccFinal Ar F I17 :=
  sccFinal_of hAr fun st b _ q hi _ _ hq => by
    rcases sccCase_split st q.1 { st.cache with sccs := q.2 } with hh | ⟨n, hn, hself⟩ | ⟨hl, k0, hk0, hm0⟩
    · exact sccGate_hit F st q.1 _ hh
    · exact hone st b q hi hq n hn hself
    · obtain ⟨r, xs, order, kids, nout, inl, COLE, L, henv⟩ := hloop st b q hi hq hl ⟨k0, hk0, hm0⟩
      exact sccGate_loop rfl (loopHyp_at17 hS hi.2.good8.good7.good6 hi.2.hot hq L hl hk0 hm0) henv

/-! ## The one-bell case -/

/-- **The map of one pair is a map** (cut out of `sccGate_one` by track I25: `sccRet_one` needs it
too): it is the `+put:by` of the pair into `~`. -/
theorem isMap_pairOne (k v : Noun) : IsMap mugF (C (C k v) (C (A 0) (A 0))) := by
  obtain ⟨o1, hp1, hm1, -⟩ := putF_spec mugF (A 0) k v IsMap.nil
  have h0 : putF mugF k v (A 0) = some (C (C k v) (C (A 0) (A 0))) := by simp [putF]
  rw [h0] at hp1
  rw [Option.some.inj hp1]
  exact hm1

/-- **THE ONE-BELL CASE, DECODED: `SccCase.one`'s gate fact from the value of the gate**
(`csi_gate_one_soft`, `Compiler/CompSccOfSoftOne.lean`, whose conclusion is `hgate`: on an SCC of
one bell with no self call the gate is the final pass alone, and returns the one-entry map of the
straight of `finishLFCS2` at `(finish ~)`, and the cache `[C1 C2 C3 C4 SURE']` of the run with that
entry put into `nary`).  As `sccGate_loop`: the entry of the member is a `FinW` by `hF` (the data
of the `%done` compile is `F`'s, with no pessimized need: the bell has no entry before), and the
rest of the new `nary.cache` by the leaf `hnest` (the cache `C1` the member's run leaves holds old
pairs and `FinW`s: the nested compiles) and `hmono` (`mono.cache` kept by the run). -/
theorem sccGate_one {F : FinData} {st : PSt} {sc : FinMap Bell Unit}
    {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)} (cape : Cape) (DATA FOL : Noun)
    (hone : FinMap.setNoun sc = setOne (C (C cape.toNoun DATA) FOL))
    (nm : Nomm) (env : Comp.CallEnv) (ord : NeedOrd) (C1 C2 C3 C4 SURE' : Noun)
    (hgate : nock (C csiBody (C (csiSam (setOne (C (C cape.toNoun DATA) FOL))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) st.hot (cacheNoun c0)) compK)) csiBody
      = (Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape DATA))).bind fun s =>
          (putF mugF (C (C cape.toNoun DATA) FOL) s.toNoun C1).map fun NARYU =>
            C (C (C (C (C cape.toNoun DATA) FOL) s.toNoun) (C (A 0) (A 0))) (cacheN NARYU C2 C3 C4 SURE'))
    (hmap : IsMap mugF C1)
    (hF : F st ⟨Sock.mk cape DATA, FOL⟩ env nm ord none)
    (hreal : (realOf st.long.code ⟨Sock.mk cape DATA, FOL⟩).isSome)
    (hmono : C2 = c0.mono.toNoun Straight.toNoun)
    (hnest : ∀ k v, Get C1 k v → Get (c0.nary.toNoun Straight.toNoun) k v ∨ FinW F st k v) :
    SccGate F st sc c0 := by
  intro M CA' hn
  rw [hone, hgate] at hn
  cases hfin : Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape DATA)) with
  | none => rw [hfin] at hn; simp at hn
  | some s =>
    rw [hfin] at hn
    obtain ⟨out, hput, hmo, hget⟩ := putF_spec mugF C1 (C (C cape.toNoun DATA) FOL) s.toNoun hmap
    simp only [Option.bind_some, hput, Option.map_some, Option.some.injEq, Noun.cell.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    subst hmono
    have hmM : IsMap mugF (C (C (C (C cape.toNoun DATA) FOL) s.toNoun) (C (A 0) (A 0))) := isMap_pairOne _ _
    refine ⟨out, C C3 (C C4 SURE'), rfl, hmo, hmM, fun k v hg => ?_, fun k v hg => ?_⟩
    · rcases Get_node.1 hg with ⟨rfl, rfl⟩ | h | h
      · exact (hget _ _).2 (Or.inl ⟨rfl, rfl⟩)
      · exact absurd h Get_atom
      · exact absurd h Get_atom
    · rcases (hget k v).1 hg with ⟨rfl, rfl⟩ | ⟨-, h⟩
      · exact Or.inr ⟨⟨Sock.mk cape DATA, FOL⟩, env, nm, ord, none, cape, DATA, s, rfl, rfl, hF, rfl, hreal, hfin⟩
      · exact hnest k v h

/-- **`AgreeE` after the two puts of the one-bell gate** (track I23; a PILL-SIDE fact of the nouns,
the one-bell twin of `agreeIP_uni`): the cache `[C1 C2 C3 C4 SURE]` the member's run leaves agrees
with `env` with the bell `b` in progress (`hag`), the gate puts the straight `s` at `b` in `C1`
(`hout`, `hmo`: the map `out`) and the bell's `sure` at `b` in `SURE` (`hputS`).  So the returned
cache agrees with `env` with no bell in progress, PROVIDED `env` reads the need of `s` and that
`sure` at `b` (`hneed`, `hsure`: facts of the MODEL and of the environment). -/
theorem agreeE_putOne {env : Comp.CallEnv} {C1 C2 C3 C4 SURE SURE' out : Noun} {b : Bell}
    {s : Straight (TreapMap mugF)} {sur : NeedOrd}
    (hag : AgreeIP env (fun k => k = b.toNoun) (cuRest (cacheN C1 C2 C3 C4 SURE)))
    (hmo : IsMap mugF out)
    (hout : ∀ k v, Get out k v ↔ (k = b.toNoun ∧ v = s.toNoun) ∨ (k ≠ b.toNoun ∧ Get C1 k v))
    (hputS : putF mugF b.toNoun sur.toNoun SURE = some SURE')
    (hneed : env.need b = some s.need) (hsure : env.sure b = sur) :
    AgreeE env (cuRest (cacheN out C2 C3 C4 SURE')) := by
  obtain ⟨hns, NR, MO, SC, INL, SU, hc, hNR, hSU, h1, h2⟩ := hag
  have hc' : cacheN C1 C2 C3 C4 SURE = cacheN NR MO SC INL SU := hc
  simp only [cacheN, Noun.cell.injEq] at hc'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc'
  obtain ⟨SU', hp, hmS, hgS⟩ := putF_spec mugF SURE b.toNoun sur.toNoun hSU
  obtain rfl : SURE' = SU' := Option.some.inj (hputS.symm.trans hp)
  refine ⟨hns, out, C2, C3, C4, SURE', rfl, hmo, hmS, fun b' u hu => ?_, fun b' v hv => ?_⟩
  · rcases (hout _ _).1 (getF_get_map hmo hu) with ⟨hk, rfl⟩ | ⟨hk, hg⟩
    · obtain rfl := bell_toNoun_inj hk
      exact ⟨⟨s.need, hneed, by simp [Straight.toNoun, nock_exec]⟩, sur.toNoun,
        getF_some hmS ((hgS _ _).2 (Or.inl ⟨rfl, rfl⟩))⟩
    · obtain ⟨hn, v, hv⟩ := h1 b' u (getF_some hNR hg)
      exact ⟨hn, v, getF_some hmS ((hgS _ _).2 (Or.inr ⟨hk, getF_get_map hSU hv⟩))⟩
  · rcases (hgS _ _).1 (getF_get_map hmS hv) with ⟨hk, rfl⟩ | ⟨hk, hg⟩
    · obtain rfl := bell_toNoun_inj hk
      exact ⟨by rw [hsure], s.toNoun, getF_some hmo ((hout _ _).2 (Or.inl ⟨rfl, rfl⟩))⟩
    · obtain ⟨e, u, hu⟩ := h2 b' v (getF_some hSU hg) hk
      exact ⟨e, u, getF_some hmo ((hout _ _).2 (Or.inr ⟨hk, getF_get_map hNR hu⟩))⟩

/-- **THE ONE-BELL CASE: THE RETURN, `RK` AND THE AGREEMENT** (track I22; what the leaf `one` of
`Glue.GateLeaves` asks, from the VALUE `csi_gate_one_soft` gives, as `sccGate_one`): the gate
returns when the model's finish answers (`hfin`, a MODEL FACT), and the returned cache `[NARYU C2 C3
C4 SURE']` keeps `RK` when the cache of the member's run does (`hrk`, a PILL LINK: K's run keeps
the rest predicate) and the bell's `sccs.cache` entry is the bell alone (`hsc`, a state fact): the
`+put:by` of the one entry keeps `nary.cache` closed.  Track I23: and it agrees with the gate
record's environment `envT` (`agreeE_putOne`) when the cache of the member's run does with the bell
in progress (`hag`, a PILL LINK: K's run keeps `QK`), `SURE'` is the `+put:by` of the bell's `sure`
(`hputS`: the premise `hput` of `csi_gate_one_soft`), and `envT` reads the need of the model's
straight and that `sure` at the bell (`hneed`, `hsure`: MODEL FACTS, the one-bell twins of
`LoopEnvIs`; at the table's witnesses they are the last two conjuncts of `Glue.OneAnsT`).
Track I24: at any `+sound` test `snd` of the model's finish (it was `snP st.long`; K's record
`OneCalleeS` of the bell names its own), and `hgate`, `hrk`, `hag` are THEOREMS from that record
(`Glue.sccRet_of_oneCalleeS`: K's run link `OneRunS` at no bell in progress).
Track I25: THE KIND IS A PARAMETER.  `hrk` is the tower's rest predicate `RKD SC0 MO0 inl ∅` of the
cache the member's run leaves (it was `RK`; K's run link gives `RKD`), `hw` says the kind admits the
one pair (`NestKind.wOk`; no hypothesis at the kind `Noun`), and the returned cache has `RKD` too
(`NestKind.put`): at the kind `Noun` that is `CacheDec` of the returned cache, which the gate record
read off the leaf `scc` until then (`sccGate_one`'s `hmono`, `hnest`; its `hF` is not needed at this
kind).  With it the returned map is a map (`isMap_pairOne`) whose pair is in the new `nary.cache`. -/
theorem sccRet_one {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm} {envT : Comp.CallEnv} {st : PSt} {sc : FinMap Bell Unit}
    {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)} (cape : Cape) (DATA FOL : Noun)
    (hone : FinMap.setNoun sc = setOne (C (C cape.toNoun DATA) FOL))
    (nm : Nomm) (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (ord : NeedOrd) (C1 C2 C3 C4 SURE SURE' : Noun)
    (hgate : nock (C csiBody (C (csiSam (setOne (C (C cape.toNoun DATA) FOL))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) st.hot (cacheNoun c0)) compK)) csiBody
      = (Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape DATA))).bind fun s =>
          (putF mugF (C (C cape.toNoun DATA) FOL) s.toNoun C1).map fun NARYU =>
            C (C (C (C (C cape.toNoun DATA) FOL) s.toNoun) (C (A 0) (A 0))) (cacheN NARYU C2 C3 C4 SURE'))
    (hmap : IsMap mugF C1)
    (hfin : (Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape DATA))).isSome)
    (hrk : Compiler.RKD SC0 MO0 inl (fun _ => False) (cuRest (cacheN C1 C2 C3 C4 SURE)))
    (hw : ∀ s, Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape DATA)) = some s → NestKind.wOk MO0 (C (C cape.toNoun DATA) FOL) s.toNoun)
    (hsc : getF mugF (C (C cape.toNoun DATA) FOL) SC0 = some (C (A 0) (setOne (C (C cape.toNoun DATA) FOL))))
    (hag : AgreeIP envT (fun k => k = C (C cape.toNoun DATA) FOL) (cuRest (cacheN C1 C2 C3 C4 SURE)))
    (sur : NeedOrd) (hputS : putF mugF (C (C cape.toNoun DATA) FOL) sur.toNoun SURE = some SURE')
    (hneed : ∀ s, Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape DATA)) = some s → envT.need ⟨Sock.mk cape DATA, FOL⟩ = some s.need)
    (hsure : envT.sure ⟨Sock.mk cape DATA, FOL⟩ = sur) :
    SccRet (Compiler.RKD SC0 MO0 inl (fun _ => False)) envT st sc c0 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hfin
  obtain ⟨out, hput, hmo, hget⟩ := putF_spec mugF C1 (C (C cape.toNoun DATA) FOL) s.toNoun hmap
  refine ⟨C (C (C (C cape.toNoun DATA) FOL) s.toNoun) (C (A 0) (A 0)), cacheN out C2 C3 C4 SURE', ?_,
    ⟨Compiler.rKP_empty.2 ?_, NestKind.put (SC' := C3) (INL' := C4) (SU' := SURE') hrk.2 hmap hput (hw s hs)⟩,
    agreeE_putOne (b := ⟨Sock.mk cape DATA, FOL⟩) hag hmo hget hputS (hneed s hs) hsure, fun k hk => ?_,
    isMap_pairOne _ _, fun k v hg => ⟨out, cacheN_slot2 _ _ _ _ _, ?_⟩⟩
  · rw [hone, hgate, hs]
    simp only [Option.bind_some, hput, Option.map_some]
  rotate_left
  · rw [hone, tapList_setOne] at hk
    obtain rfl : k = C (C cape.toNoun DATA) FOL := by simpa using hk
    exact ⟨_, Get_node.2 (Or.inl ⟨rfl, rfl⟩)⟩
  · rcases Get_node.1 hg with ⟨rfl, rfl⟩ | h | h
    · exact (hget _ _).2 (Or.inl ⟨rfl, rfl⟩)
    · exact absurd h Get_atom
    · exact absurd h Get_atom
  · obtain ⟨⟨NR1, MO, INL, SU, hc, hmi, hE⟩, NRc, h2, hcl⟩ := hrk.1.1
    have hc' : cacheN C1 C2 C3 C4 SURE = cacheN NR1 MO SC0 INL SU := hc
    simp only [cacheN, Noun.cell.injEq] at hc'
    obtain ⟨-, -, e3, e4, -⟩ := hc'
    have h2' : slot? 2 (cacheN C1 C2 C3 C4 SURE) = some NRc := h2
    rw [cacheN_slot2] at h2'
    have eN : C1 = NRc := Option.some.inj h2'
    rw [← eN] at hcl
    refine ⟨⟨out, C2, C4, SURE', by rw [e3]; rfl, e4 ▸ hmi, e4 ▸ hE⟩, out, cacheN_slot2 _ _ _ _ _, fun k u hu => ?_⟩
    have hg : Get out k u := getF_get_map hmo hu
    rcases (hget k u).1 hg with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · refine ⟨_, hsc, fun k' hk' => ?_⟩
      rw [tapList_setOne] at hk'
      obtain rfl : k' = C (C cape.toNoun DATA) FOL := by simpa using hk'
      exact ⟨_, hu⟩
    · obtain ⟨S, hS, hall⟩ := hcl k u (getF_some hmap h)
      refine ⟨S, hS, fun k' hk' => ?_⟩
      obtain ⟨u', hu'⟩ := hall k' hk'
      by_cases e : k' = C (C cape.toNoun DATA) FOL
      · exact ⟨s.toNoun, getF_some hmo ((hget _ _).2 (Or.inl ⟨e, rfl⟩))⟩
      · exact ⟨u', getF_some hmo ((hget _ _).2 (Or.inr ⟨e, getF_get_map hmap hu'⟩))⟩

end Glue
end SkaModel
end Formalization

-- N10 (2026-12-04): the statements changed with `SccFinal` (a key with no `nary.cache` entry)
open Formalization SkaModel Glue in
#check @Glue.sccFinal_of
open Formalization SkaModel Glue in
#check @Glue.sccFinal_of_cases
open Formalization SkaModel Glue in
#check @Glue.sccFinal_at17
open Formalization SkaModel Glue in
#print axioms Glue.sccFinal_at17
-- I22 (2026-12-04)
open Formalization SkaModel Glue in
#check @Glue.sccCase_at17
open Formalization SkaModel Glue in
#check @Glue.sccCase_run17
open Formalization SkaModel Glue in
#print axioms Glue.sccCase_run17
open Formalization SkaModel Glue in
#check @Glue.sccRet_one
open Formalization SkaModel Glue in
#print axioms Glue.sccRet_one
-- I23 (2026-12-04)
open Formalization SkaModel Glue in
#check @Glue.agreeE_putOne
open Formalization SkaModel Glue in
#check @Glue.loopSide_at17
open Formalization SkaModel Glue in
#check @Glue.loopHyp_at17
-- I25 (2026-12-04)
#check @Formalization.SkaModel.Glue.isMap_pairOne
#check @Formalization.SkaModel.Glue.sccRet_one
#print axioms Formalization.SkaModel.Glue.sccRet_one
