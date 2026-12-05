import lemmas.Glue.UnaryGate8
import lemmas.Compiler.PokeLinkFastKeep
import lemmas.Compiler.CompSccMiss
import lemmas.Compiler.PokeLinkHotTop
import lemmas.Compiler.OptRingLink

/-!
# The interpreter's own `%dire` at a reached state (track P, README Gaps 23)

The statement admits only `%full` and `%fast` from outside; the only `%dire` pokes are those of
`+eval-top` (`%jmp`, `%jsp`, `%cal`, `%csl`, `%meaf`), with both flags.  Here, at a key `b` of a
`PGood7` state with `jets-hot = ~` and a bell `+validate-bell` keeps:

* `dire_mid` (`PokeOtherFast.lean`): the state `+scc-of` returns is `PGood6`, its set the key's SCC;
* **`naryImageAt_of_gate8`**: the image of `+compile-scc` at a key from four fields that K's
  records `GateRest8` and `GateRestH` share (the way `unaryImageAt_of_gateDS` reads the gate of
  `+compile-unary`): `csi` is the same call of `+compile-scc-in` (`cscG_iff`, `cu_csi_eq`), `nmDec`
  decodes the map (the field `top` until track I23, through `nmDec_of_top`), `dec` and `rest` the cache (`cacheNoun_of_dec`);
* `imagesAt`: both images at every key, from `GateRest8All` and `FlagsLoob`: at a hint-free key
  the mono image through `unaryGateAtS_of_good5`, at a hinted key (was the leaf
  `DireLeaves.imageH`) through K's hinted gate `cu_gate_hint_sccDS` on `GateRestH`;
* `cmpLinkAt_key`: `CmpLinkAt` at both flags (`monoLinkAt_of`, `naryLinkAt_of` on the route's
  `compileScc`);
* `cmp_good`: the callee's straight is in the class, and the cache it returns keeps the class
  of both caches (`CacheIn`), `CacheGood` and `SccsIs` (`compiledMono_good`, `UnaryCacheKeeps6`,
  `UnarySccsIs6` at `&`; the invariant's `CacheIn` at a hit and `naryMiss_of_gate` at `|`: the
  record's `rest`, `dec`, `agree` with the leaves `DireLeaves.naryCls`, `naryKeys`);
  `good7_cache`: a cache write with those keeps `PGood7`;
* **`direPokeAt`**: the pill's `%dire` is the model's, and it keeps `PGood7`, `long` and
  `jets-hot = ~` (the `%dire` case of `NonJets9`, at a key);
* **`direOnKeys`** (was the leaf `DireOnKeys`, `tools/hoon/direoff.hoon`): a `%dire` that
  returns, in the pill or in the model, is at a valid key of `code`.  Off the keys the caches
  miss (`noKey_miss`: the clauses `monoKeys`, `naryKeys`, `inlKeys` of `CacheGood`, `SccsIs`),
  `+scc-of` returns `[b ~ ~]` (`sccOfP_noKey`), `+compile-unary` crashes (`cu_gate_miss`) and so
  does `+compile-scc` (`cscG_noKey`, `Compiler/CompSccMiss.lean`): `cmp_noKey`,
  `pokeS_dire_noKey`, `pokeN_dire_noKey`; a bell `+validate-bell` rejects crashes the pill
  (`pokeDireBad`) and is no key (`KeysValid`);
* `KeysValid` (the keys of `code` are bells `+validate-bell` keeps) is a clause of `PGood9` since
  P12 (2026-12-01), kept by `%fast` and `%dire` (`long` kept) and, across `%full`, by the
  THEOREM `skaKeysValid` (`Compiler/PokeLinkHot.lean`; was the leaf `SkaKeysValid`);
* **`fullPokeAt`** / `pokeFull_of` (P12: the pill's `%full` is the model's at a reached state; was
  the leaf `PokeParts17.full`): K's `pokeModel_fullGood6K` with `cmpLinkAt_key` at the mid state
  and the ONE leaf `SpRestReach` (the baking half of `+ska-poke`);
* `direStep9` (a `%dire` at a reached state, any bell), `fullStep9` (`%full` keeps `PGood9`:
  the model's `good9_full_step` on K's `good6_full_stepK`, through `fullPokeAt`),
  `reach9_of` (every reached core is a `PGood9` state: `%full`
  by `fullStep9`, `%fast` by `fastStep9`, `%dire` by `direStep9`; `PokeReach` has no other step)
  and `pokeDire_of` (`PokeDire`);
* track K59 (2026-12-05): **`reachClause_of`**, the induction of `reachInl_of` over a clause `Q` of
  the state whose keepers are hypotheses on the model's step (`reachInl_of` is the instance at the
  empty clause), and **`cmp_agree`**, the gate's own keeper of `AgreeE` at the record's `env`
  (`gateRestAt_shared`, `csc_cache_of_eq`, `unaryCache_of_at`, `agreeE_cache`, `agreeE_empty`,
  `agreeE_env`); the clause `AgreeE (envTab ..)` itself is carried in `Glue/AgreeReach.lean`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan

/-- **The open leaves of the interpreter's `%dire`**: what K's record does not say of the miss
of `+compile-scc` at the SCC of a key `b` of a `PGood6` state with `jets-hot = ~` (owners in the
field comments), asked where `W` holds (P12, 2026-12-01: the assembly's instance is `UnaryRun`,
the states at which the pokes run the compile; at an arbitrary `PGood6` state `nary.cache`,
`sure.cache` and `inl.cache` are not the compiler's, `tools/hoon/plantcache.hoon`).  (Until
2026-12-01 the record had `imageH`, `naryHit` and one field `naryMiss` that also asked `mono`'s
class, `SccsIs` and all of `CacheGood`: now `imagesAt` at a hinted key, the nary half of
`PGood.inCls`, and `naryMiss_of_gate`.) -/
structure DireLeaves (Ar : ArmsP) (Cls : Straight (TreapMap mugF) → Prop) (W : PSt → Bell → Prop) : Prop where
  /-- D: `+compile-scc` on a key's SCC gives the key a straight of the class, and every straight
  of the `nary` cache it returns is in the class (the analogue of `UnaryKeeps`) -/
  naryCls : ∀ (st : PSt) b (e : VarEntry FinMap) r, W st b → PGood6 Cls st → st.hot = A 0 →
    FinMap.get st.long.code b = some e →
    Ar.compileScc (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (∀ s, FinMap.get r.1 b = some s → Cls s) ∧ ∀ b' s, FinMap.get r.2.nary b' = some s → Cls s
  /-- K: the keys of the cache `+compile-scc` returns (the statement of `UnaryRestKeys6` at the
  other gate): every key of `sure.cache` is a bell (`SureBells`).  Track D1 (2026-12-05): until then
  the field asked `RestKeys`, whose clause on `inl.cache` is now a theorem from the record's `rest`
  (`Compiler.inlKeys_of_rest`, in `naryMiss_of_gate`). -/
  naryKeys : ∀ (st : PSt) b (e : VarEntry FinMap) r, W st b → PGood6 Cls st → st.hot = A 0 →
    FinMap.get st.long.code b = some e →
    Ar.compileScc (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r → SureBells r.2

/-- **The image of `+compile-scc` from K's record** at the key's SCC: from the fields `csi`,
`nmDec`, `dec`, `rest`, which `GateRest8` and its hinted twin `GateRestH` share. -/
theorem naryImageAt_of_gate8 {fl : Flags} {st : PSt} {b : Bell} {NM CA : Noun} {inl : Noun → Option Nomm}
    (hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA))
    (hnm : ∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun)
    (hdec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA)
    (hrest : Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest CA)) : NaryImageAt fl st (sccSet st.long.code b) := by
  have hc := hcsi
  rw [cu_csi_eq] at hc
  exact naryImageAt_of_csi fl hc hnm (cacheNoun_of_dec hdec hrest.1)

variable {Cls : Straight (TreapMap mugF) → Prop}

/-- **Both images at a key where the class `W` of the record holds**, from K's record
`GateRest8All` and `FlagsLoob`: at a hint-free
key `GateRest8` (the mono image through `unaryGateAtS_of_good5`), at a hinted key `GateRestH`
(the mono image is K's hinted gate `cu_gate_hint_sccDS`, as in `unaryOutH_of_gateH`). -/
theorem imagesAt {W : PSt → Bell → Prop} (hGR : GateRest8All flagsOf Cls W)
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} (hw : W st b) (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) :
    UnaryImageAt flagsOf st b (sccSet st.long.code b) ∧ NaryImageAt flagsOf st (sccSet st.long.code b) := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hw hg hh he hcole
  cases hd : e.nomm.noHint
  · rw [hd] at H
    obtain ⟨inl, D, H⟩ := H
    obtain ⟨hgot, hv⟩ := gateGot_of_key flagsOf st b e he
    obtain ⟨ht, hR, hS⟩ := heights_good5 hg.good5
    obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg.good5.good4.good3
    obtain ⟨CA', -, -, hRK, hDec, hn⟩ := cu_gate_hint_sccDS b.toNoun (FinMap.setNoun (sccSet st.long.code b))
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE
      (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) inl e.nomm ht D hgot hv hcole H.csi H.agree H.rest
      H.dec H.hint (envOf_from _ _ need sure sof)
      (fun b' hb' => ⟨codeInfos_of_closed hg.good5.good4.good3.good2.closed (hFL st hg) he b'
        (hintBells_sub_infos _ _ hb'), ringAtG_of_good hg hh hcole b', rfl⟩)
      H.means H.ana hsg hcj hS (fun b' hD => calleeHSDS_of_Sw hsg hS (H.table ht hR hS b' hD)) H.callees
    exact ⟨unaryImageAt_of_gate flagsOf st b _ _ NM
        (fun CA'' => Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest CA'') ∧
          CacheDec (st.cache.mono.toNoun Straight.toNoun) CA'')
        ⟨CA', ⟨hRK, hDec⟩, hn⟩ H.nmDec (fun CA'' h => cacheNoun_of_dec h.2 h.1.1),
      naryImageAt_of_gate8 H.csi H.nmDec H.dec H.rest⟩
  · rw [hd] at H
    obtain ⟨inl, D, H⟩ := H
    have H5 := gateRest5_of_Sw hg.good5 (gateRest5Sw_of_8 he hcole (codeRingAt_of_good hg hh (hFL st hg) he hcole) H)
    obtain ⟨ht, HS⟩ := unaryGateAtS_of_good5 hg.good5 H5
    exact ⟨unaryImageAt_of_gateDS HS, naryImageAt_of_gate8 H.csi H.nmDec H.dec H.rest⟩

/-- **The callee's link at a key**, at both flags. -/
theorem cmpLinkAt_key {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {W : PSt → Bell → Prop} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf Cls W) (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} (hw : W st b) (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (m : Bool) : CmpLinkAt flagsOf Ar m st b (sccSet st.long.code b) := by
  obtain ⟨hU, hN⟩ := imagesAt hGR hFL hw hg hh he
  cases m
  · exact naryLinkAt_of flagsOf Ar hR.compileScc st b _ hN
  · exact (cmpLinkAt_true flagsOf Ar st b _).2 (monoLinkAt_of flagsOf Ar hR.compileUnary st b _ hU (monoMissAt_of flagsOf st b _))

/-- **The fields `GateRest8` and `GateRestH` share** (track K59: cut out of `naryMiss_of_gate`,
for `cmp_agree` too): the gate's equation `csi`, the agreement of the cache it returns with the
record's `env`, `RK`, `CacheDec` and `inlIs`, at either flag of the key's nomm. -/
theorem gateRestAt_shared {fl : Flags} {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {env : Comp.CallEnv} {h : Bool} (H : GateRestAt fl st b e NM CA COLE env h) :
    ∃ inl : Noun → Option Nomm,
      nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code)
        (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA) ∧
      AgreeE env (cuRest CA) ∧ Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest CA) ∧
      CacheDec (st.cache.mono.toNoun Straight.toNoun) CA ∧
      (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → inl = Compiler.inlSt st.long.code) := by
  cases h
  · obtain ⟨inl, D, H⟩ := H
    exact ⟨inl, H.csi, H.agree, H.rest, H.dec, H.inlIs⟩
  · obtain ⟨inl, D, H⟩ := H
    exact ⟨inl, H.csi, H.agree, H.rest, H.dec, H.inlIs⟩

/-- **The cache of `compileSccP` at a key's SCC is the `CA` of the gate's equation** (track K59:
cut out of `naryMiss_of_gate`; the twin of `cu_cache_of_eq`): `cscG_iff`, `cu_csi_eq`. -/
theorem csc_cache_of_eq {fl : Flags} {st : PSt} {b : Bell} {NM CA : Noun}
    (hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA))
    {r : FinMap Bell (Straight (TreapMap mugF)) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileSccP fl (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) : CA = cacheNoun r.2 := by
  unfold compileSccP at hr
  split at hr
  · rename_i hx
    have hspec := Classical.choose_spec hx
    rw [Option.some.inj hr, cscG_iff, ← cu_csi_eq b.toNoun, hcsi] at hspec
    simp only [cscResNoun, Option.some.injEq, Noun.cell.injEq] at hspec
    exact hspec.2
  · cases hr

/-- **The miss of `+compile-scc` at a key's SCC** (was the leaf `DireLeaves.naryMiss`; P9's
point 7.1, at every key since `GateRest8` and `GateRestH` share the fields read here): the
product of `compileSccP` is the `[NM CA]` of the record's `csi` (`cscG_iff`, `cu_csi_eq`), so
`rest` gives the state's `sccs` (`SccsIs`), `dec` the state's `mono` (its class and its keys),
and `agree`, `rest` with the leaf's keys give `CacheGood` (`cacheGood_of_rest`); the class of
the `nary` straights is the leaf's. -/
theorem naryMiss_of_gate {Ar : ArmsP} {W : PSt → Bell → Prop} (hCA : Ar.compileScc = compileSccP flagsOf)
    (hGR : GateRest8All flagsOf Cls W)
    (hWI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hX : DireLeaves Ar Cls W) {st : PSt} {b : Bell} {e : VarEntry FinMap}
    {r : FinMap Bell (Straight (TreapMap mugF)) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hw : W st b) (hg : PGood6 Cls st) (hh : st.hot = A 0) (he : FinMap.get st.long.code b = some e)
    (hr : Ar.compileScc (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) :
    (∀ s, FinMap.get r.1 b = some s → Cls s) ∧ CacheIn Cls r.2 ∧ CacheGood st.long.code r.2 ∧
      SccsIs st.long.code r.2.sccs ∧ SccsClosedM st.long.code r.2.sccs ∧
      (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Compiler.InlEnt (Compiler.inlSt st.long.code) r.2.rest.1) := by
  have g2 := hg.good5.good4.good3.good2
  obtain ⟨hc1, hc2⟩ := hX.naryCls st b e r hw hg hh he hr
  have hK := hX.naryKeys st b e r hw hg hh he hr
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hw hg hh he hcole
  obtain ⟨inl, hcsi, hagree, hrest, hdec, hT⟩ := gateRestAt_shared H
  have eCA : CA = cacheNoun r.2 := csc_cache_of_eq hcsi (by rw [hCA] at hr; exact hr)
  subst eCA
  obtain ⟨hs, hm, hcg⟩ := cacheGood_of_rest hg hagree hrest hdec
  have hrest' := hrest
  rw [hT (hWI st b hw)] at hrest'
  exact ⟨hc1, ⟨fun b' s hb' => g2.good.inCls.1 b' s (by rw [← hm]; exact hb'), hc2⟩, hcg ⟨hK, inlKeys_of_rest hrest'⟩,
    hs ▸ hg.good5.sccsIs, hs ▸ hg.good5.sccsClosed, fun hI => inlEnt_of_rest (hT hI ▸ hrest)⟩

/-- **The cache of `compileUnaryP` is the `CA'` of the gate's equation** (the lines
`cu_cache_of_gateS` and `cu_sccs_of_gateS` share, over any option the gate maps). -/
theorem cu_cache_of_eq {fl : Flags} {st : PSt} {b : Bell} {sc : FinMap Bell Unit} {NM CA' : Noun}
    {o : Option (Straight (TreapMap mugF))}
    (hg : nock (C cuGB (C (cuSam b.toNoun (FinMap.setNoun sc) (codeNoun fl st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) compK)) cuGB = o.map fun s => C (C s.toNoun NM) CA')
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP fl b sc st.long st.jets st.hot st.cache = some r) : CA' = cacheNoun r.2 := by
  unfold compileUnaryP at hr
  split at hr
  · rename_i hx
    have hspec := Classical.choose_spec hx
    cases hr
    have hspec' : nock (C cuGB (C (cuSam b.toNoun (FinMap.setNoun sc) (codeNoun fl st.long.code)
        (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) compK)) cuGB = some (cuResNoun (Classical.choose hx)) :=
      hspec
    rw [hg] at hspec'
    obtain ⟨s, -, e⟩ := Option.map_eq_some_iff.1 hspec'
    exact (Noun.cell.inj e).2
  · cases hr

/-- **THE CACHE `+compile-unary` RETURNS, OVER THE KIND, FROM THE PARTS OF THE GATE RECORD** (track
K58: `unaryCache_of_gate8` with the kind `MO0 : μ` of a `NestKind` in the place of the state's
`mono.cache` noun, and the fields of `GateRest8` / `GateRestH` as hypotheses, so that the two
records, which stand in the statement of the top's `hT.env`, keep their form): from the gate
`+compile-scc-in` (`hcsi`), the agreement, `RK` and the kind's `dec` of the cache after it, the
class of the key's nomm, the table of callees and the kind's leaves at the kind, and the field
`callees`, the cache `+compile-unary` returns agrees with `env`, has `RK` and THE KIND'S `dec`
(`cu_gate_hint_kind` at a hinted key, `cu_gate_dir_kind` at a hint-free one).  At the kind
`nestKindOf` the last is: `mono.cache` unchanged, every pair of `nary.cache` an old pair or a
`FinW` (`Glue.unaryNest_of_leaves`). -/
theorem unaryCache_of_parts {μ : Type} [NestKind μ] {MO0 : μ} {st : PSt}
    {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun} {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {inl : Noun → Option Nomm} {D : Bell → Prop}
    (hg : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (he : FinMap.get st.long.code b = some e) (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA))
    (hagree : AgreeE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (cuRest CA))
    (hrest : Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest CA)) (hdec : NestKind.dec MO0 CA)
    (hcl : cond e.nomm.noHint (DirOk e.nomm) (HintOkM e.nomm) = true)
    (hmeans : e.nomm.noHint = false →
      ∀ b' ∈ meanBells e.nomm, ∃ c, Compiler.codeOf (codeNoun flagsOf st.long.code) b' = some c)
    (hana : CodeAna (codeNoun flagsOf st.long.code))
    {ht : Noun → Nat} (hht : HtScc (sccsNoun st.cache.sccs) ht)
    (htab : ∀ b', D b' → CalleeHSDSw (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      (sccsNoun st.cache.sccs) MO0 (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot inl ht D b')
    (hkl : ∀ b', D b' → KindLeafAt MO0 (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot inl
      (Above ht (ht b'.toNoun)) b')
    (hcal : ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
      AnyCalleeH (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (FinMap.setNoun (sccSet st.long.code b)) D
        (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
          (C st.jets (callsNoun st.long)) st.hot NM)
        (cuRest CA) b')
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP flagsOf b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) :
    AgreeE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (cuRest (cacheNoun r.2)) ∧
      Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest (cacheNoun r.2)) ∧ NestKind.dec MO0 (cacheNoun r.2) := by
  obtain ⟨hgot, hv⟩ := gateGot_of_key flagsOf st b e he
  obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg.good5.good4.good3
  cases hd : e.nomm.noHint
  · rw [hd] at hcl hcal
    obtain ⟨CA', -, hA, hRK, hDec, hn⟩ := cu_gate_hint_kind b.toNoun (FinMap.setNoun (sccSet st.long.code b))
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE
      (sccsNoun st.cache.sccs) MO0
      (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) inl e.nomm ht D hgot hv hcole hcsi hagree hrest
      hdec hcl (envOf_from _ _ need sure sof)
      (fun b' hb' => ⟨codeInfos_of_closed hg.good5.good4.good3.good2.closed hFL he b'
        (hintBells_sub_infos _ _ hb'), ringAtG_of_good hg hh hcole b', rfl⟩)
      (hmeans hd) hana hsg hcj hht (fun b' hD => calleeHSDS_of_Sw hsg hht (htab b' hD)) hkl hcal
    have eCA := cu_cache_of_eq hn hr
    subst eCA
    exact ⟨hA, hRK, hDec⟩
  · rw [hd] at hcl hcal
    obtain ⟨CA', -, hA, hRK, hDec, hn⟩ := cu_gate_dir_kind b.toNoun (FinMap.setNoun (sccSet st.long.code b))
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE
      (sccsNoun st.cache.sccs) MO0
      (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) inl e.nomm ht D hgot hv hcole hcsi hagree hrest
      hdec hcl (envOf_from _ _ need sure sof) (codeRingAt_of_good hg hh hFL he hcole) hana hsg hcj hht
      (fun b' hD => calleeHSDS_of_Sw hsg hht (htab b' hD)) hkl hcal
    have eCA := cu_cache_of_eq hn hr
    subst eCA
    exact ⟨hA, hRK, hDec⟩

/-- **What a record `GateRestAt` at an explicit `env` gives of the cache `+compile-unary` returns**
(track K59: the body of `unaryCache_of_gate8`, whose statement hides the record's `env` under `∃`):
`AgreeE` AT THE RECORD'S `env`, `RK` at the state's `sccs` and `CacheDec` at the state's `mono`
(`unaryCache_of_parts` at the kind `Noun`, at either flag of the key's nomm). -/
theorem unaryCache_of_at {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hg : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (he : FinMap.get st.long.code b = some e) (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (H : GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      e.nomm.noHint)
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP flagsOf b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) :
    ∃ inl : Noun → Option Nomm,
      AgreeE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (cuRest (cacheNoun r.2)) ∧
      Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest (cacheNoun r.2)) ∧
      CacheDec (st.cache.mono.toNoun Straight.toNoun) (cacheNoun r.2) ∧
      (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → inl = Compiler.inlSt st.long.code) := by
  obtain ⟨ht, hR, hS⟩ := heights_good5 hg.good5
  cases hd : e.nomm.noHint
  · rw [hd] at H
    obtain ⟨inl, D, H⟩ := H
    obtain ⟨hA, hRK, hDec⟩ := unaryCache_of_parts (MO0 := st.cache.mono.toNoun Straight.toNoun) hg hh hFL he
      hcole H.csi H.agree H.rest H.dec (by rw [hd]; exact H.hint) (fun _ => H.means) H.ana hS (H.table ht hR hS)
      (fun _ _ => kindLeafAt_noun) (by rw [hd]; exact H.callees) hr
    exact ⟨inl, hA, hRK, hDec, H.inlIs⟩
  · rw [hd] at H
    obtain ⟨inl, D, H⟩ := H
    obtain ⟨hA, hRK, hDec⟩ := unaryCache_of_parts (MO0 := st.cache.mono.toNoun Straight.toNoun) hg hh hFL he
      hcole H.csi H.agree H.rest H.dec (by rw [hd]; exact H.dir) (fun h => by rw [hd] at h; cases h) H.ana hS
      (H.table ht hR hS) (fun _ _ => kindLeafAt_noun) (by rw [hd]; exact H.callees) hr
    exact ⟨inl, hA, hRK, hDec, H.inlIs⟩

/-- **What K's record gives of the cache `+compile-unary` returns at a key** (P12, 2026-12-01),
at both kinds of key: `AgreeE`, `RK` at the state's `sccs` and `CacheDec` at the state's `mono`
(`cu_gate_dir_sccDS` at a hint-free key, K's hinted gate `cu_gate_hint_sccDS` at a hinted one). -/
theorem unaryCache_of_gate8 {W : PSt → Bell → Prop} (hGR : GateRest8All flagsOf Cls W)
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} (hw : W st b) (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e)
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP flagsOf b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) :
    ∃ (env : Comp.CallEnv) (inl : Noun → Option Nomm), AgreeE env (cuRest (cacheNoun r.2)) ∧
      Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest (cacheNoun r.2)) ∧
      CacheDec (st.cache.mono.toNoun Straight.toNoun) (cacheNoun r.2) ∧
      (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → inl = Compiler.inlSt st.long.code) := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hw hg hh he hcole
  obtain ⟨inl, h⟩ := unaryCache_of_at hg hh (hFL st hg) he hcole H hr
  exact ⟨_, inl, h⟩

/-- **`+compile-unary` keeps `SccsIs` and `SccsGoodM` at a key of the class `W`, at `jets-hot = ~`** (was the
leaf `DireParts.sccsIs : UnarySccsIs6`): the cache it returns has the state's `sccs`
(`unaryCache_of_gate8`). -/
theorem unarySccsIs_of_gate8 {Ar : ArmsP} {W : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf Cls W) (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code) :
    UnarySccsIs6 Ar Cls (fun st b => W st b ∧ st.hot = A 0) := by
  intro st b e r hw hg he hr
  rw [hUA] at hr
  obtain ⟨env, inl, hA, hR, hD, -⟩ := unaryCache_of_gate8 hGR hFL hw.1 hg hw.2 he hr
  obtain ⟨hs, -, -⟩ := cacheGood_of_rest hg hA hR hD
  rw [hs]
  exact ⟨hg.good5.sccsIs, hg.good5.good4.good3.good2.cache.sccs, hg.good5.sccsClosed⟩

/-- **`+compile-unary` keeps `CacheGood` at a key, at `jets-hot = ~`** (was the leaf
`DireParts.cacheKeeps : UnaryCacheKeeps6`), from K's record and the keys of the cache it returns
(the leaf `UnaryRestKeys6` at `SureBells`: every key of `sure.cache` is a bell).  Track D1
(2026-12-05): the clause of `RestKeys` on `inl.cache` is derived here, from the record's `rest` at
`inl = inlSt ..` (`inlIs` at the state clause `hWI`; `Compiler.inlKeys_of_rest`). -/
theorem unaryCacheKeeps_of_gate8 {Ar : ArmsP} {W : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf Cls W) (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code)
    (hWI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hRK : UnaryRestKeys6 flagsOf Cls W fun _ c => SureBells c) :
    UnaryCacheKeeps6 Ar Cls (fun st b => W st b ∧ st.hot = A 0) := by
  intro st b e r hw hg he hr
  rw [hUA] at hr
  obtain ⟨env, inl, hA, hR, hD, hT⟩ := unaryCache_of_gate8 hGR hFL hw.1 hg hw.2 he hr
  have hR' := hR
  rw [hT (hWI st b hw.1)] at hR'
  exact (cacheGood_of_rest hg hA hR hD).2.2 ⟨hRK st b e r hw.1 hg he hr, inlKeys_of_rest hR'⟩

/-- **`+compile-unary` keeps the state clause of `inl.cache` at a key, at `jets-hot = ~`** (N4;
the gate's own keeper, N3's 3.1): where every entry of the state's `inl.cache` is the model's nomm
of its key, the record's `inl` is the model (`inlIs`), and the `RK` of the cache the gate returns
says the same of every entry of the new `inl.cache` (`inlEnt_of_rest`). -/
theorem unaryInl_of_gate8 {W : PSt → Bell → Prop} (hGR : GateRest8All flagsOf Cls W)
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} (hw : W st b) (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e)
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP flagsOf b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r)
    (hI : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1) :
    Compiler.InlEnt (Compiler.inlSt st.long.code) r.2.rest.1 := by
  obtain ⟨env, inl, -, hR, -, hT⟩ := unaryCache_of_gate8 hGR hFL hw hg hh he hr
  rw [hT hI] at hR
  exact inlEnt_of_rest hR

/-- **What the callee returns at a key**: its straight is in the class, and its cache keeps
the class of both caches, `CacheGood` and `SccsIs`.  The leaves are asked at `W`, which holds of
the state and the bell (`hw`). -/
theorem cmp_good {Ar : ArmsP} {W : PSt → Bell → Prop} (hCA : Ar.compileScc = compileSccP flagsOf)
    (hUA : Ar.compileUnary = compileUnaryP flagsOf) (hGR : GateRest8All flagsOf Cls W)
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code)
    (hWI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hU : UnaryKeeps Ar Cls W KeyScc) (hRK : UnaryRestKeys6 flagsOf Cls W fun _ c => SureBells c)
    (hX : DireLeaves Ar Cls W) {st : PSt} {b : Bell} {e : VarEntry FinMap} (hw : W st b) (hg : PGood6 Cls st)
    (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (m : Bool)
    {p : Straight (TreapMap mugF) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hp : (if m then compiledMono Ar st b (sccSet st.long.code b) else compiledNary Ar st b (sccSet st.long.code b)) =
      some p) :
    Cls p.1 ∧ CacheIn Cls p.2 ∧ CacheGood st.long.code p.2 ∧ SccsIs st.long.code p.2.sccs ∧
      SccsClosedM st.long.code p.2.sccs ∧
      (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Compiler.InlEnt (Compiler.inlSt st.long.code) p.2.rest.1) := by
  have g2 := hg.good5.good4.good3.good2
  cases m
  · simp only [Bool.false_eq_true, if_false] at hp
    unfold compiledNary at hp
    split at hp
    · rename_i s hs
      cases hp
      exact ⟨g2.good.inCls.2 b s hs, g2.good.inCls, g2.cache, hg.good5.sccsIs, hg.good5.sccsClosed, id⟩
    · obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨h1, h2, h3, h4⟩ := naryMiss_of_gate hCA hGR hWI hX hw hg hh he hr
      exact ⟨h1 s hs, h2, h3, h4⟩
  · simp only [if_true] at hp
    obtain ⟨c1, c2⟩ := compiledMono_good hU st g2.good b _ p hp hw ⟨⟨e, he⟩, rfl⟩
    unfold compiledMono at hp
    split at hp
    · cases hp
      exact ⟨c1, c2, g2.cache, hg.good5.sccsIs, hg.good5.sccsClosed, id⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
      have hu := unarySccsIs_of_gate8 hUA hGR hFL st b e r ⟨hw, hh⟩ hg he hr
      exact ⟨c1, c2, cacheGood_mono he _ (unaryCacheKeeps_of_gate8 hUA hGR hFL hWI hRK st b e r ⟨hw, hh⟩ hg he hr),
        hu.1, hu.2.2, fun hI => unaryInl_of_gate8 hGR hFL hw hg hh he (hUA ▸ hr) hI⟩

/-- **`AgreeE` reads the cache through `nary.cache` and `sure.cache` only** (track K59): not
through `mono.cache` (the put of `+compiled-mono`), `sccs.cache` (`+scc-of`) nor `inl.cache`. -/
theorem agreeE_cache {env : Comp.CallEnv} {c c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (h : AgreeE env (cuRest (cacheNoun c))) (hn : c'.nary = c.nary) (hs : c'.rest.2 = c.rest.2) :
    AgreeE env (cuRest (cacheNoun c')) := by
  obtain ⟨-, NR, MO, SC, INL, SU, e, hNR, hSU, h1, h2⟩ := h
  have e' : cacheNoun c = cacheN NR MO SC INL SU := e
  simp only [cacheNoun, cacheN, Noun.cell.injEq] at e'
  obtain ⟨rfl, -, -, -, rfl⟩ := e'
  refine ⟨cu_entry_nosoft _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hn]; exact hNR
  · rw [hs]; exact hSU
  · rw [hn, hs]; exact h1
  · rw [hn, hs]; exact h2

/-- **A cache with no `nary.cache` and no `sure.cache` entry agrees with every `env`** (track
K59: the start state, and the cache `%fast` empties). -/
theorem agreeE_empty (env : Comp.CallEnv) {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hn : c.nary = Treap.empty) (hs : c.rest.2 = A 0) : AgreeE env (cuRest (cacheNoun c)) := by
  have e : c.nary.toNoun Straight.toNoun = A 0 := by
    rw [hn]; exact FinMap.toNoun_of_none (fun _ => rfl)
  refine ⟨cu_entry_nosoft _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact IsMap.nil
  · rw [hs]; exact IsMap.nil
  · intro b u hb
    rw [e] at hb
    simp [getF] at hb
  · intro b v hb
    rw [hs] at hb
    simp [getF] at hb

/-- **`AgreeE` reads `env` through `need` and `sure` at the keys of `nary.cache` only** (track
K59; every key of `sure.cache` is one, by `AgreeE` itself): not through `ring`, `cod`, `sof`, and
not at another bell.  So it moves to an `env'` with the same `need` and `sure` at those keys (the
table after `+ska-poke`, under the frame of the table model, `Glue.agrT_mid`). -/
theorem agreeE_env {env env' : Comp.CallEnv} {x : GenRest} (h : AgreeE env x)
    (hk : ∀ NR MO SC INL SU, x.cache = cacheN NR MO SC INL SU → IsMap mugF NR →
      ∀ (b : Bell) u, getF mugF b.toNoun NR = some (C (A 0) u) →
        env'.need b = env.need b ∧ env'.sure b = env.sure b) : AgreeE env' x := by
  obtain ⟨hns, NR, MO, SC, INL, SU, e, hNR, hSU, h1, h2⟩ := h
  refine ⟨hns, NR, MO, SC, INL, SU, e, hNR, hSU, fun b u hb => ?_, fun b v hb => ?_⟩
  · obtain ⟨⟨nb, hnb, hsl⟩, hv⟩ := h1 b u hb
    exact ⟨⟨nb, by rw [(hk _ _ _ _ _ e hNR b u hb).1]; exact hnb, hsl⟩, hv⟩
  · obtain ⟨rfl, u, hu⟩ := h2 b v hb
    exact ⟨by rw [(hk _ _ _ _ _ e hNR b u hu).2], u, hu⟩

/-- **THE CACHE THE CALLEE OF A POKE RETURNS AGREES WITH THE RECORD'S `env`, WHERE THE STATE'S
CACHE DOES** (track K59, the gate's own keeper of the clause `AgreeE`; the twin of the last
conjunct of `cmp_good` for `InlEnt`), from a record `GateRestAt` at an explicit `env`:
* a hit of `+compiled-nary` or `+compiled-mono` returns the state's cache (`h0`);
* a miss of `+compiled-nary`: the cache `+compile-scc` returns is the `CA` of the record's `csi`
  (`csc_cache_of_eq`), and the record's field `agree` is `AgreeE env (cuRest CA)`;
* a miss of `+compiled-mono`: `unaryCache_of_at` (the gate, then the mono run, whose
  `+callee-need` compiles the callees' SCCs), then the put into `mono.cache`, which `AgreeE` does
  not read (`agreeE_cache`).
So the NEW `sure.cache` entries are tied to `env.sure` by the record itself: no link beyond it. -/
theorem cmp_agree {Ar : ArmsP} (hCA : Ar.compileScc = compileSccP flagsOf)
    (hUA : Ar.compileUnary = compileUnaryP flagsOf) {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hg : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (he : FinMap.get st.long.code b = some e) (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (H : GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      e.nomm.noHint)
    (h0 : AgreeE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (cuRest (cacheNoun st.cache)))
    (m : Bool) {p : Straight (TreapMap mugF) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hp : (if m then compiledMono Ar st b (sccSet st.long.code b) else compiledNary Ar st b (sccSet st.long.code b)) =
      some p) :
    AgreeE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (cuRest (cacheNoun p.2)) := by
  cases m
  · simp only [Bool.false_eq_true, if_false] at hp
    unfold compiledNary at hp
    split at hp
    · cases hp
      exact h0
    · obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hp
      rw [hCA] at hr
      obtain ⟨inl, hcsi, hagree, -⟩ := gateRestAt_shared H
      obtain rfl := csc_cache_of_eq hcsi hr
      exact hagree
  · simp only [if_true] at hp
    unfold compiledMono at hp
    split at hp
    · cases hp
      exact h0
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
      rw [hUA] at hr
      obtain ⟨inl, hA, -⟩ := unaryCache_of_at hg hh hFL he hcole H hr
      exact agreeE_cache hA rfl rfl

/-- **A cache write keeps `PGood7`** when the new cache keeps the class of both caches,
`CacheGood` and `SccsIs`. -/
theorem good7_cache {st : PSt} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)} (hg : PGood7 Cls st)
    (hm : CacheIn Cls c) (hc : CacheGood st.long.code c)
    (hs : SccsIs st.long.code c.sccs ∧ SccsClosedM st.long.code c.sccs) :
    PGood7 Cls { st with cache := c } := by
  have g3 := hg.good6.good5.good4.good3
  have h3 : PGood3 Cls { st with cache := c } :=
    ⟨⟨⟨g3.good2.good.maps, g3.good2.good.jets, hm⟩, g3.good2.closed, hc⟩, g3.vars⟩
  exact ⟨⟨⟨good4_long hg.good6.good5.good4 h3 rfl, hg.good6.good5.invB, hs.1, hs.2, hg.good6.good5.cole⟩,
      hg.good6.coleDom⟩,
    hg.backSets, hg.pendSets, hg.regsOK⟩

/-- **The interpreter's `%dire` at a reached state**: at a key `b` of a reached `PGood7` state with
`jets-hot = ~`, on a bell `+validate-bell` keeps, at both flags, the pill's `+poke` is the
model's (`pokeN_dire`: `SccLink` is `sccLink_of .. sccImage`, `CmpLinkAt` is `cmpLinkAt_key`,
`+optimize` on the callee's straight is `optLinkOn_optimizeP` on the class), and the state it
returns is `PGood7` with the same `long` and `jets-hot = ~`.  Leaves: K's record `GateRest8All`,
P's `FlagsLoob`, D's `UnaryKeeps`, K's `UnaryRestKeys6` and `DireLeaves`, the record and the last
three asked at a class `W` of pairs that holds the state after `+scc-of b` at `b` (`hw`; track
I24: until then the class was `UnaryRun Ar` and the state reached, which is the instance
`hw := fun q hq => ⟨st, q, Or.inl hr, hq, rfl⟩`: N7, 2026-12-04.  A class that also holds a fact
of the reached state, as `InlEnt` in `reachInl_of`, asks the record at fewer pairs). -/
theorem direPokeAt {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {W : PSt → Bell → Prop} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal W) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hWI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hU : UnaryKeeps Ar OptTotal W KeyScc) (hRK : UnaryRestKeys6 flagsOf OptTotal W fun _ c => SureBells c)
    (hX : DireLeaves Ar OptTotal W) {st : PSt} (hg : PGood7 OptTotal st)
    (hh : st.hot = A 0) {b : Bell}
    {e : VarEntry FinMap} (he : FinMap.get st.long.code b = some e) (hb : Bell.ofNoun? b.toNoun = some b)
    (m : Bool)
    (hw : ∀ q, Ar.sccOf b st.long st.cache.sccs = some q → W { st with cache := { st.cache with sccs := q.2 } } b) :
    pokeN (enc flagsOf st) (Ovum.dire b m).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) (enc flagsOf st) (Ovum.dire b m)).map (fun r => C r.1.toNoun r.2) ∧
    ∀ p c', pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = some (C p c') →
      ∃ st', PGood7 OptTotal st' ∧ st'.long = st.long ∧ st'.hot = A 0 ∧ enc flagsOf st' = c' ∧
        (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Compiler.InlEnt (Compiler.inlSt st.long.code) st'.cache.rest.1) := by
  have h1 := pokeN_dire flagsOf Ar st b m hb (sccLink_of flagsOf hR.sccOf sccImage)
    (fun q hq => by
      obtain ⟨hq1, hm⟩ := dire_mid hR.sccOf hg.good6 he hq
      rw [hq1]
      exact cmpLinkAt_key hR hGR hFL (hw q hq) hm hh he m)
    (fun q p hq hp => by
      obtain ⟨hq1, hm⟩ := dire_mid hR.sccOf hg.good6 he hq
      rw [hq1] at hp
      exact optLinkOn_optimizeP hR.optimize _
        (cmp_good hR.compileScc hR.compileUnary hGR hFL hWI hU hRK hX (hw q hq) hm hh he m hp).1)
  refine ⟨h1, fun p c' hp => ?_⟩
  rw [h1, liftPoke_enc_fl] at hp
  simp only [pokeS, compileStep] at hp
  cases hq : Ar.sccOf b st.long st.cache.sccs with
  | none => simp [hq] at hp
  | some q =>
    obtain ⟨hq1, hm⟩ := dire_mid hR.sccOf hg.good6 he hq
    cases hc : (if m then compiledMono Ar { st with cache := { st.cache with sccs := q.2 } } b q.1
        else compiledNary Ar { st with cache := { st.cache with sccs := q.2 } } b q.1) with
    | none => simp [hq, hc] at hp
    | some pc =>
      simp only [hq, hc, Option.bind_some, Option.map_some, Option.some.injEq, Noun.cell.injEq] at hp
      rw [hq1] at hc
      obtain ⟨-, h2, h3, h4, h5, h6⟩ :=
        cmp_good hR.compileScc hR.compileUnary hGR hFL hWI hU hRK hX (hw q hq) hm hh he m hc
      exact ⟨_, good7_cache ⟨hm, hg.backSets, hg.pendSets, hg.regsOK⟩ h2 h3 ⟨h4, h5⟩, rfl, hh, hp.2, h6⟩

/-! ## A `%dire` off the keys -/

/-- **At a bell that is no key of `code` the caches miss**: `mono`, `nary` (the clauses
`monoKeys`, `naryKeys`), `sccs` (an entry is its bell's SCC, which holds keys only, and holds its
bell) and `inl` (`inlKeys`). -/
theorem noKey_miss {st : PSt} {b : Bell} (hc : CacheGood st.long.code st.cache)
    (hs : SccsIs st.long.code st.cache.sccs) (hb : FinMap.get st.long.code b = none) :
    FinMap.get st.cache.mono b = none ∧ FinMap.get st.cache.nary b = none ∧
      FinMap.get st.cache.sccs b = none ∧ getF mugF b.toNoun st.cache.rest.1 = some (A 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases e : FinMap.get st.cache.mono b with
    | none => rfl
    | some s =>
      obtain ⟨e', he'⟩ := hc.monoKeys b s e
      rw [hb] at he'; cases he'
  · cases e : FinMap.get st.cache.nary b with
    | none => rfl
    | some s =>
      obtain ⟨e', he'⟩ := hc.naryKeys b s e
      rw [hb] at he'; cases he'
  · cases e : FinMap.get st.cache.sccs b with
    | none => rfl
    | some S =>
      have h1 : FinMap.get S b = some () := (hc.sccs b S e).1
      rw [hs b S e] at h1
      obtain ⟨⟨e', he'⟩, -⟩ := sccSet_get.1 h1
      rw [hb] at he'; cases he'
  · refine getF_none hc.inlMap fun v hv => ?_
    obtain ⟨b', e', nm, h1, h2, -⟩ := hc.inlKeys _ v hv
    have hbb : b = b' := TKey.enc_inj _ _ h1
    subst hbb
    rw [hb] at h2; cases h2

/-- A bell with no kid in `sub` reaches itself only. -/
theorem scoReach_noKids {CA SC a x : Noun} (h : ScoReach CA SC a x) (hn : ∀ y, ¬ ScoKids CA SC a y) : x = a := by
  induction h with
  | refl => rfl
  | step hk _ _ => exact absurd hk (hn _)

/-- **`+scc-of` at a bell that is no key of `code`** (and has no `sccs` entry) returns the set
`[b ~ ~]`: `calls` has no entry for it, so `sub` holds the bell alone. -/
theorem sccOfP_noKey {b : Bell} {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hb : FinMap.get L.code b = none)
    (hsc : sc.get b = none) (h : sccOfP b L sc = some q) : FinMap.setNoun q.1 = setOne b.toNoun := by
  obtain ⟨h1, h2⟩ := sccOfP_miss hsc h
  have hreach : ∀ x, ScoReach (callsNoun L) (sccsNoun sc) b.toNoun x → x = b.toNoun := by
    intro x hx
    refine scoReach_noKids hx fun y hk => ?_
    obtain ⟨⟨v, hv, -⟩, -⟩ := hk
    obtain ⟨k, v0, hk0, hkb, -⟩ := (FinMap.get_toNoun _ L.code _ _).1 hv
    have hbk : b = k := TKey.enc_inj _ _ hkb
    subst hbk
    have hk1 : FinMap.get L.code b = some v0 := hk0
    rw [hb] at hk1; cases hk1
  rcases (h2 b q.1).1 h1 with ⟨ho, -⟩ | ⟨-, hS⟩
  · rw [hsc] at ho; cases ho
  · refine isSet_ext (FinMap.isSet_setNoun _) (isSet_setOne _) fun k => ?_
    constructor
    · intro hk
      obtain ⟨c, hc, rfl⟩ := (FinMap.has_setNoun q.1 k).1 hk
      have hcb := hreach _ ((hS c).1 hc).1
      rw [show TKey.enc c = c.toNoun from rfl, hcb]
      exact has_node.2 (Or.inl rfl)
    · intro hk
      rcases has_node.1 hk with rfl | h | h
      · exact (has_setNoun_enc q.1 b).2 ((hS b).2 ⟨ScoReach.refl _, ScoReach.refl _⟩)
      · exact absurd h not_has_atom
      · exact absurd h not_has_atom

/-- **The gate `+compile-scc` crashes on the set `+scc-of` returns at a bell that is no key**
(`cscG_one_nokey`): `nary.cache`, `calls`, `inl.cache` and `code` all miss the bell. -/
theorem cscG_noKey {st : PSt} {b : Bell} {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hc : CacheGood st.long.code st.cache) (hs : SccsIs st.long.code st.cache.sccs)
    (hb : FinMap.get st.long.code b = none) (hq : sccOfP b st.long st.cache.sccs = some q) :
    cscG (cscSam (FinMap.setNoun q.1) (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long)) st.hot
      (cacheNoun { st.cache with sccs := q.2 })) = none := by
  obtain ⟨-, hn, hsc, hinl⟩ := noKey_miss hc hs hb
  rw [sccOfP_noKey hb hsc hq]
  have hnary : getF mugF b.toNoun (st.cache.nary.toNoun Straight.toNoun) = some (A 0) := by
    have h := FinMap.getF_toNoun Straight.toNoun st.cache.nary b
    rw [hn] at h; exact h
  have hcalls : getF mugF b.toNoun (callsNoun st.long) = some (A 0) := by
    have h := FinMap.getF_toNoun (fun e : VarEntry FinMap => FinMap.setNoun e.calls) st.long.code b
    rw [hb] at h; exact h
  have hgot : getF mugF b.toNoun (codeNoun flagsOf st.long.code) = some (A 0) := by
    have h := codeNoun_getF flagsOf st.long.code b
    rw [hb] at h; exact h
  exact cscG_one_nokey b.toNoun (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
    (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun) (q.2.toNoun FinMap.setNoun)
    st.cache.rest.1 st.cache.rest.2 hnary (Or.inl hcalls) hinl hgot

/-- **The callee of the `%dire` branch at a bell that is no key of `code`**, at both flags: the
model's is `none` (`compileUnaryP_key`; `compileSccP` on a gate that crashes), and the pill's is
linked to it (both images hold of gates that crash). -/
theorem cmp_noKey {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) {st : PSt} {b : Bell}
    (hc : CacheGood st.long.code st.cache) (hs : SccsIs st.long.code st.cache.sccs)
    (hb : FinMap.get st.long.code b = none) {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : Ar.sccOf b st.long st.cache.sccs = some q) (m : Bool) :
    (if m then compiledMono Ar { st with cache := { st.cache with sccs := q.2 } } b q.1
      else compiledNary Ar { st with cache := { st.cache with sccs := q.2 } } b q.1) = none ∧
    CmpLinkAt flagsOf Ar m { st with cache := { st.cache with sccs := q.2 } } b q.1 := by
  obtain ⟨hm, hn, -, -⟩ := noKey_miss hc hs hb
  rw [hR.sccOf] at hq
  cases m
  · have hG := cscG_noKey hc hs hb hq
    have hN : NaryImageAt flagsOf { st with cache := { st.cache with sccs := q.2 } } q.1 :=
      fun out ho => absurd (hG.symm.trans ho) (by simp)
    refine ⟨?_, naryLinkAt_of flagsOf Ar hR.compileScc _ b q.1 hN⟩
    simp only [Bool.false_eq_true, if_false]
    cases hx : compiledNary Ar { st with cache := { st.cache with sccs := q.2 } } b q.1 with
    | none => rfl
    | some p =>
      exfalso
      unfold compiledNary at hx
      split at hx
      · rename_i s hs'
        have h1 : FinMap.get st.cache.nary b = some s := hs'
        rw [hn] at h1; cases h1
      · obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 hx
        rw [hR.compileScc] at hr
        unfold compileSccP at hr
        split at hr
        · rename_i hex
          obtain ⟨r0, hr0⟩ := hex
          exact absurd (hG.symm.trans hr0) (by simp)
        · cases hr
  · have hg0 : getF mugF b.toNoun (codeNoun flagsOf st.long.code) = some (A 0) := by
      have h := codeNoun_getF flagsOf st.long.code b
      rw [hb] at h; exact h
    have hU : UnaryImageAt flagsOf { st with cache := { st.cache with sccs := q.2 } } b q.1 :=
      fun out ho => absurd ((cu_gate_miss b.toNoun (FinMap.setNoun q.1) _ (C st.jets (callsNoun st.long)) st.hot
        (cacheNoun { st.cache with sccs := q.2 }) hg0).symm.trans ho) (by simp)
    refine ⟨?_, (cmpLinkAt_true flagsOf Ar _ b _).2
      (monoLinkAt_of flagsOf Ar hR.compileUnary _ b _ hU (monoMissAt_of flagsOf _ b _))⟩
    simp only [if_true]
    cases hx : compiledMono Ar { st with cache := { st.cache with sccs := q.2 } } b q.1 with
    | none => rfl
    | some p =>
      exfalso
      unfold compiledMono at hx
      split at hx
      · rename_i s hs'
        have h1 : FinMap.get st.cache.mono b = some s := hs'
        rw [hm] at h1; cases h1
      · obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 hx
        rw [hR.compileUnary] at hr
        obtain ⟨e, he⟩ := compileUnaryP_key flagsOf b q.1 _ _ _ _ r hr
        have he' : FinMap.get st.long.code b = some e := he
        rw [hb] at he'; cases he'

/-- **The model's `%dire` crashes at a bell that is no key of `code`.** -/
theorem pokeS_dire_noKey {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) {st : PSt} {b : Bell}
    (hc : CacheGood st.long.code st.cache) (hs : SccsIs st.long.code st.cache.sccs)
    (hb : FinMap.get st.long.code b = none) (m : Bool) : pokeS Ar st (Ovum.dire b m) = none := by
  cases hq : Ar.sccOf b st.long st.cache.sccs with
  | none => simp [pokeS, compileStep, hq]
  | some q =>
    have h1 := (cmp_noKey hR hc hs hb hq m).1
    simp [pokeS, compileStep, hq, h1]

/-- **The pill's `%dire` crashes at a bell `+validate-bell` keeps that is no key of `code`**
(`pokeN_dire` with the links of `cmp_noKey`). -/
theorem pokeN_dire_noKey {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) {st : PSt} {b : Bell}
    (hc : CacheGood st.long.code st.cache) (hs : SccsIs st.long.code st.cache.sccs)
    (hb : FinMap.get st.long.code b = none) (hv : Bell.ofNoun? b.toNoun = some b) (m : Bool) :
    pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = none := by
  rw [pokeN_dire flagsOf Ar st b m hv (sccLink_of flagsOf hR.sccOf sccImage)
    (fun q hq => (cmp_noKey hR hc hs hb hq m).2)
    (fun q p hq hp => by rw [(cmp_noKey hR hc hs hb hq m).1] at hp; cases hp),
    liftPoke_enc_fl, pokeS_dire_noKey hR hc hs hb m]
  rfl

/-- **A `%dire` that returns is at a valid key of `code`** (was the leaf `DireOnKeys`), in the
pill and in the model, at a reached `PGood9` state (whose keys are valid, `PGood9.keys`): the
bell is a key of the code table, and `+validate-bell` keeps it.  So the bells the interpreter pokes where its
poke returns (the callees of the code it runs, the bell of a `%meaf` frame it renders, which is
ANY noun, `Reach.mook`) are valid keys, and `direPokeAt` is all that is asked of a `%dire`.
Checked on the real compiler, `tools/hoon/direoff.hoon`: after each of 31 pokes (`%full`,
`%fast`, `%dire` at keys) every key of `code` is kept by `+validate-bell`, every key of
`mono.cache` and `nary.cache` is a key of `code`, and all 926 `%dire` pokes at bells that are
not keys (both flags) crash. -/
theorem direOnKeys {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) {st : PSt}
    (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st) (b : Bell) (m : Bool)
    (h : pokeN (enc flagsOf st) (Ovum.dire b m).toNoun ≠ none ∨ pokeS Ar st (Ovum.dire b m) ≠ none) :
    (∃ e, FinMap.get st.long.code b = some e) ∧ Bell.ofNoun? b.toNoun = some b := by
  have g2 := hg.good8.good7.good6.good5.good4.good3.good2
  have hs := hg.good8.good7.good6.good5.sccsIs
  cases hb : FinMap.get st.long.code b with
  | some e => exact ⟨⟨e, rfl⟩, hg.keys b e hb⟩
  | none =>
    exfalso
    rcases h with h | h
    · have hci : CorIn (enc flagsOf st) :=
        corIn_of_tail Assembly.corIn_cor (by simp only [cor_enc flagsOf, enc_slot15]) hr
      cases e : Bell.ofNoun? b.toNoun with
      | none => exact h (pokeDireBad hci b.toNoun m e)
      | some bb =>
        have hbb : bb = b := TKey.enc_inj _ _ (bell_ofNoun_toNoun e)
        subst hbb
        exact h (pokeN_dire_noKey hR g2.cache hs hb e m)
    · exact h (pokeS_dire_noKey hR g2.cache hs hb m)

/-- **What the interpreter's `%dire` and the reach of `PGood9` ask**: the hypotheses of
`direPokeAt` that K's gate leaves (`GateRest8All`, `FlagsLoob`) do not hold already.  Each is
asked where the assembly uses it (P12, 2026-12-01): at the `UnaryRun` states (a reached state,
or the state of a `%full` after `+ska-poke` from one, after `+scc-of`).  THEOREMS since P12:
`cacheKeeps : UnaryCacheKeeps6` and `sccsIs : UnarySccsIs6` (`unaryCacheKeeps_of_gate8`,
`unarySccsIs_of_gate8`, from K's record), `keysValid : SkaKeysValid` (`skaKeysValid`,
`Compiler/PokeLinkHot.lean`: `KeysValid` is a clause of `PGood9`). -/
structure DireParts (Ar : ArmsP) : Prop where
  /-- D: `+compile-unary` gives a straight of the class and keeps the class of both caches.
  Asked at a key of the code table and its SCC (`KeyScc`; N10, 2026-12-04: until then at every
  set `sc`, where no poke runs the gate), as `restKeys` below. -/
  unaryKeeps : UnaryKeeps Ar OptTotal (UnaryRun Ar) KeyScc
  /-- K: the keys of `sure.cache` in the cache `+compile-unary` returns at a key are bells
  (`SureBells`).  Track D1 (2026-12-05): until then `RestKeys`; its clause on `inl.cache` is a theorem
  (`Compiler.inlKeys_of_rest` in `unaryCacheKeeps_of_gate8`). -/
  restKeys : UnaryRestKeys6 flagsOf OptTotal (UnaryRun Ar) fun _ c => SureBells c
  /-- D, K: the miss of `+compile-scc` at a key's SCC: the class of its straights, the keys of
  `sure.cache` in the cache it returns (`SureBells`). -/
  leaves : DireLeaves Ar OptTotal (UnaryRun Ar)

/-- **The record at a smaller class** (track I24): each field of `DireParts` is asked where its
class holds, so it holds at any class of `UnaryRun` pairs. -/
theorem DireParts.at {Ar : ArmsP} (h : DireParts Ar) {W : PSt → Bell → Prop} (hWU : ∀ st b, W st b → UnaryRun Ar st b) :
    UnaryKeeps Ar OptTotal W KeyScc ∧ UnaryRestKeys6 flagsOf OptTotal W (fun _ c => SureBells c) ∧
      DireLeaves Ar OptTotal W :=
  ⟨fun st b sc r hw => h.unaryKeeps st b sc r (hWU st b hw), fun st b e r hw => h.restKeys st b e r (hWU st b hw),
    ⟨fun st b e r hw => h.leaves.naryCls st b e r (hWU st b hw),
      fun st b e r hw => h.leaves.naryKeys st b e r (hWU st b hw)⟩⟩

/-- **A `%dire` at a reached `PGood9` state, at any bell**: the pill's poke is the model's, and
it keeps `PGood9` and `long`.  At a valid key this is `direPokeAt`; elsewhere both crash
(`direOnKeys`).  Track I24: the gate record is asked at a class `W` of `UnaryRun` pairs (`hWU`) that
holds the pair this poke opens (`hw`); `W := UnaryRun Ar` is the form until then. -/
theorem direStep9 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {W : PSt → Bell → Prop} (hR : Route14 Ar env jet fold frozen bf)
    (hWU : ∀ st b, W st b → UnaryRun Ar st b)
    (hWI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hGR : GateRest8All flagsOf OptTotal W) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) {st : PSt} (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st)
    (b : Bell) (m : Bool)
    (hw : ∀ q, Ar.sccOf b st.long st.cache.sccs = some q → W { st with cache := { st.cache with sccs := q.2 } } b) :
    pokeN (enc flagsOf st) (Ovum.dire b m).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) (enc flagsOf st) (Ovum.dire b m)).map (fun r => C r.1.toNoun r.2) ∧
    ∀ p c', pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = some (C p c') →
      ∃ st', PGood9 OptTotal st' ∧ st'.long = st.long ∧ enc flagsOf st' = c' ∧
        (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Compiler.InlEnt (Compiler.inlSt st.long.code) st'.cache.rest.1) := by
  by_cases hk : (∃ e, FinMap.get st.long.code b = some e) ∧ Bell.ofNoun? b.toNoun = some b
  · obtain ⟨⟨e, he⟩, hb⟩ := hk
    obtain ⟨hU, hRK, hX⟩ := hD.at hWU
    have H := direPokeAt hR hGR hFL hWI hU hRK hX hg.good8.good7 hg.hot he hb m hw
    refine ⟨H.1, fun p c' hp => ?_⟩
    obtain ⟨st', h1, h2, h3, h4, h5⟩ := H.2 p c' hp
    exact ⟨st', ⟨⟨h1, fun lib => h2 ▸ hg.good8.invK lib⟩, h3, h2 ▸ hg.keys, h2 ▸ hg.cells⟩, h2, h4, h5⟩
  · have hp : pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = none :=
      Classical.byContradiction fun h => hk (direOnKeys hR hr hg b m (Or.inl h))
    have hm : pokeS Ar st (Ovum.dire b m) = none :=
      Classical.byContradiction fun h => hk (direOnKeys hR hr hg b m (Or.inr h))
    refine ⟨?_, fun p c' h => by rw [hp] at h; cases h⟩
    rw [hp, liftPoke_enc_fl, hm]
    rfl

/-- **Leaf (P): the baking half of `+ska-poke` at a reached state** (what is left of "the pill's
`%full` is the model's", `PokeParts17.full` until P12, 2026-12-01): at a reached `PGood9` state,
the pill's `+ska-poke` after the callgraph (`spRest`: `+bake-graph`, `new-code`, the SCC loop,
`+ska-cole-update`) returns exactly when the model's `+ska-poke` does, with its root bell, its
registrations and its new `long-ska` (`SpRestAt`, `Compiler/PokeLinkSka.lean`).  The analysis
half is proved (`skaLinkAt_of`).  From P's finer links by `spRestAt_of_leaves`
(`Compiler/PokeLinkGlue.lean`): `BakeLinkAt` (the pill's `+bake-graph` is `bakeGraph`; a THEOREM since
track P, `bakeLinkAt_reach`, `Glue/BakeLeaf.lean`: this text said OPEN until track K60) and
`TailEndAt` (the jets tail; `SrEndAt` with `AnaRegsGood`, `Compiler/PokeLinkTailEnd.lean`).
`env` is the route's (its four fields are the four equations). -/
def SpRestReach (Ar : ArmsP) : Prop :=
  ∀ (env : Env Noun) (st : PSt) s f₁ f₂ r1 r2 r3 r4 jRest key, env.he = heSock → env.threshold = 32 →
    env.softSpot = softSpotF → env.registerFast = registerFastP → PokeReach (enc flagsOf st) → PGood9 OptTotal st →
    st.jets = C r1 (C r2 (C r3 (C r4 jRest))) → keyRaw (enc flagsOf st) = some key →
    SpRestAt flagsOf Ar env st s (C f₁ f₂) r1 r2 r3 r4 jRest key

/-- **Leaf (P): the two open links of the baking half, at the reached states, on the route's
parameters** (P13, 2026-12-01; the hypothesis `PokeParts17.spRest` asks this, `SpRestReach` is
the theorem `spRestReach_of_leaves`).  At a reached `PGood9` state, for the analysis' graph `gr`
and result `r`, and `E := spE jet fold frozen st root r` (`SpLeavesAt8`):

* `BakeLinkAt`: the pill's call of `+bake-graph` (the gates `dat`, `jetted` slammed inside it)
  returns the noun of `bakeGraph E (bf E)` (an equation of options: the pill's worklist ends
  exactly when the model's does within the fuel `bf E`).  A THEOREM since track P, from the link
  of the gate `jetted` (`bakeLinkAt_reach`, `spLeavesReach_of_jet`, `Glue/BakeLeaf.lean`; this
  text said OPEN until track K60): the Nock of the worklist (`s8/bake-graph/$/^2` and its gates),
  of `+pick` (`s8/bake-graph/$/^0`), of `+know` (`s8/know`) and of the final pass;
* `SrEndAt` (where the poke's regs are `RegsOK` with `new` a list of `[p s *]`): `srEnd`
  (`+flop` and `+ska-cole-update` on the keys of `new-code`) gives the model's jets `jetsOfP`
  and registrations `newOfP`.

`regs` (`AnaRegsGood env`, a fact of the MODEL of the analysis alone): the analysis keeps the
regs' maps and `new` a list of `[p s *]`; with it `SrEndAt` is `TailEndAt`
(`spLeavesAt7_of_8At`). -/
structure SpLeavesReach (env : Env Noun) (jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool)
    (fold frozen : Bool) (bf : BEnv FinMap → Nat) : Prop where
  leaves : ∀ (st : PSt) s f₁ f₂ r1 r2 r3 r4 jRest key, PokeReach (enc flagsOf st) → PGood9 OptTotal st →
    st.jets = C r1 (C r2 (C r3 (C r4 jRest))) → keyRaw (enc flagsOf st) = some key →
    SpLeavesAt8 env jet fold frozen bf jetsOfP newOfP st s (C f₁ f₂) r1 r2 r3 r4 jRest key
  regs : AnaRegsGood env

/-- **`SpRestReach` from the two links at the reached states** (`spRestAt_of_leaves` on
`spLeavesAt7_of_8At`; the `env` of `SpRestReach` is the route's: an `Env` is its four fields). -/
theorem spRestReach_of_leaves {Ar : ArmsP} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hL : SpLeavesReach env jet fold frozen bf) : SpRestReach Ar := by
  intro env' st s f₁ f₂ r1 r2 r3 r4 jRest key h1 h2 h3 h4 hr hg hj hk
  have ee : env' = env := by
    obtain ⟨a1, a2, a3, a4⟩ := env'
    obtain ⟨b1, b2, b3, b4⟩ := env
    have e1 := hR.he; have e2 := hR.threshold; have e3 := hR.softSpot; have e4 := hR.registerFast
    simp only at h1 h2 h3 h4 e1 e2 e3 e4
    subst h1 h2 h3 h4 e1 e2 e3 e4
    rfl
  subst ee
  have g7 := hg.good8.good7
  have H := spLeavesAt7_of_8At hL.regs st s f₁ f₂ r1 r2 r3 r4 jRest key g7 hj
    (hL.leaves st s f₁ f₂ r1 r2 r3 r4 jRest key hr hg hj hk)
  exact spRestAt_of_leaves Ar OptTotal env' hR.skaPoke (fuelOK_anaFuel env' regOfP) regOfP_shape st g7.good6 s f₁ f₂
    r1 r2 r3 r4 jRest key hj fun n gr r hcg hsp =>
      ⟨(H n gr r hcg hsp).1,
        (H n gr r hcg hsp).2 (hL.regs _ _ _ _ r (regsOK_start g7 hj) ⟨r1, r2, r3, r4, A 0, rfl, A 0, rfl⟩ hsp).1⟩

/-- **The pill's `%full` is the model's at a reached `PGood9` state** (was the leaf
`PokeParts17.full`, K): K's `pokeModel_fullGood6K` with its two links at the state: the baking
half is the leaf `SpRestReach`, and `+compiled-mono` at the mid state is `cmpLinkAt_key` (K's
record `GateRest8All` at the `UnaryRun` pairs; the mid state is `PGood6` with `jets-hot = ~`,
`good6_mid`, and `UnaryRun` at the root).  `+scc-of`,
`+jet-root` and `+optimize` are the route's (`sccLink_of`, `jetRootLinkG_of`,
`optLinkOn_optimizeP` on D's `UnaryKeeps` at the mid state, a `UnaryRun` state).  Track I24: the
record and `UnaryKeeps` are asked at a class `W` that holds the mid state after `+scc-of`, at the
root (`hw`; at `W := UnaryRun Ar` it is `⟨midSt st r, q, Or.inr ⟨st, s, f, r, hr, e1, rfl, rfl⟩, e3, rfl⟩`). -/
theorem fullPokeAt {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {W : PSt → Bell → Prop} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal W) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hU : UnaryKeeps Ar OptTotal W KeyScc) (hS : SpRestReach Ar)
    {st : PSt} (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st) (s f : Noun)
    (hw : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      W { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1) :
    pokeN (enc flagsOf st) (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) (enc flagsOf st) (Ovum.full s f)).map fun r => C r.1.toNoun r.2 := by
  have hK := skaKeeps_of_armP Ar hR.skaPoke jetsOfGood_P
  have h6 := hg.good8.good7.good6
  refine pokeModel_fullGood6K flagsOf Ar OptTotal env hR.he hR.threshold hR.softSpot hR.registerFast hR.skaPoke
    hR.sccOf hR.jetRoot (sccLink_of flagsOf hR.sccOf sccImage) (optLinkOn_optimizeP hR.optimize) hK hU
    (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
    (fun s a L j h => by
      rw [hR.skaPoke]; exact anaArmP_atom env jet fold frozen _ bf regOfP jetsOfP newOfP s a L j h)
    st h6 s f
    (fun f₁ f₂ r1 r2 r3 r4 jRest key _ hj hk =>
      hS env st s f₁ f₂ r1 r2 r3 r4 jRest key hR.he hR.threshold hR.softSpot hR.registerFast hr hg hj hk)
    (fun r q eb e1 e3 heb => ?_) hw
  have hm := good6_mid hR.skaPoke hK (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
    st s f h6 r e1 q e3
  exact (cmpLinkAt_true flagsOf Ar _ r.1 _).1
    (cmpLinkAt_key hR hGR hFL (hw r q e1 e3) hm hg.hot heb true)

/-- **`%full` keeps `PGood9`** (was the leaf `PokeParts17.fullKeeps`): the pill's `%full` is the
model's (`fullPokeAt`), and the model's keeps `PGood9` (`good9_full_step`,
with `skaKeysValid` for the clauses `keys` and `cells`, on K's `good6_full_stepK` at the mid
state, which is a `UnaryRun` state with `jets-hot = ~`: `UnaryCacheKeeps6` and `UnarySccsIs6`
there are `unaryCacheKeeps_of_gate8` and `unarySccsIs_of_gate8`).  Track I24: at a class `W` of
`UnaryRun` pairs (`hWU`) that holds the mid state after `+scc-of`, at the root (`hw`). -/
theorem fullStep9 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {W : PSt → Bell → Prop} (hR : Route14 Ar env jet fold frozen bf)
    (hWU : ∀ st b, W st b → UnaryRun Ar st b)
    (hWI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hGR : GateRest8All flagsOf OptTotal W) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar)
    {st : PSt} (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st)
    (s f p c' : Noun) (hp : pokeN (enc flagsOf st) (Ovum.full s f).toNoun = some (C p c'))
    (hw : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      W { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1) :
    ∃ st', PGood9 OptTotal st' ∧ enc flagsOf st' = c' ∧
      (Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Compiler.InlEnt (Compiler.inlSt st'.long.code) st'.cache.rest.1) := by
  obtain ⟨hU, hRK, -⟩ := hD.at hWU
  rw [fullPokeAt hR hGR hFL hU hS hr hg s f hw, liftPoke_enc_fl] at hp
  cases e : pokeS Ar st (Ovum.full s f) with
  | none => rw [e] at hp; cases hp
  | some q =>
    rw [e] at hp
    simp only [Option.map_some, Option.some.injEq, Noun.cell.injEq] at hp
    have hK := skaKeeps_of_armP Ar hR.skaPoke jetsOfGood_P
    have h6 := good6_full_stepK (W := fun st b => W st b ∧ st.hot = A 0) hR.skaPoke hR.sccOf hK
      (fun st b sc r hw => hU st b sc r hw.1) (sccOfKeeps_of hR.sccOf)
      (unaryCacheKeeps_of_gate8 hR.compileUnary hGR hFL hWI hRK)
      (sccOfIsK_of hR.sccOf) (unarySccsIs_of_gate8 hR.compileUnary hGR hFL)
      tarjanExists jetsOfCole6_P st s f q.1 q.2 hg.good8.good7.good6 e
      (fun r q e1 e3 => ⟨hw r q e1 e3, hg.hot⟩)
    exact ⟨q.2, good9_full_step hR.skaPoke jetsOfSets_P st s f q.1 q.2 hg e h6, hp.2,
      inl_full_stepK (W := fun st b => W st b ∧ st.hot = A 0) hR.skaPoke hR.sccOf hK
        (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
        (fun st b e r hw hg he hr hI => unaryInl_of_gate8 hGR hFL hw.1 hg hw.2 he (hR.compileUnary ▸ hr) hI)
        st s f q.1 q.2 hg.good8.good7.good6 e
        (fun r q e1 e3 => ⟨hw r q e1 e3, hg.hot⟩)⟩

/-- **THE REACH WITH A CLAUSE `Q` OF THE STATE** (track K59: the induction of `reachInl_of`, N4 and
I24, over one more clause; `reachInl_of` is its instance at the empty clause).  Every reached core
is the core of a `PGood9` state whose `inl.cache` holds only the model's nomms and which has `Q`.
`PGood9` and `InlEnt` as before: the start (`good9_empty`; no entry), `%full` by `fullStep9`, `%fast`
by `fastStep9`, `%dire` by `direStep9`; no other poke is a step of `PokeReach`.  The gate record is
asked ONLY at the `UnaryRun` pairs whose state has `InlEnt` AND `Q` (`hGR`): the pair a poke opens
from a reached state is such a pair by the induction hypothesis, a `%dire` opens the state itself
with a new `sccs.cache` (`hsc`), a `%full` the mid state, whose cache is the state's and whose table
grew (`inlEnt_mid`, `hmid`).  THE KEEPERS OF `Q` ARE HYPOTHESES ON THE MODEL'S STEP: the pill's poke
is the model's (`fullPokeAt`, `direStep9`, `pokeN_fast_good` with `liftPoke_enc_fl`), and `enc_inj`
makes the state of `fullStep9` / `direStep9` / `fastStep9` the model's: `h0` (the start state), `hfull` and
`hdire` (`pokeS` at a reached `PGood9` state with `InlEnt` and `Q`), `hfast` (the state `%fast`
returns: new jets, the cache kept or emptied, `fastCacheP`).  No clause is added to `PGood9`: `Q`
rides the induction beside it. -/
theorem reachClause_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) {Q : PSt → Prop}
    (hGR : GateRest8All flagsOf OptTotal fun st b =>
      UnaryRun Ar st b ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ Q st)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar)
    (h0 : Q emptySt)
    (hsc : ∀ (st : PSt) sc, Q st → Q { st with cache := { st.cache with sccs := sc } })
    (hmid : ∀ (st : PSt) s f r, PokeReach (enc flagsOf st) → PGood9 OptTotal st →
      Ar.skaPoke s f st.long st.jets st.hot = some r → Q st → Q (midSt st r))
    (hfull : ∀ (st : PSt) s f q, PokeReach (enc flagsOf st) → PGood9 OptTotal st →
      Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Q st →
      pokeS Ar st (Ovum.full s f) = some q → Q q.2)
    (hdire : ∀ (st : PSt) b m q, PokeReach (enc flagsOf st) → PGood9 OptTotal st →
      Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → Q st →
      pokeS Ar st (Ovum.dire b m) = some q → Q q.2)
    (hfast : ∀ (st : PSt) j ca ca', Q st → Q { st with jets := j, cache := fastCacheP ca ca' st.cache }) :
    ∀ cr, PokeReach cr → ∃ st, (PGood9 OptTotal st ∧
      Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ Q st) ∧ enc flagsOf st = cr := by
  intro cr h
  induction h with
  | start =>
    exact ⟨emptySt, ⟨good9_empty OptTotal libP, fun k v hv => by simp [emptySt, getF] at hv, h0⟩,
      (cor_enc flagsOf).symm⟩
  | @poke c ovo p c' hc hp hh ih =>
    obtain ⟨st, ⟨hg, hI, hQ⟩, rfl⟩ := ih
    have hci : CorIn (enc flagsOf st) :=
      corIn_of_tail Assembly.corIn_cor (by simp only [cor_enc flagsOf, enc_slot15]) hc
    obtain ⟨ov, rfl⟩ := Assembly.pokeValid Assembly.ovumMold _ hci ovo _ hp
    rcases iss_cases hh with ⟨s, f, rfl⟩ | ⟨rs, q, rfl⟩ | ⟨b, m, rfl⟩
    · have hw : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)),
          Ar.skaPoke s f st.long st.jets st.hot = some r → Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
          UnaryRun Ar { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 ∧
            Compiler.InlEnt (Compiler.inlSt r.2.1.code) st.cache.rest.1 ∧
            Q { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } :=
        fun r q e1 e3 => ⟨⟨midSt st r, q, Or.inr ⟨st, s, f, r, hc, e1, rfl, rfl⟩, e3, rfl⟩,
          inlEnt_mid hR.skaPoke hg.good8.good7.good6 e1 hI, hsc (midSt st r) q.2 (hmid st s f r hc hg e1 hQ)⟩
      obtain ⟨st', h1, h2, h3⟩ := fullStep9 hR (fun _ _ h => h.1) (fun _ _ h => h.2.1) hGR hFL hD hS hc hg s f p c'
        hp hw
      refine ⟨st', ⟨h1, h3 hI, ?_⟩, h2⟩
      obtain ⟨hU, -, -⟩ := hD.at (W := fun st b => UnaryRun Ar st b ∧
        Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ Q st) (fun _ _ h => h.1)
      rw [fullPokeAt hR hGR hFL hU hS hc hg s f hw, liftPoke_enc_fl] at hp
      cases e : pokeS Ar st (Ovum.full s f) with
      | none => rw [e] at hp; cases hp
      | some q =>
        rw [e] at hp
        simp only [Option.map_some, Option.some.injEq, Noun.cell.injEq] at hp
        obtain rfl := enc_inj flagsOf _ _ (h2.trans hp.2.symm)
        exact hfull st s f q hc hg hI hQ e
    · obtain ⟨st', h1, h2, h3, h4, h5⟩ := fastStep9 flagsOf OptTotal st rs q p c' hg.good8.good7 hg.hot hp
      refine ⟨st', ⟨⟨⟨h1, fun lib => h2 ▸ hg.good8.invK lib⟩, h3, h2 ▸ hg.keys, h2 ▸ hg.cells⟩, h2 ▸ h5 _ hI, ?_⟩, h4⟩
      rw [pokeN_fast_good flagsOf hg.good8.good7 hg.hot] at hp
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 hp
      simp only [Noun.cell.injEq] at e
      obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain rfl := enc_inj flagsOf _ _ (h4.trans e.2.symm)
      exact hfast st j _ _ hQ
    · have hw : ∀ q, Ar.sccOf b st.long st.cache.sccs = some q →
          UnaryRun Ar { st with cache := { st.cache with sccs := q.2 } } b ∧
            Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧
            Q { st with cache := { st.cache with sccs := q.2 } } :=
        fun q hq => ⟨⟨st, q, Or.inl hc, hq, rfl⟩, hI, hsc st q.2 hQ⟩
      have H := direStep9 hR (fun _ _ h => h.1) (fun _ _ h => h.2.1) hGR hFL hD hc hg b m hw
      obtain ⟨st', h1, h2, h3, h5⟩ := H.2 p c' hp
      refine ⟨st', ⟨h1, h2 ▸ h5 hI, ?_⟩, h3⟩
      rw [H.1, liftPoke_enc_fl] at hp
      cases e : pokeS Ar st (Ovum.dire b m) with
      | none => rw [e] at hp; cases hp
      | some q =>
        rw [e] at hp
        simp only [Option.map_some, Option.some.injEq, Noun.cell.injEq] at hp
        obtain rfl := enc_inj flagsOf _ _ (h3.trans hp.2.symm)
        exact hdire st b m q hc hg hI hQ e

/-- **Every reached core is the core of a `PGood9` state whose `inl.cache` holds only the model's
nomms** (track K59: now the instance of `reachClause_of` at the empty clause; the text below is the
induction's; N4: the state clause `InlEnt (inlSt ..)`, N3's 3.1, with every keeper): the start
(`good9_empty`; no entry), `%full` by `fullStep9` (the table growth `inlSt_addsTo` and the gate's
own keeper `unaryInl_of_gate8`, in `inl_full_stepK`), `%fast` by P's theorem `fastStep9` (the cache
is kept or `inl.cache` emptied), `%dire` by `direStep9` (the gate's own keeper at both flags,
`cmp_good`).  All three keep `long` or grow it.  No other poke is a step of `PokeReach`.
Track I24: the gate record is asked ONLY at the `UnaryRun` pairs whose `inl.cache` already has the
clause (`UnaryRun Ar st b ∧ InlEnt ..`: until then at every `UnaryRun` pair, which made the clause
a leaf of the record it is the keeper of).  The pair a poke opens from a reached state is such a
pair by the induction hypothesis: a `%dire` opens the state itself with a new `sccs.cache`, a
`%full` the mid state, whose cache is the state's and whose table grew (`inlEnt_mid`).  So the
clause at every `UnaryRun` pair is a THEOREM from the record at those pairs (`inlEnt_of_run`). -/
theorem reachInl_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal fun st b =>
      UnaryRun Ar st b ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) :
    ∀ cr, PokeReach cr → ∃ st, (PGood9 OptTotal st ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1) ∧
      enc flagsOf st = cr := by
  intro cr h
  obtain ⟨st, ⟨hg, hI, -⟩, e⟩ := reachClause_of hR (Q := fun _ => True)
    (fun st b e COLE hw => hGR st b e COLE ⟨hw.1, hw.2.1⟩) hFL hD hS trivial (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) cr h
  exact ⟨st, ⟨hg, hI⟩, e⟩

/-- **THE STATE CLAUSE OF `inl.cache` AT EVERY `UnaryRun` PAIR** (track I24; the leaf `inl0` of
`Glue.GateLeaves` until then): every entry of the `inl.cache` of a state where a poke runs
`+compile-unary` is the model's nomm of its key.  A `UnaryRun` state is a reached state with a new
`sccs.cache` (`reachInl_of` and `enc_inj`), or the mid state of a `%full` from a reached state
(`inlEnt_mid`).  The gate record is asked at the pairs that have the clause only, so the record at
EVERY `UnaryRun` pair follows from the record at those (`Glue.gateRest8All_of_inl`). -/
theorem inlEnt_of_run {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal fun st b =>
      UnaryRun Ar st b ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) {st : PSt} {b : Bell} (h : UnaryRun Ar st b) :
    Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 := by
  obtain ⟨st1, q, h1, -, rfl⟩ := h
  rcases h1 with hr | ⟨st0, s, f, r, hr, e1, rfl, -⟩
  · obtain ⟨st', ⟨-, hI⟩, he⟩ := reachInl_of hR hGR hFL hD hS _ hr
    obtain rfl := enc_inj flagsOf _ _ he
    exact hI
  · obtain ⟨st', ⟨hg, hI⟩, he⟩ := reachInl_of hR hGR hFL hD hS _ hr
    obtain rfl := enc_inj flagsOf _ _ he
    exact inlEnt_mid hR.skaPoke hg.good8.good7.good6 e1 hI

/-- **The gate record at every `UnaryRun` pair from the record at the pairs whose `inl.cache` has
the state clause** (track I24): every `UnaryRun` pair is such a pair (`inlEnt_of_run`). -/
theorem gateRest8All_of_inl {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal fun st b =>
      UnaryRun Ar st b ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) : GateRest8All flagsOf OptTotal (UnaryRun Ar) :=
  fun st b e COLE hw => hGR st b e COLE ⟨hw, inlEnt_of_run hR hGR hFL hD hS hw⟩

/-- **Every reached core is the core of a `PGood9` state** (whose keys are valid, `PGood9.keys`):
`reachInl_of` without the clause of `inl.cache`. -/
theorem reach9_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal (UnaryRun Ar)) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) :
    ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr := fun cr h => by
  obtain ⟨st, ⟨hg, -⟩, he⟩ := reachInl_of hR (fun st b e COLE hw => hGR st b e COLE hw.1) hFL hD hS cr h
  exact ⟨st, hg, he⟩

/-- **The pill's `%full` is the model's on every `CorIn` core** (was the leaf `PokeParts17.full`):
`fullPokeAt` at the `PGood9` state of the core (`reach9_of`). -/
theorem pokeFull_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal (UnaryRun Ar)) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) :
    ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2 := by
  intro cr hc s f
  obtain ⟨st, hg, rfl⟩ := reach9_of hR hGR hFL hD hS cr hc.2.2
  exact fullPokeAt hR hGR hFL hD.unaryKeeps hS hc.2.2 hg s f
    (fun r q e1 e3 => ⟨midSt st r, q, Or.inr ⟨st, s, f, r, hc.2.2, e1, rfl, rfl⟩, e3, rfl⟩)

/-- **The interpreter's `%dire` is the model's on every `CorIn` core** (`PokeDire`, the `%dire`
case of `PokeOther13`), from `PGood9` at the reached cores. -/
theorem pokeDire_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal (UnaryRun Ar)) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) : PokeDire Ar := by
  intro cr hc b m
  obtain ⟨st, hg, rfl⟩ := reach9_of hR hGR hFL hD hS cr hc.2.2
  exact (direStep9 hR (fun _ _ h => h)
    (fun _ _ h => inlEnt_of_run hR (fun st b e COLE hw => hGR st b e COLE hw.1) hFL hD hS h) hGR hFL hD hc.2.2 hg b m (fun q hq => ⟨st, q, Or.inl hc.2.2, hq, rfl⟩)).1

/-- **The gap of the two class leaves `unaryKeeps` / `naryCls`, as ONE statement** (P13,
2026-12-01; owner H, beside `OptRing`): THE CLASS `OptTotal` DOES NOT READ THE RINGS.
PROVED (track O1, 2026-12-05): `optTotalRing_holds` below, with ONE MORE PREMISE in the statement,
`NoLti s'.blocks` (the pill link `opt_gate_alias` asks it of its input and `OptTotal` does not
carry it; every compiled form has it).  Not a hypothesis of anything yet.

What the tree proves of `+optimize` returning: `optTotal_of_inv` (`StInv`, `DInvR`, `ReadsIn` of
the blocks, H's `gateTotalN`), reached from the compile only for the RAW, RING-FREE forms: the
call-free `FragX` outright (`optTotal_finishLUX`, `optTotal_finishLFX`), and the classes of the
assembly as its leaves `ClassLeavesH.totalMono` / `totalNary` (`OptTotalMonoH` at
`finishLUCH env snd nm`, `OptTotalNary` at `finishLFC`).  What the compile is known to produce:
K's gate gives the key's straight as `finishLUCMR env nm` (hint-free) or `RingSameN` to
`finishLUCH env.noRing ..` between ring-uniform straights (hinted), `unaryOut_of_rest`; the
`nary` straights the gate adds are tied to the reference only by `SameO` (`UnaryCacheOKR`: of
the OPTIMIZED forms).  So between "total on the ring-free reference form" and "the straight in
the cache is in `OptTotal`" stand (a) this statement, and (b) the raw tie `CacheOKRaw`
(`Glue/PokeOnR.lean`) in place of `CacheOKR` for the `nary` entries a gate adds (`SameO` does
not carry totality: `optimizeP` is the identity where the pill crashes).

The proof: `Compiler.optTotal_ringSame` (`Compiler/OptRingLink.lean`), which is statement (M)
of the model (`Opt.optimizeF_ringSame`: every pass commutes with re-ringing; uniformity is read
by `+remove-useless-branching` only) with the pill link on the other straight.  `optTotal_ring`
is the full statement (R): the class, `RingSameN` of the two outputs of `optimizeP`, and
uniformity of both. -/
def OptTotalRing : Prop :=
  ∀ s s' : Straight (TreapMap mugF), RingUniform s → RingUniform s' → RingSameN s s' → NoLti s'.blocks →
    OptTotal s' → OptTotal s

-- `ringUniform_iff_mr` and `optTotal_ring` (statement (R)) stand in `Glue/OptRingUse.lean` since
-- track O3 (2026-12-05), in front of the uses of `OptRing` they replace.

/-- **`OptTotalRing` holds.** -/
theorem optTotalRing_holds : OptTotalRing := fun _ _ hu hu' hs hl ht => (optTotal_ring hu hu' hs hl ht).1

/-- The class is the same on both sides of a ring change (no `%lti` on either side: one side's
gives the other's, `noLti_ringSame`). -/
theorem optTotal_ring_iff {s s' : Straight (TreapMap mugF)} (hu : RingUniform s)
    (hu' : RingUniform s') (hs : RingSameN s s') (hl : NoLti s'.blocks) : OptTotal s ↔ OptTotal s' :=
  ⟨optTotalRing_holds s' s hu' hu (ringSameN_symm hs) (noLti_ringSame hs.1 hl),
    optTotalRing_holds s s' hu hu' hs hl⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#print axioms Glue.reachInl_of
-- I24 (2026-12-04): the reach at a class of `UnaryRun` pairs, the clause of `inl.cache` at every pair
#check @Formalization.SkaModel.Glue.DireParts.at
#check @Formalization.SkaModel.Glue.direPokeAt
#check @Formalization.SkaModel.Glue.direStep9
#check @Formalization.SkaModel.Glue.fullPokeAt
#check @Formalization.SkaModel.Glue.fullStep9
#check @Formalization.SkaModel.Glue.reachInl_of
#check @Formalization.SkaModel.Glue.inlEnt_of_run
#check @Formalization.SkaModel.Glue.gateRest8All_of_inl
#print axioms Formalization.SkaModel.Glue.inlEnt_of_run
#print axioms Formalization.SkaModel.Glue.gateRest8All_of_inl

-- N10 (2026-12-04): the statements changed with `UnaryKeeps` (the set `KeyScc`)
open Formalization SkaModel Glue Compiler in
#check @Compiler.UnaryKeeps
open Formalization SkaModel Glue Compiler in
#check @Compiler.KeyScc
open Formalization SkaModel Glue Compiler in
#check @Compiler.compiledMono_good
open Formalization SkaModel Glue Compiler in
#check @Compiler.good_full_step
open Formalization SkaModel Glue Compiler in
#check @Compiler.optInAt_of_good
open Formalization SkaModel Glue Compiler in
#check @Compiler.good3_full_stepK
open Formalization SkaModel Glue Compiler in
#check @Compiler.good6_full_stepK
open Formalization SkaModel Glue Compiler in
#check @Compiler.pokeModel_fullGood6K
open Formalization SkaModel Glue in
#check @Glue.cmp_good
open Formalization SkaModel Glue in
#check @Glue.direPokeAt
open Formalization SkaModel Glue in
#check @Glue.fullPokeAt
open Formalization SkaModel Glue in
#check @Glue.DireParts
open Formalization SkaModel Glue in
#print axioms Glue.direStep9
open Formalization SkaModel Glue in
#print axioms Glue.fullStep9
-- O1 (2026-12-05): `OptTotalRing` (restated with `NoLti`) proved, statement (R)
#check @Formalization.SkaModel.Glue.OptTotalRing
#check @Formalization.SkaModel.Glue.optTotal_ring
#check @Formalization.SkaModel.Glue.optTotalRing_holds
#check @Formalization.SkaModel.Glue.optTotal_ring_iff
#print axioms Formalization.SkaModel.Glue.optTotal_ring
#print axioms Formalization.SkaModel.Glue.optTotalRing_holds
-- D1 (2026-12-05): the key leaves ask `SureBells` only; the clause on `inl.cache` is derived
#check @Formalization.SkaModel.Glue.DireLeaves
#check @Formalization.SkaModel.Glue.naryMiss_of_gate
#check @Formalization.SkaModel.Glue.unaryCacheKeeps_of_gate8
#print axioms Formalization.SkaModel.Glue.naryMiss_of_gate
#print axioms Formalization.SkaModel.Glue.unaryCacheKeeps_of_gate8
#print axioms Formalization.SkaModel.Glue.pokeDire_of
#check @Formalization.SkaModel.Glue.unaryCache_of_parts
#print axioms Formalization.SkaModel.Glue.unaryCache_of_parts
#check @Formalization.SkaModel.Glue.unaryCache_of_gate8
#print axioms Formalization.SkaModel.Glue.unaryCache_of_gate8
-- K59 (2026-12-05): the reach over a clause, the gate's keeper of `AgreeE`
#check @Formalization.SkaModel.Glue.gateRestAt_shared
#check @Formalization.SkaModel.Glue.csc_cache_of_eq
#check @Formalization.SkaModel.Glue.unaryCache_of_at
#check @Formalization.SkaModel.Glue.agreeE_cache
#check @Formalization.SkaModel.Glue.agreeE_empty
#check @Formalization.SkaModel.Glue.agreeE_env
#check @Formalization.SkaModel.Glue.cmp_agree
#check @Formalization.SkaModel.Glue.reachClause_of
#check @Formalization.SkaModel.Glue.reachInl_of
#print axioms Formalization.SkaModel.Glue.cmp_agree
#print axioms Formalization.SkaModel.Glue.reachClause_of
#print axioms Formalization.SkaModel.Glue.reachInl_of
