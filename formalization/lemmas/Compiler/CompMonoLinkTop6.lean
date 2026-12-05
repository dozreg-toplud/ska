import lemmas.Compiler.CompMonoLinkSccs
import lemmas.Compiler.PokeLinkGlue
import lemmas.Compiler.PokeLinkJetsCole
import lemmas.Compiler.CompInlinedL6

/-!
# The gate's record at `PGood6`, and track P's top over `PGood6` with it (README Gaps 19 (g))

Track P's top `pokeModel_fullReachP6L` (`PokeLinkGlue.lean`) takes the gate `hG` in the old form
`UnaryGateAt`, asked at EVERY bell `b` and set `sc` of a `PGood6` state, plus `UnaryCacheKeeps`
and `UnarySccsIs` (asked at every `PGood3` state, resp. every state).  The model's `%full` calls
`+compile-unary` only at the state of `good6_mid`, on the root bell `r.1` of the poke (a key of
the new table, P's `anaArmP_root`) and the set `q.1` of `+scc-of`, which is `sccSet` of the
table at `r.1` (Q's `sccOfP_is`).  So all three are asked here only there:

* `MonoLinkGood6K`, `UnarySccsIs6`, `UnaryCacheKeeps6`: at a `PGood6` state, a key `b` of the
  table, and `sc = sccSet code b`;
* `midClosedSccs`: the closed table and `SccsIs` before `+scc-of` (lines of P's
  `good6_full_step`); `pokeModel_fullGood6K`, `good3_full_stepK`, `good6_full_stepK`,
  `pokeReachGood6K`, `pokeModel_fullReachP6K` (P's theorems with the restricted links);
* `GateRest6Sw`: `GateRest5Sw` without `got`, `nomm` and `cole`, which are state facts
  (`gateRest5Sw_of_6`: `got` and `nomm` from the code entry by `codeNoun_getF`, `cole` from
  `JetsMaps`, `coleOf_good`);
* **`unarySccsIs6_of_gate`**: `UnarySccsIs6` from the record (`cu_sccs_of_gateS`);
* **`cacheGood_of_gate`**, **`unaryCacheKeeps6_of_gate`**: `UnaryCacheKeeps6` from the record
  and `UnaryRestKeys6`.  What the gate keeps of the cache it returns: `AgreeE` (`nary` and `sure`
  maps; a `nary` key has a `sure` entry; a BELL key of `sure` has a `nary` entry), `RK`
  (`sccs` is the state's, `inl` a map, `nary` closed under SCCs).  What `CacheGood` asks beyond
  that, the leaf `UnaryRestKeys6`: every key of `sure.cache` is a bell, and every entry of
  `inl.cache` is a key of the table with a nomm value (`inlKeys`); the gate's rest predicate
  speaks of `inl` only at the keys `inl` names, and `AgreeE` of `sure` only at bell keys;
* **`pokeModel_fullReachP6U`**: `pokeModel_fullReachP6L` with `hG` replaced by `GateRest6Sw`,
  `UnarySccsIs` gone, and `UnaryCacheKeeps` replaced by `UnaryRestKeys6`.

P12 (2026-12-01): `UnarySccsIs6`, `UnaryCacheKeeps6`, `UnaryRestKeys6` (and `UnaryKeeps`) take the
predicate `W` of the states and bells they are asked at (default: all); `good3_full_stepK`,
`good6_full_stepK`, `pokeModel_fullGood6K` take `W` at the mid state of the `%full` (`hW`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM FinMap

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Defs

variable (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
  (Cls : Straight (TreapMap mugF) → Prop)

/-- `MonoLinkGood6` asked only at a key of the table and its SCC. -/
def MonoLinkGood6K : Prop :=
  ∀ (st : PSt) b e, PGood6 Cls st → FinMap.get st.long.code b = some e →
    MonoLinkAt fl Ar st b (sccSet st.long.code b)

/-- **`+compile-unary` keeps `SccsIs`, `SccsGoodM` and the closure under `calls`**, at a `PGood6`
state, a key and its SCC, where `W` holds (P12, 2026-12-01: the default is every such state; at
`jets-hot = ~` it is the THEOREM `Glue.unarySccsIs_of_gate8`, from K's record). -/
def UnarySccsIs6 (W : PSt → Bell → Prop := fun _ _ => True) : Prop :=
  ∀ (st : PSt) b e r, W st b → PGood6 Cls st → FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    SccsIs st.long.code r.2.sccs ∧ SccsGoodM r.2.sccs ∧ SccsClosedM st.long.code r.2.sccs

/-- **`+compile-unary` keeps `CacheGood`**, at a `PGood6` state, a key and its SCC, where `W`
holds (P12: at `jets-hot = ~` it is `Glue.unaryCacheKeeps_of_gate8`, from K's record and the
leaf `UnaryRestKeys6`). -/
def UnaryCacheKeeps6 (W : PSt → Bell → Prop := fun _ _ => True) : Prop :=
  ∀ (st : PSt) b e r, W st b → PGood6 Cls st → FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    CacheGood st.long.code r.2

/-- **The keys of a cache a gate returns** (P12, 2026-12-01: ONE statement for the two gates,
`UnaryRestKeys6` of `+compile-unary` and `Glue.DireLeaves.naryKeys` of `+compile-scc`): every
key of `sure.cache` is a bell, and every entry of `inl.cache` is a key of the table with a nomm
value.  (Until P13 it had a third clause, "every key of `nary.cache` is a key of the table":
now the THEOREM `naryKeys_of_closed`, from the gate's `RK` and the state's `SccsIs`.)

WHAT IT IS, AS ONE FACT ABOUT THE PUTS (P13): `RestKeys code c` is `KeysR code` at the rest of
`cacheNoun c` (`restKeys_iff`), and `KeysR code` is a REST PREDICATE in the sense of the SCC
files (`R` of `CalleeCompiledP`, `QK`, `SccLoopAt`, `cu_gate_keyEG`): it reads `sure.cache` and
`inl.cache` only, and a `+put:by` keeps it when the key is a bell (`sure`), resp. a key of the
table with a nomm value (`inl`): `keysR_put_sure`, `keysR_put_inl`.  The only writes of the two
maps in `desk/lib/nock-compilation.hoon` are the member gate's `sure.cache` put at the member
`b` (line 3550; a member of an SCC of `sccs.cache` is a bell, `SccsGood`) and `+inlined`'s put
at the callee `b` of `nomm:(~(got by code.long-ska) b)` or its inlining (line 3325; `+got`
crashes off the table).  So BOTH leaves follow once the gates carry `KeysR code` beside
`RK SC0 inl` (`restKeys_of_keysR`); what the SCC files must export for that is in LEDGER 10. -/
def RestKeys (code : FinMap Bell (VarEntry FinMap)) (c : Cache FinMap (TreapMap mugF) (Noun × Noun)) : Prop :=
  (∀ kn v, Get c.rest.2 kn v → ∃ b' : Bell, kn = b'.toNoun) ∧
  (∀ kn v, Get c.rest.1 kn v → ∃ (b' : Bell) (e' : VarEntry FinMap) (nm : Nomm),
    kn = b'.toNoun ∧ FinMap.get code b' = some e' ∧ v = nm.toNoun)

/-- **The clause of `RestKeys` on `sure.cache`** (track D1, 2026-12-05): every key of `sure.cache`
is a bell.  NOBODY ASKS IT ANY MORE: the invariant's clause `CacheGood.sureKeys` speaks of the keys
that are bells only (where the gate's `AgreeE` gives it), so the two key leaves
(`Glue.DireParts.restKeys`, `Glue.DireLeaves.naryKeys`) are gone; the clause on `inl.cache` is a
theorem from the gate's `RK` at `inl := inlSt code` (`inlKeys_of_ent`).  This clause is NOT
derivable from the gate's record: `RK`, `RKD` and every rest predicate with `RestOK` are blind to
`sure.cache`, and `AgreeE` speaks of the keys of `sure.cache` that are bells only.  It stays as the
hypothesis of `keysR_of_good`, for a rest predicate that would carry `KeysR`. -/
def SureBells (c : Cache FinMap (TreapMap mugF) (Noun × Noun)) : Prop :=
  ∀ kn v, Get c.rest.2 kn v → ∃ b' : Bell, kn = b'.toNoun

/-- **The leaf of `CacheGood` the gate did not keep** (K; NOT A LEAF of the assembly since track D1,
2026-12-05: `Glue.unaryCacheKeeps_of_gate8` needs none; the older chain at `GateRest6All` still takes
it, and reads its clause on `inl.cache` only): on the pill's `+compile-unary` at a
`PGood6` state, a key and its SCC, every key of `sure.cache` is a bell and every entry of
`inl.cache` is a key of the table with a nomm value (`RestKeys`; the keys of `mono.cache` are
the state's, by the gate's `CacheDec`, and those of `nary.cache` are keys of the table by the
gate's `RK`: `cacheGood_of_rest`).  Asked where
`W` holds (default: every such state). -/
def UnaryRestKeys6 (W : PSt → Bell → Prop := fun _ _ => True) : Prop :=
  ∀ (st : PSt) b e r, W st b → PGood6 Cls st → FinMap.get st.long.code b = some e →
    compileUnaryP fl b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    RestKeys st.long.code r.2

/-- **The set a poke passes to `+compile-unary`** (N10, 2026-12-04; the instance of the parameter
`S` of `UnaryKeeps` in the assembly): `b` is a key of the code table and `sc` is its SCC, as
`UnaryRestKeys6`, `UnarySccsIs6` and `UnaryCacheKeeps6` have it.  At the mid state of a `%full`
it holds of the root and of what `+scc-of` returns (`mid_key`); a `%dire` passes
`sccSet st.long.code b` at a key. -/
def KeyScc (st : PSt) (b : Bell) (sc : FinMap Bell Unit) : Prop :=
  (∃ e, FinMap.get st.long.code b = some e) ∧ sc = sccSet st.long.code b

end Defs

/-! ## The record at `PGood6` -/

/-- **The record of `+compile-unary` at a key, with no field on rings** (K, README Gaps 19 (h)):
`GateRest5Sw` without the state facts `got`, `nomm`, `cole` and without `noRing`, asked at a key
`b` with entry `e` (its nomm `e.nomm`, its code noun `[e.nomm flags]`), its SCC `sccSet code b`,
and the `COLE` of the state's jets.  The direct callees' rings are state facts (`CodeRingAt`:
`codeRingAt_of_good`), and the gate is then `finishLUCMR` (`gateRest5Sw_of_8`, `cu_gate_keyEG`).
Each field with its owner, as in `GateRest5Sw`. -/
structure GateRest8 (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (NM CA COLE : Noun)
    (env : Comp.CallEnv) (inl : Noun → Option Nomm) (D : Bell → Prop) : Prop where
  /-- the poke's `+compile-scc-in` on `b`'s SCC inside `+compile-unary` (I) -/
  csi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code)
    (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA)
  /-- the invariants at the cache after it (P/I) -/
  agree : AgreeE env (cuRest CA)
  rest : RK (sccsNoun st.cache.sccs) inl (cuRest CA)
  dec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA
  /-- **the chain's `inl` is the state's** (N4): where every entry of the state's `inl.cache` is
  the model's nomm of its key (`InlEnt (inlSt ..)`: every reached state, `reachInl_of`), `inl` is
  that model, `inlSt` of the state's table.  At a `PGood6` state that no poke reaches the entries
  of `inl.cache` are arbitrary nomms, `rest` then excludes `inl = inlSt ..`, and the record keeps
  its choice of `inl` there -/
  inlIs : InlEnt (inlSt st.long.code) st.cache.rest.1 → inl = inlSt st.long.code
  /-- the map `+compile-scc-in` returns decodes (track I23, LEDGER 10.3 F11: until then the field
  `top : TopDecSh`, the data of the top loop, which has no case for a HIT of an SCC of several bells and
  is false there, `Glue.topDecSh_hit_false`; every reader used it for this decode only,
  `nmDec_of_top`; from the gate fact `SccOut` it is `Glue.maps_of_out`, in all three cases) -/
  nmDec : ∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun
  /-- the class of `b`'s nomm (K) -/
  dir : DirOk e.nomm = true
  /-- the code table (P) -/
  ana : CodeAna (codeNoun fl st.long.code)
  /-- the table of callees (A, I, K) -/
  table : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
    ∀ b', D b' → CalleeHSDSw env (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      (codeNoun fl st.long.code) st.jets (callsNoun st.long) st.hot inl ht D b'
  /-- each callee whose need the call reads (`keyBells`: called at a key that is not a cell)
  readable at the start or outside, in `D`, with a need (P/I); a callee called only at a cell key
  is not compiled by the call (`tools/hoon/memomiss.hoon`, `memoscc.hoon` `%sd`) -/
  callees : ∀ b' ∈ keyBells e.nomm, AnyCalleeH env (FinMap.setNoun (sccSet st.long.code b)) D
    (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long))
      st.hot NM)
    (cuRest CA) b'

/-- **`GateRest8` with no ring at the direct callees** (`noRing`: the old record, before the gate
through rings). -/
structure GateRest6Sw (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (NM CA COLE : Noun)
    (env : Comp.CallEnv) (inl : Noun → Option Nomm) (D : Bell → Prop) : Prop
    extends GateRest8 fl st b e NM CA COLE env inl D where
  noRing : CodeNoRing (codeNoun fl st.long.code) COLE e.nomm

/-- **`GateRest5Sw` from `GateRest8`**, the state facts and the direct callees' rings. -/
theorem gateRest5Sw_of_8 {fl : Flags} {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {need : Bell → Option SkaModel.NeedOrd} {sure : Bell → SkaModel.NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → SkaModel.NeedOrd → Bool}
    {inl : Noun → Option Nomm} {D : Bell → Prop} (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hr : CodeRingAt (envOf (codeNoun fl st.long.code) COLE need sure sof) (codeNoun fl st.long.code) COLE st.hot e.nomm)
    (H : GateRest8 fl st b e NM CA COLE (envOf (codeNoun fl st.long.code) COLE need sure sof) inl D) :
    GateRest5Sw fl st b (sccSet st.long.code b) NM CA (C e.nomm.toNoun (fl st.long.code b)) COLE
      (envOf (codeNoun fl st.long.code) COLE need sure sof) inl e.nomm D :=
  ⟨(gateGot_of_key fl st b e he).1, (gateGot_of_key fl st b e he).2, hcole, H.csi, H.agree, H.rest, H.dec, H.nmDec,
    H.dir, envOf_from _ _ need sure sof, hr, H.ana, H.table, H.callees⟩

/-- **`GateRest5Sw` from `GateRest6Sw`** and the state facts. -/
theorem gateRest5Sw_of_6 {fl : Flags} {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {need : Bell → Option SkaModel.NeedOrd} {sure : Bell → SkaModel.NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → SkaModel.NeedOrd → Bool}
    {inl : Noun → Option Nomm} {D : Bell → Prop} (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (H : GateRest6Sw fl st b e NM CA COLE (envOf (codeNoun fl st.long.code) COLE need sure sof) inl D) :
    GateRest5Sw fl st b (sccSet st.long.code b) NM CA (C e.nomm.toNoun (fl st.long.code b)) COLE
      (envOf (codeNoun fl st.long.code) COLE need sure sof) inl e.nomm D :=
  gateRest5Sw_of_8 he hcole (codeRingAt_of_noRing (envOf_from _ _ need sure sof) H.noRing) H.toGateRest8

/-- The record asked at every `PGood6` state, key, entry and `COLE`. -/
def GateRest6All (fl : Flags) (Cls : Straight (TreapMap mugF) → Prop) : Prop :=
  ∀ st b e COLE, PGood6 Cls st → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (NM CA : Noun) (need : Bell → Option SkaModel.NeedOrd) (sure : Bell → SkaModel.NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → SkaModel.NeedOrd → Bool) (inl : Noun → Option Nomm) (D : Bell → Prop),
      GateRest6Sw fl st b e NM CA COLE (envOf (codeNoun fl st.long.code) COLE need sure sof) inl D

/-- **The gate `UnaryGateAtS` from the record** at a key of a `PGood6` state. -/
theorem unaryGateAtS_of_6 {fl : Flags} {Cls : Straight (TreapMap mugF) → Prop} (hGR : GateRest6All fl Cls)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} (hg : PGood6 Cls st) (he : FinMap.get st.long.code b = some e) :
    ∃ (NM CA V COLE : Noun) (envK : Comp.CallEnv) (inl : Noun → Option Nomm) (ht : Noun → Nat) (D : Bell → Prop),
      UnaryGateAtS fl st b (sccSet st.long.code b) NM CA V COLE (sccsNoun st.cache.sccs) envK inl e.nomm ht D := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, inl, D, H⟩ := hGR st b e COLE hg he hcole
  obtain ⟨ht, H'⟩ := unaryGateAtS_of_good5 hg.good5 (gateRest5_of_Sw hg.good5 (gateRest5Sw_of_6 he hcole H))
  exact ⟨NM, CA, _, COLE, _, inl, ht, D, H'⟩

/-- **`MonoLinkGood6K` from the record.** -/
theorem monoLinkGood6K_of_gate (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
    (Cls : Straight (TreapMap mugF) → Prop) (hUA : Ar.compileUnary = compileUnaryP fl) (hGR : GateRest6All fl Cls) :
    MonoLinkGood6K fl Ar Cls := by
  intro st b e hg he
  obtain ⟨NM, CA, V, COLE, envK, inl, ht, D, H⟩ := unaryGateAtS_of_6 hGR hg he
  exact monoLinkAt_of fl Ar hUA st b _ (unaryImageAt_of_gateDS H) (monoMissAt_of fl st b _)

/-- **`UnarySccsIs6` from the record** (`cu_sccs_of_gateS`). -/
theorem unarySccsIs6_of_gate {fl : Flags} {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {Cls : Straight (TreapMap mugF) → Prop} {W : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP fl)
    (hGR : GateRest6All fl Cls) : UnarySccsIs6 Ar Cls W := by
  intro st b e r _ hg he hr
  rw [hUA] at hr
  obtain ⟨NM, CA, V, COLE, envK, inl, ht, D, H⟩ := unaryGateAtS_of_6 hGR hg he
  rw [cu_sccs_of_gateS H hr]
  exact ⟨hg.good5.sccsIs, hg.good5.good4.good3.good2.cache.sccs, hg.good5.sccsClosed⟩

/-! ## The cache the gate returns -/

/-- **What the gate keeps of the cache it returns**: `AgreeE`, `RK` and `CacheDec` at the noun of `r.2`. -/
theorem cu_cache_of_gateS {fl : Flags} {st : PSt} {b : Bell} {sc : FinMap Bell Unit} {NM CA V COLE SC0 : Noun}
    {env : Comp.CallEnv} {inl : Noun → Option Nomm} {n : Nomm} {ht : Noun → Nat} {D : Bell → Prop}
    (H : UnaryGateAtS fl st b sc NM CA V COLE SC0 env inl n ht D)
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP fl b sc st.long st.jets st.hot st.cache = some r) :
    AgreeE env (cuRest (cacheNoun r.2)) ∧ RK SC0 inl (cuRest (cacheNoun r.2)) ∧
      CacheDec (st.cache.mono.toNoun Straight.toNoun) (cacheNoun r.2) := by
  obtain ⟨CA', -, hA, hR, hD, hg⟩ := cu_gate_dir_sccDS b.toNoun (FinMap.setNoun sc) (codeNoun fl st.long.code)
    st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA V COLE SC0 (st.cache.mono.toNoun Straight.toNoun)
    env inl n ht D H.got H.nomm H.cole H.csi H.agree H.rest H.dec H.dir H.envFrom H.ring H.ana H.sccsGood H.jug
    H.heights H.table H.callees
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
    have eCA : CA' = cacheNoun (Classical.choose hx).2 := (Noun.cell.inj e).2
    rw [eCA] at hA hR hD
    exact ⟨hA, hR, hD⟩
  · cases hr

/-- **Every key of `nary.cache` is a key of the table** (P13; until then the third clause of
the leaf `RestKeys`), from what the gates keep: `nary.cache` is a union of whole SCCs of
`sccs.cache` (`NaryClosed`, of the gate's `RK`), an SCC of `sccs.cache` holds its bell
(`SccsGoodM`) and is the SCC of the table at it (`SccsIs`), whose members are keys. -/
theorem naryKeys_of_closed {code : FinMap Bell (VarEntry FinMap)} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hR : NaryClosed (sccsNoun c.sccs) (cuRest (cacheNoun c))) (hsg : SccsGoodM c.sccs) (hsi : SccsIs code c.sccs) :
    ∀ b' s, FinMap.get c.nary b' = some s → ∃ e', FinMap.get code b' = some e' := by
  intro k s hk
  obtain ⟨NR2, hNR2, hcl⟩ := hR
  have eNR2 : NR2 = c.nary.toNoun Straight.toNoun := by
    have : slot? 2 (cacheNoun c) = some (c.nary.toNoun Straight.toNoun) := by
      simp only [cacheNoun]; rw [slot?_step 2 (by omega)]; simp [child]
    exact Option.some.inj (hNR2.symm.trans this)
  subst eNR2
  have hn : getF mugF k.toNoun (c.nary.toNoun Straight.toNoun) = some (C (A 0) s.toNoun) := by
    have e := FinMap.getF_toNoun Straight.toNoun c.nary k
    rw [show c.nary.get k = some s from hk] at e
    exact e
  obtain ⟨S, hS, -⟩ := hcl k.toNoun s.toNoun hn
  obtain ⟨b', S', hb', hkb, rfl⟩ := getF_toNoun_some FinMap.setNoun c.sccs k.toNoun S hS
  have : k = b' := TKey.enc_inj _ _ hkb
  subst this
  have h1 : FinMap.get S' k = some () := (hsg k S' hb').1
  rw [hsi k S' hb'] at h1
  exact (sccSet_get.1 h1).1

/-- **The rest predicate of the keys** (P13): every key of `sure.cache` is a bell, and every
entry of `inl.cache` is a key of the table with a nomm value.  `RestKeys` is this at the noun
of a cache (`restKeys_iff`); it reads `sure.cache` and `inl.cache` only (`keysR_congr`), and a
put at such a key keeps it (`keysR_put_sure`, `keysR_put_inl`).  It is what the member gate and
`+inlined` have to keep, beside `RK`, for the two key leaves (see `RestKeys`). -/
def KeysR (code : FinMap Bell (VarEntry FinMap)) (x : GenRest) : Prop :=
  ∃ NR MO SC INL SU, x.cache = cacheN NR MO SC INL SU ∧
    (∀ kn v, Get SU kn v → ∃ b' : Bell, kn = b'.toNoun) ∧
    (∀ kn v, Get INL kn v → ∃ (b' : Bell) (e' : VarEntry FinMap) (nm : Nomm),
      kn = b'.toNoun ∧ FinMap.get code b' = some e' ∧ v = nm.toNoun)

/-- **`RestKeys` is the rest predicate `KeysR` at the noun of the cache.** -/
theorem restKeys_iff {code : FinMap Bell (VarEntry FinMap)} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)} :
    RestKeys code c ↔ KeysR code (cuRest (cacheNoun c)) := by
  constructor
  · exact fun h => ⟨_, _, _, _, _, rfl, h.1, h.2⟩
  · rintro ⟨NR, MO, SC, INL, SU, hc, h1, h2⟩
    change cacheNoun c = cacheN NR MO SC INL SU at hc
    simp only [cacheNoun, cacheN, Noun.cell.injEq] at hc
    obtain ⟨-, -, -, rfl, rfl⟩ := hc
    exact ⟨h1, h2⟩

/-- `KeysR` reads `inl.cache` and `sure.cache` only. -/
theorem keysR_congr {code : FinMap Bell (VarEntry FinMap)} {NR MO SC INL SU NR' MO' SC' s f s' f' : Noun}
    (h : KeysR code ⟨cacheN NR MO SC INL SU, s, f⟩) : KeysR code ⟨cacheN NR' MO' SC' INL SU, s', f'⟩ := by
  obtain ⟨NR1, MO1, SC1, INL1, SU1, hc, h1, h2⟩ := h
  simp only [cacheN, Noun.cell.injEq] at hc
  obtain ⟨-, -, -, rfl, rfl⟩ := hc
  exact ⟨_, _, _, _, _, rfl, h1, h2⟩

/-- **The member gate's put** (`=.  sure.cache  (~(put by sure.cache) b sur)`, at a bell)
**keeps `KeysR`.** -/
theorem keysR_put_sure {code : FinMap Bell (VarEntry FinMap)} {NR MO SC INL SU SU' v s f : Noun} {b : Bell}
    (h : KeysR code ⟨cacheN NR MO SC INL SU, s, f⟩) (hm : IsMap mugF SU)
    (hp : putF mugF b.toNoun v SU = some SU') : KeysR code ⟨cacheN NR MO SC INL SU', s, f⟩ := by
  obtain ⟨NR1, MO1, SC1, INL1, SU1, hc, h1, h2⟩ := h
  simp only [cacheN, Noun.cell.injEq] at hc
  obtain ⟨-, -, -, rfl, rfl⟩ := hc
  obtain ⟨out, hput, -, hget⟩ := putF_spec mugF SU b.toNoun v hm
  rw [hp] at hput
  cases hput
  refine ⟨_, _, _, _, _, rfl, fun kn w hw => ?_, h2⟩
  rcases (hget kn w).1 hw with ⟨rfl, -⟩ | ⟨-, hw'⟩
  · exact ⟨b, rfl⟩
  · exact h1 kn w hw'

/-- **`+inlined`'s put** (`cache(inl (~(put by inl.cache) b new))`, at a key of the table,
of a nomm) **keeps `KeysR`.** -/
theorem keysR_put_inl {code : FinMap Bell (VarEntry FinMap)} {NR MO SC INL SU INL' s f : Noun} {b : Bell}
    {e : VarEntry FinMap} {nm : Nomm} (h : KeysR code ⟨cacheN NR MO SC INL SU, s, f⟩) (hm : IsMap mugF INL)
    (he : FinMap.get code b = some e) (hp : putF mugF b.toNoun nm.toNoun INL = some INL') :
    KeysR code ⟨cacheN NR MO SC INL' SU, s, f⟩ := by
  obtain ⟨NR1, MO1, SC1, INL1, SU1, hc, h1, h2⟩ := h
  simp only [cacheN, Noun.cell.injEq] at hc
  obtain ⟨-, -, -, rfl, rfl⟩ := hc
  obtain ⟨out, hput, -, hget⟩ := putF_spec mugF INL b.toNoun nm.toNoun hm
  rw [hp] at hput
  cases hput
  refine ⟨_, _, _, _, _, rfl, h1, fun kn w hw => ?_⟩
  rcases (hget kn w).1 hw with ⟨rfl, rfl⟩ | ⟨-, hw'⟩
  · exact ⟨b, e, nm, rfl, he, rfl⟩
  · exact h2 kn w hw'

/-- **`KeysR` at the start of a gate**: the state's cache has it (`CacheGood.inlKeys`), given that
every key of its `sure.cache` is a bell (`hsu`: a hypothesis since track D1, when the invariant's
`sureKeys` stopped saying it; no caller). -/
theorem keysR_of_good {code : FinMap Bell (VarEntry FinMap)} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (h : CacheGood code c) (hsu : SureBells c) : KeysR code (cuRest (cacheNoun c)) :=
  restKeys_iff.1 ⟨hsu, h.inlKeys⟩

/-- **`CacheGood` from what the gate keeps and the clause on `inl.cache`** (track D1: the clause
`sureKeys` is at bells, from `AgreeE` alone; until then it took "every key of `sure.cache` is a
bell" as a hypothesis). -/
theorem cacheGood_of_gate {code : FinMap Bell (VarEntry FinMap)} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    {env : Comp.CallEnv} {inl : Noun → Option Nomm}
    (hA : AgreeE env (cuRest (cacheNoun c))) (hR : RK (sccsNoun c.sccs) inl (cuRest (cacheNoun c)))
    (hsg : SccsGoodM c.sccs)
    (hin : ∀ kn v, Get c.rest.1 kn v → ∃ (b' : Bell) (e' : VarEntry FinMap) (nm : Nomm),
      kn = b'.toNoun ∧ FinMap.get code b' = some e' ∧ v = nm.toNoun)
    (hmk : ∀ b' s, FinMap.get c.mono b' = some s → ∃ e', FinMap.get code b' = some e')
    (hsi : SccsIs code c.sccs) :
    CacheGood code c := by
  have hnk := naryKeys_of_closed hR.2 hsg hsi
  obtain ⟨-, NR, MO, SC, INL, SU, hc, hNR, hSU, h1, h2⟩ := hA
  change cacheNoun c = cacheN NR MO SC INL SU at hc
  simp only [cacheNoun, cacheN, Noun.cell.injEq] at hc
  obtain ⟨rfl, -, -, rfl, rfl⟩ := hc
  obtain ⟨⟨NR', MO', INL', SU', hc', hINL, -⟩, NR2, hNR2, hcl⟩ := hR
  change cacheNoun c = cacheN NR' MO' (sccsNoun c.sccs) INL' SU' at hc'
  simp only [cacheNoun, cacheN, Noun.cell.injEq] at hc'
  obtain ⟨-, -, -, rfl, -⟩ := hc'
  have eNR2 : NR2 = c.nary.toNoun Straight.toNoun := by
    have : slot? 2 (cacheNoun c) = some (c.nary.toNoun Straight.toNoun) := by
      simp only [cacheNoun]; rw [slot?_step 2 (by omega)]; simp [child]
    exact Option.some.inj (hNR2.symm.trans this)
  subst eNR2
  -- a key of `nary` from a `getF` hit on its noun
  have naryOf : ∀ (k : Bell) u, getF mugF k.toNoun (c.nary.toNoun Straight.toNoun) = some (C (A 0) u) →
      ∃ s, FinMap.get c.nary k = some s := by
    intro k u hk
    obtain ⟨b', x, hb', hkb, -⟩ := getF_toNoun_some Straight.toNoun c.nary k.toNoun u hk
    have : k = b' := TKey.enc_inj _ _ hkb
    subst this
    exact ⟨x, hb'⟩
  have naryNoun : ∀ (k : Bell) s, FinMap.get c.nary k = some s →
      getF mugF k.toNoun (c.nary.toNoun Straight.toNoun) = some (C (A 0) s.toNoun) := by
    intro k s hk
    have e := FinMap.getF_toNoun Straight.toNoun c.nary k
    rw [show c.nary.get k = some s from hk] at e
    exact e
  refine ⟨hSU, fun b' => ⟨fun ⟨v, hv⟩ => ?_, fun ⟨s, hb'⟩ => ?_⟩, hINL, hin, hsg, ?_, hmk, hnk⟩
  · obtain ⟨-, u, hu⟩ := h2 b' v (getF_some hSU hv)
    exact naryOf b' u hu
  · obtain ⟨-, v, hv⟩ := h1 b' s.toNoun (naryNoun b' s hb')
    exact ⟨v, get_of_getF hSU hv⟩
  · intro k s hk
    obtain ⟨S, hS, hall⟩ := hcl k.toNoun s.toNoun (naryNoun k s hk)
    obtain ⟨b', S', hb', hkb, rfl⟩ := getF_toNoun_some FinMap.setNoun c.sccs k.toNoun S hS
    have : k = b' := TKey.enc_inj _ _ hkb
    subst this
    refine ⟨S', hb', fun k' hk' => ?_⟩
    have hm : k'.toNoun ∈ tapList (FinMap.setNoun S') :=
      (mem_tapList_set (isSet_setNoun S') _).2 ((has_setNoun_enc S' k').2 hk')
    obtain ⟨u', hu'⟩ := hall k'.toNoun hm
    exact naryOf k' u' hu'

/-- **What a gate's cache is, from K's facts on its noun**: `RK` at the state's `sccs` and
`CacheDec` at its `mono` give the state's `sccs` and `mono`; with `AgreeE` and the leaf's keys
(`RestKeys`) the cache keeps the class of `mono`, `CacheGood` and `SccsIs` (`cacheGood_of_gate`).
ONE lemma for the two gates (`unaryCacheKeeps6_of_gate`, `Glue.unaryCacheKeeps_of_gate8`,
`Glue.naryMiss_of_gate`). -/
theorem cacheGood_of_rest {Cls : Straight (TreapMap mugF) → Prop} {st : PSt}
    {c : Cache FinMap (TreapMap mugF) (Noun × Noun)} {env : Comp.CallEnv} {inl : Noun → Option Nomm}
    (hg : PGood6 Cls st) (hA : AgreeE env (cuRest (cacheNoun c)))
    (hR : RK (sccsNoun st.cache.sccs) inl (cuRest (cacheNoun c)))
    (hD : CacheDec (st.cache.mono.toNoun Straight.toNoun) (cacheNoun c)) :
    c.sccs = st.cache.sccs ∧ c.mono = st.cache.mono ∧
      ((∀ kn v, Get c.rest.1 kn v → ∃ (b' : Bell) (e' : VarEntry FinMap) (nm : Nomm),
        kn = b'.toNoun ∧ FinMap.get st.long.code b' = some e' ∧ v = nm.toNoun) → CacheGood st.long.code c) := by
  have g2 := hg.good5.good4.good3.good2
  have hs : c.sccs = st.cache.sccs := by
    obtain ⟨⟨NR, MO, INL, SU, hc, -⟩, -⟩ := hR
    change cacheNoun c = cacheN NR MO (sccsNoun st.cache.sccs) INL SU at hc
    simp only [cacheNoun, cacheN, Noun.cell.injEq] at hc
    exact sccsNoun_inj hc.2.2.1
  have hm : c.mono = st.cache.mono := by
    have h6 : slot? 6 (cacheNoun c) = some (c.mono.toNoun Straight.toNoun) := by
      simp [cacheNoun, nock_exec]
    exact FinMap.toNoun_inj' (fun _ _ h => straight_toNoun_inj h) (Option.some.inj (h6.symm.trans hD.1))
  refine ⟨hs, hm, fun hK => ?_⟩
  rw [← hs] at hR
  exact cacheGood_of_gate hA hR (hs ▸ g2.cache.sccs) hK
    (fun b' s hb' => g2.cache.monoKeys b' s (by rw [← hm]; exact hb')) (hs ▸ hg.good5.sccsIs)

/-- **The `inl.cache` of a cache whose rest has `RK`**: every entry is `inl`'s nomm of its key
(the clause `InlEnt` of `RInl`, read on the model's cache). -/
theorem inlEnt_of_rest {c : Cache FinMap (TreapMap mugF) (Noun × Noun)} {SC0 : Noun} {inl : Noun → Option Nomm}
    (hR : RK SC0 inl (cuRest (cacheNoun c))) : InlEnt inl c.rest.1 := by
  obtain ⟨⟨NR, MO, INL, SU, hc, -, hE⟩, -⟩ := hR
  change cacheNoun c = cacheN NR MO SC0 INL SU at hc
  simp only [cacheNoun, cacheN, Noun.cell.injEq] at hc
  rw [hc.2.2.2.1]
  exact hE

/-- **THE CLAUSE OF `RestKeys` ON `inl.cache` IS A THEOREM** (track D1, 2026-12-05; LEDGER 10.2 rows
4 and 6, half of each): where every entry of an `inl.cache` is the model's nomm of its key
(`InlEnt (inlSt code)`: the gate's `RK` at `inl := inlSt code`, `inlEnt_of_rest`), every entry sits
at a key of the code table and is a nomm.  The model `inlOf` answers at the noun of a bell only
(`inlOf_M`), and `inlinedM` reads the nomm of that bell off the table first (`nmOf`), as `+inlined`
does by `+got`. -/
theorem inlKeys_of_ent {code : FinMap Bell (VarEntry FinMap)} {INL : Noun} (hm : IsMap mugF INL)
    (hE : InlEnt (inlSt code) INL) :
    ∀ kn v, Get INL kn v → ∃ (b' : Bell) (e' : VarEntry FinMap) (nm : Nomm),
      kn = b'.toNoun ∧ FinMap.get code b' = some e' ∧ v = nm.toNoun := by
  intro kn v hv
  obtain ⟨nm, hnm, rfl⟩ := hE kn v (getF_some hm hv)
  have hnm' : inlOf (nmOf code) (callsOf code) (fun _ => false) (singleOf code) kn = some nm := hnm
  obtain ⟨b', f, rfl, hM⟩ := inlOf_M hnm'
  cases f with
  | zero => simp [SkaModel.Glue.inlinedM] at hM
  | succ f =>
    simp only [SkaModel.Glue.inlinedM] at hM
    obtain ⟨n0, hn0, -⟩ := Option.bind_eq_some_iff.1 hM
    obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.1 hn0
    exact ⟨b', e', nm, rfl, he', rfl⟩

/-- **The clause of `RestKeys` on `inl.cache` at a cache whose rest has `RK` at the state's model**
(track D1): `inlKeys_of_ent` read on the model's cache, as `inlEnt_of_rest`. -/
theorem inlKeys_of_rest {code : FinMap Bell (VarEntry FinMap)} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    {SC0 : Noun} (hR : RK SC0 (inlSt code) (cuRest (cacheNoun c))) :
    ∀ kn v, Get c.rest.1 kn v → ∃ (b' : Bell) (e' : VarEntry FinMap) (nm : Nomm),
      kn = b'.toNoun ∧ FinMap.get code b' = some e' ∧ v = nm.toNoun := by
  obtain ⟨⟨NR, MO, INL, SU, hc, hm, hE⟩, -⟩ := hR
  change cacheNoun c = cacheN NR MO SC0 INL SU at hc
  simp only [cacheNoun, cacheN, Noun.cell.injEq] at hc
  rw [hc.2.2.2.1]
  exact inlKeys_of_ent hm hE

/-- **`UnaryCacheKeeps6` from the record and the leaf `UnaryRestKeys6`.** -/
theorem unaryCacheKeeps6_of_gate {fl : Flags} {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {Cls : Straight (TreapMap mugF) → Prop} {W : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP fl)
    (hGR : GateRest6All fl Cls) (hRK : UnaryRestKeys6 fl Cls W) : UnaryCacheKeeps6 Ar Cls W := by
  intro st b e r hw hg he hr
  rw [hUA] at hr
  obtain ⟨NM, CA, V, COLE, envK, inl, ht, D, H⟩ := unaryGateAtS_of_6 hGR hg he
  obtain ⟨hA, hR, hD⟩ := cu_cache_of_gateS H hr
  exact (cacheGood_of_rest hg hA hR hD).2.2 (hRK st b e r hw hg he hr).2

/-! ## Track P's theorems with the restricted links -/

section Keep

variable {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)} {Cls : Straight (TreapMap mugF) → Prop}
  {R : Type} {envR : Env R}
  {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
  {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → R}
  {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}

/-- **The closed table and `SccsIs` before `+scc-of`** (the lines of P's `good6_full_step`). -/
theorem midClosedSccs (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf)
    (st : PSt) (s f : Noun) (hg : PGood5 Cls st) (r : Bell × LongB FinMap × Noun × Noun)
    (e1 : Ar.skaPoke s f st.long st.jets st.hot = some r) :
    CodeClosed r.2.1.code ∧ SccsIs r.2.1.code st.cache.sccs := by
  have e1' := e1
  rw [hA] at e1'
  obtain ⟨E, n, bg, reg', hbg, hEv, hcode, -⟩ := anaArmP_bake e1'
  have hc := hg.good4.good3.good2.closed
  have hv : VarsKeys E.vars st.long.code := hEv ▸ hg.good4.good3.vars
  have hc' := (addCode_closed hc hv hbg).1
  have hsc := sccsIs_addCode (addsTo_addCode st.long.code bg.1) hc hg.sccsIs hg.good4.good3.good2.cache.sccs
  rw [← hcode] at hc' hsc
  exact ⟨hc', hsc⟩

/-- **The mid state's call**: the root is a key of the new table and `q.1` is its `sccSet`. -/
theorem mid_key (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf)
    (hSA : Ar.sccOf = sccOfP) (st : PSt) (s f : Noun) (hg : PGood5 Cls st) (r : Bell × LongB FinMap × Noun × Noun)
    (e1 : Ar.skaPoke s f st.long st.jets st.hot = some r)
    (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (e3 : Ar.sccOf r.1 r.2.1 st.cache.sccs = some q) :
    (∃ e, FinMap.get r.2.1.code r.1 = some e) ∧ q.1 = sccSet r.2.1.code r.1 := by
  have e1' := e1
  rw [hA] at e1'
  have hb := anaArmP_root e1'
  obtain ⟨hc', hsc⟩ := midClosedSccs hA st s f hg r e1
  rw [hSA] at e3
  exact ⟨hb, (sccOfP_is hc' hsc hg.good4.good3.good2.cache.sccs hb e3).2⟩

/-- **The model's `%full` keeps `PGood3`**, with the cache fact asked at the mid state's call
only (P's `good3_full_step`, the last line changed). -/
theorem good3_full_stepK {W : PSt → Bell → Prop} {S : PSt → Bell → FinMap Bell Unit → Prop}
    (hK : SkaKeeps Ar) (hU : UnaryKeeps Ar Cls W S) (hS : SkaCodeKeeps Ar)
    (hO : SccOfKeeps Ar)
    (st : PSt) (s f : Noun) (pr : SkaModel.Prod (TreapMap mugF)) (st' : PSt)
    (hC : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) r', Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      Ar.compileUnary r.1 q.1 r.2.1 r.2.2.1 st.hot { st.cache with sccs := q.2 } = some r' →
      CacheGood r.2.1.code r'.2)
    (hW : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      W { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1)
    (hWS : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      S { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 q.1)
    (hg : PGood3 Cls st) (h : pokeS Ar st (Ovum.full s f) = some (pr, st')) : PGood3 Cls st' := by
  have hgood := good_full_step hK hU st s f pr st' hg.good2.good h hW hWS
  simp only [pokeS] at h
  obtain ⟨r, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hc', hv', hold, e0, hroot⟩ := hS st s f r hg.good2.closed hg.vars e1
  split at h
  · cases h
    exact ⟨⟨hgood, hc', cacheGood_code hg.good2.cache hold⟩, hv'⟩
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    unfold compileStep at hp
    obtain ⟨q, e3, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 hp
    cases e
    simp only [if_true] at hp'
    have hmid := good3_mid hK hS hO st s f hg r e1 q e3
    refine ⟨⟨hgood, hc', ?_⟩, hv'⟩
    unfold compiledMono at hp'
    split at hp'
    · cases hp'; exact hmid.good2.cache
    · obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 hp'
      cases e
      exact cacheGood_mono hroot _ (hC r q r' e1 e3 hr')

/-- **`+ska-poke` keeps the state clause of `inl.cache`** (track I24: cut out of the proof of
`inl_full_stepK`, so that the mid state of a `%full`, the second kind of `Glue.UnaryRun` pair, has
it by name): the table grows (`inlSt_addsTo`: an entry sits at an old key, `CacheGood.inlKeys`, and
the model's nomm of an old key is the same on the grown table) and the cache is the old one. -/
theorem inlEnt_mid (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf)
    {st : PSt} {s f : Noun} (hg : PGood6 Cls st) {r : Bell × LongB FinMap × Noun × Noun}
    (e1 : Ar.skaPoke s f st.long st.jets st.hot = some r)
    (hI : InlEnt (inlSt st.long.code) st.cache.rest.1) : InlEnt (inlSt r.2.1.code) st.cache.rest.1 := by
  rw [hA] at e1
  obtain ⟨E, n, bg, reg', hbg, hEv, hcode, -⟩ := anaArmP_bake e1
  have hAT := addsTo_addCode st.long.code bg.1
  rw [← hcode] at hAT
  have g2 := hg.good5.good4.good3.good2
  intro k v hv
  obtain ⟨nm, hn, rfl⟩ := hI k v hv
  obtain ⟨b, e, -, rfl, he, -⟩ := g2.cache.inlKeys k _ (get_of_getF g2.cache.inlMap hv)
  exact ⟨nm, inlSt_addsTo hAT g2.closed ⟨e, he⟩ hn, rfl⟩

/-- **The model's `%full` keeps the state clause of `inl.cache`** (N4): `InlEnt (inlSt ..)` at the
new state from the old one.  The table grows (`inlSt_addsTo`: an entry sits at an old key,
`CacheGood.inlKeys`, and the model's nomm of an old key is the same on the grown table), `+scc-of`
and `+jet-root` do not touch `inl.cache`, and `+compile-unary` at the mid state keeps the clause
(`hUI`, asked where `W` holds; K's gate gives it, `Glue.unaryInl_of_gate8`). -/
theorem inl_full_stepK {W : PSt → Bell → Prop}
    (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf)
    (hSA : Ar.sccOf = sccOfP)
    (hK : SkaKeeps Ar) (hO : SccOfKeeps Ar) (hSI : SccOfIsK Ar) (hTE : TarjanExists) (hJC : JetsOfCole6 jetsOf)
    (hUI : ∀ (st : PSt) b e r, W st b → PGood6 Cls st → FinMap.get st.long.code b = some e →
      Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
      InlEnt (inlSt st.long.code) st.cache.rest.1 → InlEnt (inlSt st.long.code) r.2.rest.1)
    (st : PSt) (s f : Noun) (pr : SkaModel.Prod (TreapMap mugF)) (st' : PSt)
    (hg : PGood6 Cls st) (h : pokeS Ar st (Ovum.full s f) = some (pr, st'))
    (hW : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      W { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1)
    (hI : InlEnt (inlSt st.long.code) st.cache.rest.1) : InlEnt (inlSt st'.long.code) st'.cache.rest.1 := by
  simp only [pokeS] at h
  obtain ⟨r, e1, h⟩ := Option.bind_eq_some_iff.1 h
  have hmidI : InlEnt (inlSt r.2.1.code) st.cache.rest.1 := inlEnt_mid hA hg e1 hI
  split at h
  · cases h
    exact hmidI
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    unfold compileStep at hp
    obtain ⟨q, e3, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 hp
    cases e
    simp only [if_true] at hp'
    have hmid := good6_mid hA hK hO hSI hTE hJC st s f hg r e1 q e3
    obtain ⟨⟨eb, heb⟩, hq⟩ := mid_key hA hSA st s f hg.good5 r e1 q e3
    unfold compiledMono at hp'
    split at hp'
    · cases hp'
      exact hmidI
    · obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 hp'
      cases e
      rw [hq] at hr'
      exact hUI { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 eb r'
        (hW r q e1 e3) hmid heb hr' hmidI

/-- **The model's `%full` keeps `PGood6`**, with `UnaryCacheKeeps6` and `UnarySccsIs6` (P's
`good6_full_step`; the two calls at the mid state through `mid_key`).  The three leaves are
asked where `W` holds, and `hW` gives `W` at the mid state (the state after `+ska-poke` and
`+scc-of`, at the root bell).  `UnaryKeeps` is asked at the set `KeyScc` only (N10: the mid
state's call is at the root, a key, and its SCC, `mid_key`). -/
theorem good6_full_stepK {W : PSt → Bell → Prop}
    (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf)
    (hSA : Ar.sccOf = sccOfP)
    (hK : SkaKeeps Ar) (hU : UnaryKeeps Ar Cls W KeyScc) (hO : SccOfKeeps Ar) (hC : UnaryCacheKeeps6 Ar Cls W)
    (hSI : SccOfIsK Ar) (hUS : UnarySccsIs6 Ar Cls W) (hTE : TarjanExists) (hJC : JetsOfCole6 jetsOf)
    (st : PSt) (s f : Noun) (pr : SkaModel.Prod (TreapMap mugF)) (st' : PSt)
    (hg : PGood6 Cls st) (h : pokeS Ar st (Ovum.full s f) = some (pr, st'))
    (hW : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      W { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1) :
    PGood6 Cls st' := by
  have hg3 := good3_full_stepK hK hU (skaCodeKeeps_of_armP Ar hA) hO st s f pr st'
    (fun r q r' e1 e3 hr' => by
      obtain ⟨⟨eb, heb⟩, hq⟩ := mid_key hA hSA st s f hg.good5 r e1 q e3
      have hm := good6_mid hA hK hO hSI hTE hJC st s f hg r e1 q e3
      rw [hq] at hr'
      exact hC { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 eb r'
        (hW r q e1 e3) hm heb hr')
    hW (fun r q e1 e3 => mid_key hA hSA st s f hg.good5 r e1 q e3) hg.good5.good4.good3 h
  simp only [pokeS] at h
  obtain ⟨r, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hcole, hdom⟩ := cole_poke hA hJC st s f hg r e1
  have e1' := e1
  rw [hA] at e1'
  obtain ⟨E, n, bg, reg', hbg, hEv, hcode, -⟩ := anaArmP_bake e1'
  obtain ⟨lib, hInv⟩ := hg.good5.invB
  have hInv' : InvB lib r.2.1 := ((anaHyp_of_armP (lib := lib) Ar hA).ana s f st.long st.jets st.hot r e1 hInv).1
  have hc := hg.good5.good4.good3.good2.closed
  have hv : VarsKeys E.vars st.long.code := hEv ▸ hg.good5.good4.good3.vars
  have hi := hg.good5.good4.info
  obtain ⟨F, hF, hFt⟩ := hg.good5.good4.flags
  obtain ⟨L, hL⟩ := hTE (newCode st.long.code bg.1)
  obtain ⟨G, hG⟩ := loopTotal_poke hc hv hi hbg hFt hInv' hcode L hL
  obtain ⟨hi', hG1, hG2⟩ := flags_poke hc hv hi hbg hL hF hFt hG
  have hc' := (addCode_closed hc hv hbg).1
  have hsc := sccsIs_addCode (addsTo_addCode st.long.code bg.1) hc hg.good5.sccsIs
    hg.good5.good4.good3.good2.cache.sccs
  have hcl := sccsClosedM_code hg.good5.sccsClosed hg.good5.sccsIs hg.good5.good4.good3.good2.cache.sccs
    (addsTo_addCode st.long.code bg.1).old
  have hsi' := siteCalls_addCode hg.good5.good4.sites hbg
  rw [← hcode] at hi' hG1 hG2 hc' hsc hcl hsi'
  have key : ∀ st'' : PSt, st''.long = r.2.1 → st''.jets = r.2.2.1 →
      SccsIs r.2.1.code st''.cache.sccs ∧ SccsClosedM r.2.1.code st''.cache.sccs →
      PGood3 Cls st'' → PGood6 Cls st'' := fun st'' hl hj hs h3 =>
    ⟨⟨⟨h3, hl ▸ hi', ⟨G, hl ▸ hG1, hl ▸ hG2⟩, hl ▸ hsi'⟩, ⟨lib, hl ▸ hInv'⟩, hl ▸ hs.1, hl ▸ hs.2, hj ▸ hcole⟩, hj ▸ hl ▸ hdom⟩
  split at h
  · cases h
    exact key _ rfl rfl ⟨hsc, hcl⟩ hg3
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    unfold compileStep at hp
    obtain ⟨q, e3, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 hp
    cases e
    simp only [if_true] at hp'
    have hmid := good6_mid hA hK hO hSI hTE hJC st s f hg r e1 q e3
    refine key _ rfl rfl ?_ hg3
    unfold compiledMono at hp'
    split at hp'
    · cases hp'; exact ⟨hmid.good5.sccsIs, hmid.good5.sccsClosed⟩
    · obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 hp'
      cases e
      obtain ⟨⟨eb, heb⟩, hq⟩ := mid_key hA hSA st s f hg.good5 r e1 q e3
      rw [hq] at hr'
      have hu := hUS { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 eb r'
        (hW r q e1 e3) hmid heb hr'
      exact ⟨hu.1, hu.2.2⟩

end Keep

section Links

variable (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
  (Cls : Straight (TreapMap mugF) → Prop)

variable {R : Type} {envR : Env R}
  {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
  {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → R}
  {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}

/-- **`pokeModel` on every `%full` at a `PGood6` state** (P's `pokeModel_fullGood6`, the
`+compiled-mono` link at the mid state through `mid_key`).  Since P12 (2026-12-01) the two links
are asked AT THE STATE: `hR` (the baking half `SpRestAt` at `st`; was `SpRestGood6`, every
`PGood6` state) and `hM` (`MonoLinkAt` at the mid state, at the root and its SCC; was
`MonoLinkGood6K`), so that `Glue.fullPokeAt` can give them at a reached state. -/
theorem pokeModel_fullGood6K (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP)
    (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf) (hSA : Ar.sccOf = sccOfP)
    (hJA : Ar.jetRoot = jetRootP) (hC : SccLink fl Ar sccP)
    (hO : OptLinkOn Cls Ar optP) (hK : SkaKeeps Ar) {W : PSt → Bell → Prop}
    (hU : UnaryKeeps Ar Cls W KeyScc)
    (hSc : SccOfKeeps Ar) (hSI : SccOfIsK Ar) (hTE : TarjanExists) (hJC : JetsOfCole6 jetsOf)
    (hAt : ∀ s a L j h, Ar.skaPoke s (A a) L j h = none) (st : PSt) (hg : PGood6 Cls st) (s f : Noun)
    (hR : ∀ f₁ f₂ r1 r2 r3 r4 jRest key, f = C f₁ f₂ → st.jets = C r1 (C r2 (C r3 (C r4 jRest))) →
      keyRaw (enc fl st) = some key → SpRestAt fl Ar env st s (C f₁ f₂) r1 r2 r3 r4 jRest key)
    (hM : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) eb, Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q → FinMap.get r.2.1.code r.1 = some eb →
      MonoLinkAt fl Ar { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1
        (sccSet r.2.1.code r.1))
    (hW : ∀ r (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), Ar.skaPoke s f st.long st.jets st.hot = some r →
      Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
      W { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1) :
    pokeN (enc fl st) (Ovum.full s f).toNoun =
      (liftPoke (enc fl) (pokeS Ar) (enc fl st) (Ovum.full s f)).map fun r => C r.1.toNoun r.2 := by
  have hg2 := hg.good5.good4.good3.good2
  cases f with
  | atom a => rw [pokeN_full_atom, liftPoke_enc_fl]; simp [pokeS, hAt]
  | cell f₁ f₂ =>
    refine pokeN_fullAt4 fl Ar Cls hC hO st s f₁ f₂ ?_ (fun r e => ?_) (fun r q e e3 => ?_)
      (optInAt_of_good hK hU st s _ hg2.good hW (fun r q e1 e3 => mid_key hA hSA st s _ hg.good5 r e1 q e3))
    · obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, -⟩ := hg2.good.maps
      obtain ⟨key, hk, -, -⟩ := keyRaw_enc fl st hg2.good.jets.2
      exact skaLinkAt_of fl Ar env hhe hth hsoft hrf st s (C f₁ f₂) r1 r2 r3 r4 (C pd (C ca bk)) key hj hk
        (hR f₁ f₂ r1 r2 r3 r4 _ key rfl hj hk)
    · obtain ⟨_, hj'⟩ := hK st s _ r hg2.good.maps hg2.good.jets e
      exact jetRootLinkG_of fl Ar hJA st s _ r e hj'
    · obtain ⟨⟨eb, heb⟩, hq⟩ := mid_key hA hSA st s _ hg.good5 r e q e3
      rw [hq]
      exact hM r q eb e e3 heb

/-- **Every core the pill reaches is an encoded `PGood6` state**, with the restricted links (P's
`pokeReachGood6`). -/
theorem pokeReachGood6K (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP) (lib : Lib)
    (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf) (hSA : Ar.sccOf = sccOfP)
    (hJA : Ar.jetRoot = jetRootP) (hR : SpRestGood6 fl Ar Cls env) (hC : SccLink fl Ar sccP)
    (hM : MonoLinkGood6K fl Ar Cls) (hO : OptLinkOn Cls Ar optP) (hK : SkaKeeps Ar) (hU : UnaryKeeps Ar Cls)
    (hSc : SccOfKeeps Ar) (hCK : UnaryCacheKeeps6 Ar Cls) (hSI : SccOfIsK Ar) (hUS : UnarySccsIs6 Ar Cls)
    (hTE : TarjanExists) (hJC : JetsOfCole6 jetsOf)
    (hAt : ∀ s a L j h, Ar.skaPoke s (A a) L j h = none) (hX : OtherKeeps6 fl Cls) :
    ∀ cr, PokeReach cr → ∃ st, PGood6 Cls st ∧ enc fl st = cr := by
  intro cr h
  induction h with
  | start => exact ⟨emptySt, good6_empty Cls lib, (cor_enc fl).symm⟩
  | @poke c ovo p c' _ hp hh ih =>
    have hh := Ska.not_hot_of_issued hh
    obtain ⟨st, hg, rfl⟩ := ih
    by_cases e : ∃ s f, ovo = (Ovum.full s f).toNoun
    · obtain ⟨s, f, rfl⟩ := e
      rw [pokeModel_fullGood6K fl Ar Cls env hhe hth hsoft hrf hA hSA hJA hC hO hK (W := fun _ _ => True)
        (fun st b sc r hw _ => hU st b sc r hw trivial) hSc hSI hTE hJC hAt st hg
        s f (fun f₁ f₂ r1 r2 r3 r4 jRest key _ hj hk => hR st s f₁ f₂ r1 r2 r3 r4 jRest key hg hj hk)
        (fun r q eb e1 e3 heb => hM _ r.1 eb (good6_mid hA hK hSc hSI hTE hJC st s f hg r e1 q e3) heb)
        (fun _ _ _ _ => trivial), liftPoke_enc_fl] at hp
      cases e' : pokeS Ar st (Ovum.full s f) with
      | none => rw [e'] at hp; cases hp
      | some q =>
        rw [e'] at hp
        simp only [Option.map_some, Option.some.injEq, Noun.cell.injEq] at hp
        exact ⟨q.2, good6_full_stepK (W := fun _ _ => True) hA hSA hK (fun st b sc r hw _ => hU st b sc r hw trivial) hSc hCK hSI hUS
          hTE hJC st s f q.1 q.2 hg e'
          (fun _ _ _ _ => trivial), hp.2⟩
    · exact hX st ovo p c' hg hp hh fun s f h => e ⟨s, f, h⟩

end Links

/-- **`pokeModel` on `%full` at every reachable core, over `PGood6`, with the restricted links**
(P's `pokeModel_fullReachP6` with `MonoLinkGood6K`, `UnaryCacheKeeps6`, `UnarySccsIs6`). -/
theorem pokeModel_fullReachP6K (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
    (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP) (lib : Lib)
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → Noun}
    {jetsOf : Noun → Noun → Noun → LongB FinMap → LongB FinMap → Noun} {newOf : Noun → Noun}
    (hA : Ar.skaPoke = anaArmP env jet fold frozen fuel bf regOf jetsOf newOf)
    (hJA : Ar.jetRoot = jetRootP) (hOA : Ar.optimize = optimizeP) (hSA : Ar.sccOf = sccOfP)
    (hR : SpRestGood6 fl Ar OptTotal env) (hM : MonoLinkGood6K fl Ar OptTotal)
    (hJ : JetsOfGood jetsOf) (hJC : JetsOfCole6 jetsOf)
    (hU : UnaryKeeps Ar OptTotal) (hCK : UnaryCacheKeeps6 Ar OptTotal) (hUS : UnarySccsIs6 Ar OptTotal)
    (hX : OtherKeeps6 fl OptTotal) :
    ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc fl) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2 := by
  have hI : SccImage := sccImage
  have hSc : SccOfKeeps Ar := sccOfKeeps_of hSA
  have hSI : SccOfIsK Ar := sccOfIsK_of hSA
  have hTE : TarjanExists := tarjanExists
  have hK := skaKeeps_of_armP Ar hA hJ
  have hAt : ∀ s a L j h, Ar.skaPoke s (A a) L j h = none := fun s a L j h => by
    rw [hA]; exact anaArmP_atom env jet fold frozen fuel bf regOf jetsOf newOf s a L j h
  intro cr hc s f
  obtain ⟨st, hg, rfl⟩ := pokeReachGood6K fl Ar OptTotal env hhe hth hsoft hrf lib hA hSA hJA hR (sccLink_of fl hSA hI)
    hM (optLinkOn_optimizeP hOA) hK hU hSc hCK hSI hUS hTE hJC hAt hX cr hc.2.2
  exact pokeModel_fullGood6K fl Ar OptTotal env hhe hth hsoft hrf hA hSA hJA (sccLink_of fl hSA hI)
    (optLinkOn_optimizeP hOA) hK (W := fun _ _ => True) (fun st b sc r hw _ => hU st b sc r hw trivial)
    hSc hSI hTE hJC hAt st hg s f
    (fun f₁ f₂ r1 r2 r3 r4 jRest key _ hj hk => hR st s f₁ f₂ r1 r2 r3 r4 jRest key hg hj hk)
    (fun r q eb e1 e3 heb => hM _ r.1 eb (good6_mid hA hK hSc hSI hTE hJC st s f hg r e1 q e3) heb)
    (fun _ _ _ _ => trivial)

/-- **THE TOP: `pokeModel` on `%full` at every reachable core, over `PGood6`, at the flags
`flagsOf`, with track K's record `GateRest6Sw`**: track P's `pokeModel_fullReachP6L` with `hG`
replaced by `GateRest6All` (no `got`, `nomm`, `cole`: state facts), `UnarySccsIs` gone
(`unarySccsIs6_of_gate`), and `UnaryCacheKeeps` replaced by the leaf `UnaryRestKeys6`
(`unaryCacheKeeps6_of_gate`). -/
theorem pokeModel_fullReachP6U (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
    (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP) (lib : Lib)
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → Noun}
    {jetsOf : Noun → Noun → Noun → LongB FinMap → LongB FinMap → Noun} {newOf : Noun → Noun}
    (hA : Ar.skaPoke = anaArmP env jet fold frozen fuel bf regOf jetsOf newOf)
    (hJA : Ar.jetRoot = jetRootP) (hOA : Ar.optimize = optimizeP) (hSA : Ar.sccOf = sccOfP)
    (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hF : FuelOK env regOf fuel)
    (hreg : ∀ r1 r2 r3 r4 jRest, regOf (C r1 (C r2 (C r3 (C r4 jRest)))) = C r1 (C r2 (C r3 (C r4 (A 0)))))
    (hL : SpLeavesGood OptTotal env jet fold frozen bf jetsOf newOf)
    (hGR : GateRest6All flagsOf OptTotal) (hRK : UnaryRestKeys6 flagsOf OptTotal)
    (hJ : JetsOfGood jetsOf) (hJC : JetsOfCole6 jetsOf)
    (hU : UnaryKeeps Ar OptTotal) (hX : OtherKeeps6 flagsOf OptTotal) :
    ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2 :=
  pokeModel_fullReachP6K flagsOf Ar env hhe hth hsoft hrf lib hA hJA hOA hSA
    (spRestGood6_of_leaves Ar OptTotal env hA hF hreg hL) (monoLinkGood6K_of_gate flagsOf Ar OptTotal hUA hGR)
    hJ hJC hU (unaryCacheKeeps6_of_gate hUA hGR hRK) (unarySccsIs6_of_gate hUA hGR) hX

/-- **THE TOP at track P's concrete route: `pokeModel_fullReachP9` with track K's record**:
`pokeModel_fullReachP6U` at `jetsOfP`, `newOfP`, `regOfP`, the fuel `anaFuel env regOfP`
(P's `fuelOK_anaFuel`, `regOfP_shape`, `jetsOfGood_P`, `jetsOfCole6_P`). -/
theorem pokeModel_fullReachP9U (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
    (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP) (lib : Lib)
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    {bf : BEnv FinMap → Nat}
    (hA : Ar.skaPoke = anaArmP env jet fold frozen (anaFuel env regOfP) bf regOfP jetsOfP newOfP)
    (hJA : Ar.jetRoot = jetRootP) (hOA : Ar.optimize = optimizeP) (hSA : Ar.sccOf = sccOfP)
    (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hL : SpLeavesGood OptTotal env jet fold frozen bf jetsOfP newOfP)
    (hGR : GateRest6All flagsOf OptTotal) (hRK : UnaryRestKeys6 flagsOf OptTotal)
    (hU : UnaryKeeps Ar OptTotal) (hX : OtherKeeps6 flagsOf OptTotal) :
    ∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2 :=
  pokeModel_fullReachP6U Ar env hhe hth hsoft hrf lib hA hJA hOA hSA hUA (fuelOK_anaFuel env regOfP) regOfP_shape hL
    hGR hRK jetsOfGood_P jetsOfCole6_P hU hX

end Compiler
end Formalization
#check @Formalization.Compiler.inlEnt_mid
#print axioms Formalization.Compiler.inlEnt_mid
#check @Formalization.Compiler.SureBells
#check @Formalization.Compiler.UnaryRestKeys6
#check @Formalization.Compiler.inlKeys_of_ent
#print axioms Formalization.Compiler.inlKeys_of_ent
#check @Formalization.Compiler.inlKeys_of_rest
#print axioms Formalization.Compiler.inlKeys_of_rest
#check @Formalization.Compiler.CacheGood
#check @Formalization.Compiler.cacheGood_of_gate
#check @Formalization.Compiler.cacheGood_of_rest
#check @Formalization.Compiler.keysR_of_good
#print axioms Formalization.Compiler.cacheGood_of_rest
