import lemmas.Glue.Assemble16
import lemmas.Compiler.CompMonoLinkRing
import lemmas.Compiler.CompUnaryHint

/-!
# `+compile-unary` against the ring model from the record `GateRest8` (track K, README Gaps 19 (h))

`UnaryOutR Ar true` (`Assemble16.lean`; through `unaryAtR_of` it is the leaf
`CompLeaves16.unaryAt` of `gap17`) asks, at a key of a `PGood6` state with `jets-hot = ~`, that
the pill's `+compile-unary` IS `finishLUCMR (envOf CODE COLE ..)` of a hint-free key's nomm, and
the hinted twin at a hinted key.  Here the hint-free half, from a record with NO field on rings:

* **`ringAtG_of_good`**, **`codeRingAt_of_good`**: the callees' ring facts are state facts: `call.cole`
  is a map whose values are rings (the `jets` clause of `PGood`, as P's `reach_ringVals`), a ring has
  no `jets-hot` entry when `jets-hot = ~` (as P's `reach_hotEmpty`), and the table is closed with
  loobean flags (`codeKeys_of_closed`, under hints `codeInfos_of_closed`, `FlagsLoob`).
* `GateRestH`: the record at a HINTED key, since K13 (2026-12-01) the hinted twin of `GateRest8`
  with NO escape clause: `hint : HintOkM` in place of `dir`, `callees` over `hintKeyBells` (under
  hints too), `means` (the code entry of a constant `%mean`'s trap).  Its two fields on rings,
  `erase` (the hinted run through rings `finishLUR (runLCHR env ..)` erases to `finishLUCH
  env.noRing`: the hinted `RingEraseU`) and `uniform`, are THEOREMS since track R2 (2026-12-01,
  `Comp.ringsH keysCongr_treap`, `Ska/CompRingHint.lean`) and left the record.  History: until K11 it asked `calls`
  (`CallOk` of every direct call at `env.noRing` at the start), FALSE on the real compiler at 8 of
  206 hinted keys (`tools/hoon/hintcalls.hoon`): a MISS (5 keys: `[%full 5 [11 %bout (cn 15)]]` and
  the `%spot`, `%12`, `%mean` and unused-product twins, `cn n` a call of a non-recursive arm that
  calls a loop: `+inlined` inlines it into the n-ary form, so `+compile-scc-in` does not compile it
  and the mono run does, `+callee-compiled`) and a RING (3 keys: an arm of a core registered by
  `%fast` called directly under `%bout` / `%spot`, entry `[/mm 4]`); K11 added the escape clause
  `HintGateAt` (the gate itself at such a key, open).  Now the gate is PROVED at every key from the
  record: the hinted run link is threaded (`CompRunHint*.lean`: a call may miss, as at a hint-free
  key) and runs through rings (`runLCHR`), `cu_gate_hint_sccDS` (`CompUnaryHint.lean`).  The
  record's fields on the nomm and the cache (`hint`, `means`, `callees`; and the former `erase`,
  `uniform`) are checked on the real compiler at all 206 keys (`hintcalls.hoon`, `%rec`).
* `inlIs` (N4, 2026-12-04; a field of `GateRestH` here and of `GateRest8`): where every entry of the
  state's `inl.cache` is the model's nomm of its key, the record's `inl` IS the model `inlSt` of the
  state's table.  The binder `∃ inl` of `GateRestAt` stays (it was needed while `GateRest8All` was
  asked at every `PGood6` state: such a state may hold other nomms in `inl.cache`, and there `rest`
  excludes `inl = inlSt ..`); **`gateRestAt_inlSt`** gives the record at `inl := inlSt ..` under the
  clause.
* `GateRestAt` (the record at a key by its hint flag: `GateRest8` at a hint-free key, `GateRestH`
  at a hinted one), `GateRest8All fl Cls W`: ONE record over both halves, asked at the keys `b` of
  the `PGood6` states `st` with `jets-hot = ~` WHERE `W st b` HOLDS (the field `dir` of `GateRest8`
  is `DirOk`, which holds the memo-keyed call since 2026-12-01: `callOkT_of_E` at any key).  The
  top theorem asks it at `W := UnaryRun ArP`, the pairs at which a poke runs the gate (N7,
  2026-12-04).  Until then it was asked at every key of every `PGood6` state, and that was FALSE:
  `PGood6` allows a state whose cache is empty (**`good6_cacheEmpty`**), there the key has no
  `sccs.cache` entry, the gate's own `+scc-of` (in `+inlined`, in `+callee-compiled`) writes one,
  and the field `rest` says `sccs.cache` is unchanged (executed: `tools/hoon/gatesccs.py`).
* **`unaryOut_of_gate8`**: at a hint-free key `+compile-unary` is `finishLUCMR` of the key's nomm
  (`gateRest5Sw_of_8`, `unaryFinish_of_rest5`, on `cu_gate_keyEG`).
* `UnaryOutH`: `UnaryOutR` at the HINTED keys; **`unaryOutH_of_gateH`**: it holds by the record
  (`cu_gate_hint_sccDS`: the pill's `+compile-unary` IS `finishLUR (runLCHR env (snP st.long) true
  ~)`; `Comp.ringsH` gives the `RingSameN` straight of `finishLUCH env.noRing`, both uniform).
* **`unaryOutR_of_gate8`**: `UnaryOutR Ar true` from `GateRest8All` at every pair and `FlagsLoob`.

**`DirOk` on the real compiler** (`tools/hoon/dirokdump.hoon`, 2026-11-30).  The record was first
asked at every HINT-FREE key (`noHint`); that is FALSE at a reached state.  `+fol-loop` turns
`[11 [%memo h] f]` with `h` safe and known (every `~+`: its hint is `[1 0]`) into the direct call
`[%2 [%0 1] [%1 f] [~ b [~ k]]]` with a memo key, and no `%11` stays: a hint-free nomm that is
not `DirOk`.  After `[%full 5 [11 [%memo 1 0] [4 0 1]]]` (any `%full` admits it, `jets-hot` stays
`~`) the root's nomm is that call and `+compile-unary` returns a straight with `%cam` / `%csm`.
The call model has the memo-key case of `+run` since 2026-11-30 (`callDMR`, `callLR`, `callOpR`,
`monoBlocksR` in `Ska/CompRingCall.lean`: `call-op` `?^ key`, `%cam` on an atom key, `%csm` on a
cell key whose `b-ned` is `this`; no tail call; `sof` false), checked against the real compiler
in `Ska/CompMemoCheck.lean`; since 2026-12-01 `DirOk` holds it (the contract classes build
`CallOkT` at any key, `callOkT_of_E`; on a cell key the call reads only `sure.cache`,
`tools/hoon/memomiss.hoon`), and the record is asked again at every hint-free key.  No key had a
`%10` at axis `0` (`ten0dump.hoon`), so the field `dir` is true there.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The ring facts of every bell are state facts** at a `PGood6` state with `jets-hot = ~`:
`call.cole` is a map whose values are rings (the `jets` clause of `PGood`, as P's
`reach_ringVals`), and a ring has no `jets-hot` entry when `jets-hot = ~` (as P's `reach_hotEmpty`). -/
theorem ringAtG_of_good {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {COLE : Noun}
    (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (b' : Bell) : RingAtG COLE st.hot b' := by
  obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, hca, h190⟩ := gateCole_of_good hg
  obtain ⟨cm, h126, -, hvals⟩ := hg.good5.good4.good3.good2.good.jets.1
  have h126' : slot? 126 st.jets = some ca := by rw [hj]; simp [nock_exec]
  obtain rfl : cm = ca := Option.some.inj (h126.symm.trans h126')
  obtain rfl : COLE = cm := Option.some.inj (hcole.symm.trans h190)
  by_cases hx : ∃ v, Get COLE b'.toNoun v
  · obtain ⟨v, hv⟩ := hx
    have hgf := getF_some hca hv
    obtain ⟨r, rfl⟩ := hvals _ _ hv
    have hro : ringOf COLE b' = some r.toNoun := by simp [ringOf, hgf]
    refine ⟨by rw [hro, hgf]; rfl, ?_, fun u _ => by rw [hh]; rfl⟩
    rw [hro]
    show Comp.RingNoun r.toNoun
    simp [Comp.RingNoun, Comp.ringOfNoun_toNoun]
  · exact ringAtG_none (getF_none hca fun v hv => hx ⟨v, hv⟩)

/-- **The direct callees' ring facts are state facts** at a key of a `PGood6` state with
`jets-hot = ~` whose flags start with a loobean (`codeKeys_of_closed`, `ringAtG_of_good`). -/
theorem codeRingAt_of_good {Cls : Straight (TreapMap mugF) → Prop} {fl : Flags} {st : PSt} {b : Bell}
    {e : VarEntry FinMap} {COLE : Noun} {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (hfl : FlagsLoob fl st.long.code) (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) :
    CodeRingAt (envOf (codeNoun fl st.long.code) COLE need sure sof) (codeNoun fl st.long.code) COLE st.hot
      e.nomm :=
  fun b' hb' => ⟨codeKeys_of_closed hg.good5.good4.good3.good2.closed hfl he b' hb', ringAtG_of_good hg hh hcole b', rfl⟩

/-- **`PGood6` allows the empty cache** (N7, 2026-12-04): a `PGood6` state with its cache emptied
is `PGood6`.  Every clause of the invariant on `sccs.cache` (`SccsGoodM`, `SccsIs`, `SccsClosedM`,
`NaryClosedM`) is universal over the ENTRIES, and no clause says that a key of the code table has
one.  So `PGood6` does not exclude a key with no `sccs.cache` entry; at such a state the pill's
`+compile-unary` returns a cache with another `sccs.cache` (`tools/hoon/gatesccs.txt`), which is why
`GateRest8All` takes the class `W`. -/
theorem good6_cacheEmpty {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood6 Cls st) :
    PGood6 Cls { st with cache := emptySt.cache } := by
  have g3 := hg.good5.good4.good3
  have e0 : ∀ {ν : Type} (b : Bell), FinMap.get (Treap.empty : FinMap Bell ν) b = none := fun _ => rfl
  have h3 : PGood3 Cls { st with cache := emptySt.cache } :=
    ⟨⟨⟨g3.good2.good.maps, g3.good2.good.jets, (good_empty Cls).inCls⟩, g3.good2.closed,
      cacheGood_code (good2_empty Cls).cache (fun b e h => absurd ((e0 b).symm.trans h) (by simp))⟩, g3.vars⟩
  exact ⟨⟨good4_long hg.good5.good4 h3 rfl, hg.good5.invB,
    fun b S h => absurd ((e0 b).symm.trans h) (by simp),
    fun b S e c h => absurd ((e0 b).symm.trans h) (by simp), hg.good5.cole⟩, hg.coleDom⟩

/-- **The record of `+compile-unary` at a HINTED key** (K, README Gaps 19 (h); K13, 2026-12-01: one
record, no escape clause): the hinted twin of `GateRest8`.  `csi`, `agree`, `rest`, `dec`, `nmDec`,
`ana`, `table` as there; `hint` the class `HintOkM` of `b`'s nomm in place of `dir`; `callees` over
`hintKeyBells` (the callees whose need the call reads, under hints too: a callee the mono run
compiles itself, a MISS, is its second case); `means`: the trap of every constant `%mean` has a code
entry.  The gate is then `finishLUR (runLCHR env ..)` (`cu_gate_hint_sccDS`: the hinted run through
RINGS, the callees' rings state facts as at a hint-free key), and `Comp.ringsH` (track R2) carries it
to the no-ring reference: the run through rings erases to `finishLUCH env.noRing` (the hinted
`RingEraseU`) and both have uniform rings (read by H's `OptRing`); these were the fields `erase`,
`uniform` until then.  Every
field is checked on the real compiler at the 206 hinted keys of `tools/hoon/hintcalls.hoon`. -/
structure GateRestH (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (NM CA COLE : Noun)
    (env : Comp.CallEnv) (inl : Noun → Option Nomm) (D : Bell → Prop) : Prop where
  /-- the poke's `+compile-scc-in` on `b`'s SCC inside `+compile-unary` (I) -/
  csi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code)
    (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA)
  /-- the invariants at the cache after it (P/I) -/
  agree : AgreeE env (cuRest CA)
  rest : Compiler.RK (sccsNoun st.cache.sccs) inl (cuRest CA)
  dec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA
  /-- **the chain's `inl` is the state's** (N4): where every entry of the state's `inl.cache` is
  the model's nomm of its key (`InlEnt (inlSt ..)`: every reached state, `reachInl_of`), `inl` is
  that model, `inlSt` of the state's table.  At a `PGood6` state that no poke reaches the entries
  of `inl.cache` are arbitrary nomms, `rest` then excludes `inl = Compiler.inlSt ..`, and the record keeps
  its choice of `inl` there -/
  inlIs : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 → inl = Compiler.inlSt st.long.code
  /-- the map `+compile-scc-in` returns decodes (track I23, LEDGER 10.3 F11: until then the field
  `top : TopDecSh`, the data of the top loop, which has no case for a HIT of an SCC of several bells and
  is false there, `Glue.topDecSh_hit_false`; every reader used it for this decode only,
  `nmDec_of_top`; from the gate fact `SccOut` it is `Glue.maps_of_out`, in all three cases) -/
  nmDec : ∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun
  /-- the class of `b`'s nomm (K) -/
  hint : HintOkM e.nomm = true
  /-- the code table (P) -/
  ana : CodeAna (codeNoun fl st.long.code)
  /-- the trap of every constant `%mean` has a code entry (P) -/
  means : ∀ b' ∈ meanBells e.nomm, ∃ c, Compiler.codeOf (codeNoun fl st.long.code) b' = some c
  /-- the table of callees (A, I, K) -/
  table : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
    ∀ b', D b' → CalleeHSDSw env (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      (codeNoun fl st.long.code) st.jets (callsNoun st.long) st.hot inl ht D b'
  /-- each callee whose need the call reads, under hints too (`hintKeyBells`), readable at the
  start or outside, in `D`, with a need (P/I) -/
  callees : ∀ b' ∈ hintKeyBells e.nomm, AnyCalleeH env (FinMap.setNoun (sccSet st.long.code b)) D
    (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long))
      st.hot NM)
    (cuRest CA) b'

/-- **The record of `+compile-unary` at a key, by its hint flag** (`e.nomm.noHint`): `GateRest8`
at a hint-free key, its hinted twin `GateRestH` at a hinted one (no escape clause since K13). -/
def GateRestAt (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (NM CA COLE : Noun)
    (env : Comp.CallEnv) : Bool → Prop
  | true => ∃ (inl : Noun → Option Nomm) (D : Bell → Prop), GateRest8 fl st b e NM CA COLE env inl D
  | false => ∃ (inl : Noun → Option Nomm) (D : Bell → Prop), GateRestH fl st b e NM CA COLE env inl D

/-- **Where the state clause of `inl.cache` holds, the record is at `inl := inlSt ..`** (N4): the
record's own `inl` is then the model of `+inlined` on the state's table (`inlIs`), so `rest` and
`table` read the state and no longer a chosen function.  The clause holds at every reached state
(`reachInl_of`, `Glue/PokeDireReach.lean`). -/
theorem gateRestAt_inlSt {fl : Flags} {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {env : Comp.CallEnv} {h : Bool} (H : GateRestAt fl st b e NM CA COLE env h)
    (hI : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1) :
    (h = true → ∃ D, GateRest8 fl st b e NM CA COLE env (Compiler.inlSt st.long.code) D) ∧
    (h = false → ∃ D, GateRestH fl st b e NM CA COLE env (Compiler.inlSt st.long.code) D) := by
  cases h
  · obtain ⟨inl, D, H⟩ := H
    refine ⟨fun h' => ?_, fun _ => ⟨D, H.inlIs hI ▸ H⟩⟩
    cases h'
  · obtain ⟨inl, D, H⟩ := H
    refine ⟨fun _ => ⟨D, H.inlIs hI ▸ H⟩, fun h' => ?_⟩
    cases h'

/-- **The record of `+compile-unary` asked at the keys `b` of the `PGood6` states `st` with
`jets-hot = ~` where `W st b` holds** (K; the class `W` since N7, 2026-12-04), both halves
(`GateRestAt` at the key's hint flag), at the `COLE` of the state's jets and an `env` of the samples.

THE CLASS.  The top theorem asks it at `W := UnaryRun ArP` (`Glue/Assemble16.lean`): `st` is a
reached state, or the state of a `%full` after `+ska-poke` from one with `b` its root, in both cases
after `+scc-of b` wrote its `sccs`: the pairs at which the pokes run the gate, and the only ones
at which a consumer opens the record (`direPokeAt`, `fullPokeAt`, `fullStep9`, `rootAnswers17`,
`answers17`).  At `W := fun _ _ => True` (the form until N7) the statement is FALSE: the record's
`rest` says the cache after the gate has the state's `sccs.cache`, and at a `PGood6` state where
the key has no `sccs.cache` entry (`good6_cacheEmpty`) the gate writes entries
(`tools/hoon/gatesccs.py`: after `[%full 0 fc]` and with the empty cache, the gate at the root
returns one entry where there was none).  At a `UnaryRun` pair the key has its entry, and on 95
gates of four corpora `sccs.cache` is kept at every one. -/
def GateRest8All (fl : Flags) (Cls : Straight (TreapMap mugF) → Prop) (W : PSt → Bell → Prop) : Prop :=
  ∀ st b e COLE, W st b → PGood6 Cls st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      GateRestAt fl st b e NM CA COLE (envOf (codeNoun fl st.long.code) COLE need sure sof) e.nomm.noHint

/-- **The pill's `+compile-unary` at a hint-free key of a `PGood6` state with `jets-hot = ~` is
`finishLUCMR` of the key's nomm** under the `env` of the record (rings included, no field on
them: `codeRingAt_of_good`), where the class `W` of the record holds. -/
theorem unaryOut_of_gate8 {Ar : ArmsP} {W : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal W) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} (hw : W st b) (hg : PGood6 OptTotal st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (hd : e.nomm.noHint = true) {s : Straight (TreapMap mugF)}
    {n : FinMap Bell (Straight (TreapMap mugF))} {c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some ((s, n), c')) :
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some s := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hw hg hh he hcole
  rw [hd] at H
  obtain ⟨inl, D', H⟩ := H
  have H5 := gateRest5_of_Sw hg.good5
    (gateRest5Sw_of_8 he hcole (codeRingAt_of_good hg hh (hFL st hg) he hcole) H)
  obtain ⟨-, CA', hn⟩ := unaryFinish_of_rest5 hg.good5 H5
  refine ⟨COLE, need, sure, sof, hcole, ?_⟩
  rw [hUA] at hr
  unfold compileUnaryP at hr
  split at hr
  · rename_i hx
    have hspec : nock (C cuGB (C (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
        (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) compK)) cuGB =
        some (cuResNoun (Classical.choose hx)) := Classical.choose_spec hx
    rw [Option.some.inj hr, hn] at hspec
    obtain ⟨s', hs', e'⟩ := Option.map_eq_some_iff.1 hspec
    simp only [cuResNoun, Noun.cell.injEq] at e'
    rw [hs', straight_toNoun_inj e'.1.1]
  · cases hr

/-- **`UnaryOutR` at the hinted keys** (K, open): the hinted twin of the record, `finishLUCH`
with the rings dropped, up to rings, where the class `W` holds (`UnaryOutR` is it at every pair). -/
def UnaryOutH (Ar : ArmsP) (hz : Bool) (W : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, W st b → PGood6 OptTotal st → (hz = true → st.hot = A 0) →
    FinMap.get st.long.code b = some e → e.nomm.noHint = false →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
        Comp.finishLUCH (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing (snP st.long)
          e.nomm = some s'

/-- **`UnaryOutH` from the record at the hinted keys**: there the pill's `+compile-unary` IS
`finishLUR (runLCHR env (snP st.long) true ~)` of the key's nomm (`cu_gate_hint_sccDS`: threaded, a
callee may miss, a callee may have a ring; the callees' rings are state facts, `ringAtG_of_good`),
and `Comp.ringsH` (the former fields `erase`, `uniform`) carries it to `finishLUCH env.noRing`. -/
theorem unaryOutH_of_gateH {Ar : ArmsP} {W : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal W) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code) :
    UnaryOutH Ar true W := by
  intro st b e r hw hg hh he hd hr
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hw hg (hh rfl) he hcole
  rw [hd] at H
  obtain ⟨inl, D, H⟩ := H
  obtain ⟨hgot, hv⟩ := gateGot_of_key flagsOf st b e he
  obtain ⟨ht, hR, hS⟩ := heights_good5 hg.good5
  obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg.good5.good4.good3
  obtain ⟨CA', -, -, -, -, hn⟩ := cu_gate_hint_sccDS b.toNoun (FinMap.setNoun (sccSet st.long.code b))
    (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE
    (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
    (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) inl e.nomm ht D hgot hv hcole H.csi H.agree H.rest
    H.dec H.hint (envOf_from _ _ need sure sof)
    (fun b' hb' => ⟨codeInfos_of_closed hg.good5.good4.good3.good2.closed (hFL st hg) he b'
      (hintBells_sub_infos _ _ hb'), ringAtG_of_good hg (hh rfl) hcole b', rfl⟩)
    H.means H.ana hsg hcj hS (fun b' hD => calleeHSDS_of_Sw hsg hS (H.table ht hR hS b' hD)) H.callees
  obtain ⟨⟨s, n⟩, c'⟩ := r
  rw [hUA] at hr
  unfold compileUnaryP at hr
  split at hr
  · rename_i hx
    have hspec : nock (C cuGB (C (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
        (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) compK)) cuGB =
        some (cuResNoun (Classical.choose hx)) := Classical.choose_spec hx
    rw [Option.some.inj hr, hn] at hspec
    obtain ⟨s', hs', e'⟩ := Option.map_eq_some_iff.1 hspec
    simp only [cuResNoun, Noun.cell.injEq] at e'
    have hss : s' = s := straight_toNoun_inj e'.1.1
    subst hss
    have hR := Comp.ringsH (S := CSet) keysCongr_treap (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      (sfSnd (codeNoun flagsOf st.long.code)) e.nomm
    obtain ⟨s0, hs0, hsame⟩ := ringRel_some hR.1 hs'
    exact ⟨COLE, need, sure, sof, hcole, s0, hsame, ringUniform_of_ok (hR.2.1 s' hs'),
      ringUniform_of_ok (hR.2.2 s0 hs0), hs0⟩
  · cases hr

/-- **`UnaryOutR Ar true` from the record `GateRest8All` AT EVERY PAIR** (the hint-free keys by
`unaryOut_of_gate8`, the hinted keys by `unaryOutH_of_gateH`) and `FlagsLoob` at every `PGood6`
state (P).  `UnaryOutR` (`Assemble16.lean`) speaks of every key of every `PGood6` state, so this
takes the record at `W := fun _ _ => True`, the form that the pill refutes (see `GateRest8All`):
it is kept as the instance of the two lemmas above and has no user (the assembly takes
`UnaryOutD` at the `UnaryRun` pairs, `unaryOutD_of_gate`). -/
theorem unaryOutR_of_gate8 {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal fun _ _ => True)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
 : UnaryOutR Ar true := by
  intro st b e r hg hh he hr
  cases hd : e.nomm.noHint
  · obtain ⟨COLE, need, sure, sof, hcole, h⟩ := unaryOutH_of_gateH hUA hGR hFL st b e r trivial hg hh he hd hr
    exact ⟨COLE, need, sure, sof, hcole, (fun h' => by cases h'), fun _ => h⟩
  · obtain ⟨⟨s, n⟩, c'⟩ := r
    obtain ⟨COLE, need, sure, sof, hcole, h⟩ := unaryOut_of_gate8 hUA hGR hFL trivial hg (hh rfl) he hd hr
    exact ⟨COLE, need, sure, sof, hcole, fun _ => h, (fun h' => by cases h')⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#print axioms Glue.gateRestAt_inlSt
#check @Formalization.SkaModel.Glue.good6_cacheEmpty
#check @Formalization.SkaModel.Glue.GateRest8All
#print axioms Formalization.SkaModel.Glue.good6_cacheEmpty
