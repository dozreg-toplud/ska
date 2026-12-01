import lemmas.Glue.Assemble16
import lemmas.Compiler.CompMonoLinkRing
import lemmas.Compiler.CompUnaryHint

/-!
# `+compile-unary` against the ring model from the record `GateRest8` (track K, README Gaps 19 (h))

`UnaryOutR Ar true` (`Assemble16.lean`; through `unaryAtR_of` it is the leaf
`CompLeaves16.unaryAt` of `gap17`) asks, at a key of a `PGood6` state with `jets-hot = ~`, that
the pill's `+compile-unary` IS `finishLUCMR (envOf CODE COLE ..)` of a hint-free key's nomm, and
the hinted twin at a hinted key.  Here the hint-free half, from a record with NO field on rings:

* **`codeRingAt_of_good`**: the direct callees' ring facts `CodeRingAt` are state facts: the
  table is closed with loobean flags (`codeKeys_of_closed`, `FlagsLoob`), `call.cole` is a map
  whose values are rings (the `jets` clause of `PGood`, as P's `reach_ringVals`), and a ring has no
  `jets-hot` entry when `jets-hot = ~` (as P's `reach_hotEmpty`).
* `GateRestH`: the record at a HINTED key (2026-12-01): the class `HintOkM` with its direct calls'
  `CallOk` at the start (no miss) at `env.noRing`, and `RingUniform` of the result.  The ring fact
  the hinted gate needs is `CallOk`'s: every direct callee of the key (under hints too) has the
  `call.cole` entry `~` (`CallNounM.cole`); a callee with a ring needs a hinted run with rings and
  `RingEraseU`'s hinted twin.  **`calls` on the real compiler** (`tools/hoon/hintcalls.hoon`,
  K11): at 206 hinted keys of 21 pokes it holds at 198 and FAILS at 8: a MISS (5 keys:
  `[%full 5 [11 %bout (cn 15)]]` and the `%spot`, `%12`, `%mean` and unused-product twins, `cn n` a
  call of a non-recursive arm that calls a loop: `+inlined` inlines it into the n-ary form, so
  `+compile-scc-in` does not compile it and the mono run does, `+callee-compiled`), and a RING (3
  keys: an arm of a core registered by `%fast` called directly under `%bout` / `%spot`, entry
  `[/mm 4]`; its need is read-only there).  So `GateRestH` is asked only where it holds.
* `HintGateAt`: the hinted gate at one key (`UnaryOutH` there).  `GateRestAt` (the record at a
  key by its hint flag: `GateRest8` at a hint-free key, `GateRestH` or `HintGateAt` at a hinted
  one: the second, open, is what a miss or a ring key asks), `GateRest8All`: ONE record over both
  halves, asked at every key of a `PGood6`
  state with `jets-hot = ~` (the field `dir` of `GateRest8` is `DirOk`, which holds the memo-keyed
  call since 2026-12-01: `callOkT_of_E` at any key).
* **`unaryOut_of_gate8`**: at a hint-free key `+compile-unary` is `finishLUCMR` of the key's nomm
  (`gateRest5Sw_of_8`, `unaryFinish_of_rest5`, on `cu_gate_dirEG`).
* `UnaryOutH`: `UnaryOutR` at the HINTED keys; **`unaryOutH_of_gateH`**: it holds by the record
  (`cu_gate_hintM`: the pill's `+compile-unary` IS `finishLUCH env.noRing (snP st.long)`, so
  `RingSameN` is equality).
* **`unaryOutR_of_gate8`**: `UnaryOutR Ar true` from `GateRest8All` and `FlagsLoob`.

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

/-- **The direct callees' ring facts are state facts** at a key of a `PGood6` state with
`jets-hot = ~` whose flags start with a loobean. -/
theorem codeRingAt_of_good {Cls : Straight (TreapMap mugF) → Prop} {fl : Flags} {st : PSt} {b : Bell}
    {e : VarEntry FinMap} {COLE : Noun} {need : Bell → Option NeedOrd} {sure : Bell → NeedOrd}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (hfl : FlagsLoob fl st.long.code) (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) :
    CodeRingAt (envOf (codeNoun fl st.long.code) COLE need sure sof) (codeNoun fl st.long.code) COLE st.hot
      e.nomm := by
  obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, hca, h190⟩ := gateCole_of_good hg
  obtain ⟨cm, h126, -, hvals⟩ := hg.good5.good4.good3.good2.good.jets.1
  have h126' : slot? 126 st.jets = some ca := by rw [hj]; simp [nock_exec]
  obtain rfl : cm = ca := Option.some.inj (h126.symm.trans h126')
  obtain rfl : COLE = cm := Option.some.inj (hcole.symm.trans h190)
  intro b' hb'
  refine ⟨codeKeys_of_closed hg.good5.good4.good3.good2.closed hfl he b' hb', ?_, rfl⟩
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

/-- **The record of `+compile-unary` at a HINTED key** (K, README Gaps 19 (h)): the pill's
`+compile-scc-in` on `b`'s SCC (`csi`, as `GateRest8.csi`), the rest predicate `E` at the cache it
leaves (`start`), the class `HintOkM` of `b`'s nomm (`hint`), the code table (`ana`), `CallOk` of
every direct call at `env.noRing` (`calls`: read-only need and sure, the `call.cole` entry `~`),
and the rings of the result uniform (`uniform`, read by H's `OptRing`).  FALSE at a hinted key
with a direct callee that has a ring or that the mono run compiles itself
(`tools/hoon/hintcalls.hoon`): `GateRestAt` asks `HintGateAt` there instead. -/
structure GateRestH (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (NM CA : Noun)
    (env : Comp.CallEnv) (E : GenRest → Prop) : Prop where
  csi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code)
    (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA)
  start : E (cuRest CA)
  hint : HintOkM e.nomm = true
  ana : CodeAna (codeNoun fl st.long.code)
  calls : HintCallsM env.noRing (codeNoun fl st.long.code)
    (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long))
      st.hot NM) E Option.none e.nomm
  uniform : ∀ s : Straight (TreapMap mugF),
    Comp.finishLUCH (S := CSet) env.noRing (sfSnd (codeNoun fl st.long.code)) e.nomm = some s → RingUniform s

/-- **The hinted gate at one key** (what `UnaryOutH` asks there): the pill's `+compile-unary` at
`b` is `finishLUCH env.noRing` of the key's nomm, up to rings, both with uniform rings.  Checked on
the real compiler at all 206 hinted keys of `tools/hoon/hintcalls.hoon` (K12, `%gate`), the 5 miss
and 3 ring keys included: the real straight erased of rings is `+compile-unary`'s at `call.cole ~`
and the cache the real run left, where `calls` holds (so it is `finishLUCH env.noRing` by
`cu_gate_hintM`), with one ring per callee. -/
def HintGateAt (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (env : Comp.CallEnv) : Prop :=
  ∀ r, compileUnaryP fl b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
      Comp.finishLUCH (S := CSet) env.noRing (sfSnd (codeNoun fl st.long.code)) e.nomm = some s'

/-- **The record of `+compile-unary` at a key, by its hint flag** (`e.nomm.noHint`): `GateRest8`
at a hint-free key; at a hinted one `GateRestH`, or, where its `calls` fails on the real compiler
(a direct callee with a ring, or one the mono run compiles itself: `tools/hoon/hintcalls.hoon`),
the hinted gate itself (`HintGateAt`, open there). -/
def GateRestAt (fl : Flags) (st : PSt) (b : Bell) (e : VarEntry FinMap) (NM CA COLE : Noun)
    (env : Comp.CallEnv) : Bool → Prop
  | true => ∃ (inl : Noun → Option Nomm) (D : Bell → Prop), GateRest8 fl st b e NM CA COLE env inl D
  | false => (∃ E : GenRest → Prop, GateRestH fl st b e NM CA env E) ∨ HintGateAt fl st b e env

/-- **The record of `+compile-unary` asked at every key of a `PGood6` state with `jets-hot = ~`**
(K), both halves (`GateRestAt` at the key's hint flag), at the `COLE` of the state's jets and an
`env` of the samples. -/
def GateRest8All (fl : Flags) (Cls : Straight (TreapMap mugF) → Prop) : Prop :=
  ∀ st b e COLE, PGood6 Cls st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      GateRestAt fl st b e NM CA COLE (envOf (codeNoun fl st.long.code) COLE need sure sof) e.nomm.noHint

/-- **The pill's `+compile-unary` at a hint-free key of a `PGood6` state with `jets-hot = ~` is
`finishLUCMR` of the key's nomm** under the `env` of the record (rings included, no field on
them: `codeRingAt_of_good`). -/
theorem unaryOut_of_gate8 {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} (hg : PGood6 OptTotal st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (hd : e.nomm.noHint = true) {s : Straight (TreapMap mugF)}
    {n : FinMap Bell (Straight (TreapMap mugF))} {c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some ((s, n), c')) :
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some s := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hg hh he hcole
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
with the rings dropped, up to rings. -/
def UnaryOutH (Ar : ArmsP) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) →
    FinMap.get st.long.code b = some e → e.nomm.noHint = false →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
        Comp.finishLUCH (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing (snP st.long)
          e.nomm = some s'

/-- **`UnaryOutH` from the record at the hinted keys**: there the pill's `+compile-unary` IS
`finishLUCH env.noRing (snP st.long)` of the key's nomm (`cu_gate_hintM`), so `RingSameN` is
`ringSameN_refl`. -/
theorem unaryOutH_of_gateH {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal) : UnaryOutH Ar true := by
  intro st b e r hg hh he hd hr
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hg (hh rfl) he hcole
  rw [hd] at H
  rcases H with ⟨E, H⟩ | H
  rotate_left
  · rw [hUA] at hr
    exact ⟨COLE, need, sure, sof, hcole, H r hr⟩
  obtain ⟨hgot, hv⟩ := gateGot_of_key flagsOf st b e he
  have hn := cu_gate_hintM b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
    (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache) NM CA _
    (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing e.nomm hgot hv H.csi E H.start H.hint H.ana
    H.calls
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
    exact ⟨COLE, need, sure, sof, hcole, s', ringSameN_refl _, H.uniform s' hs', H.uniform s' hs', hs'⟩
  · cases hr

/-- **`UnaryOutR Ar true` from the record `GateRest8All`** (the hint-free keys by
`unaryOut_of_gate8`, the hinted keys by `unaryOutH_of_gateH`) and `FlagsLoob` at every `PGood6`
state (P). -/
theorem unaryOutR_of_gate8 {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
 : UnaryOutR Ar true := by
  intro st b e r hg hh he hr
  cases hd : e.nomm.noHint
  · obtain ⟨COLE, need, sure, sof, hcole, h⟩ := unaryOutH_of_gateH hUA hGR st b e r hg hh he hd hr
    exact ⟨COLE, need, sure, sof, hcole, (fun h' => by cases h'), fun _ => h⟩
  · obtain ⟨⟨s, n⟩, c'⟩ := r
    obtain ⟨COLE, need, sure, sof, hcole, h⟩ := unaryOut_of_gate8 hUA hGR hFL hg (hh rfl) he hd hr
    exact ⟨COLE, need, sure, sof, hcole, fun _ => h, (fun h' => by cases h')⟩

end Glue
end SkaModel
end Formalization
