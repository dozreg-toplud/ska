import lemmas.Glue.Assemble16
import lemmas.Compiler.CompMonoLinkRing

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
* `GateRest8All`: the record `GateRest8` (`CompMonoLinkTop6.lean`) asked at every key of a
  `PGood6` state with `jets-hot = ~` whose nomm is `DirOk` (its field `dir`).
* **`unaryOut_of_gate8`**: there `+compile-unary` is `finishLUCMR` of the key's nomm
  (`gateRest5Sw_of_8`, `unaryFinish_of_rest5`, on `cu_gate_dirEG`).
* `UnaryOutH`: `UnaryOutR` at the keys whose nomm is NOT `DirOk` (open);
  **`unaryOutR_of_gate8`**: `UnaryOutR Ar true` from `GateRest8All`, `FlagsLoob` and `UnaryOutH`.

**`DirOk` on the real compiler** (`tools/hoon/dirokdump.hoon`, 2026-11-30).  The record was first
asked at every HINT-FREE key (`noHint`); that is FALSE at a reached state.  `+fol-loop` turns
`[11 [%memo h] f]` with `h` safe and known (every `~+`: its hint is `[1 0]`) into the direct call
`[%2 [%0 1] [%1 f] [~ b [~ k]]]` with a memo key, and no `%11` stays: a hint-free nomm that is
not `DirOk`.  After `[%full 5 [11 [%memo 1 0] [4 0 1]]]` (any `%full` admits it, `jets-hot` stays
`~`) the root's nomm is that call, `+compile-unary` returns a straight with `%cam` / `%csm`, and
the model gives `none` (**`finishLUCMR_memo_none`**: `callDMR` has no memo-key case, only the
dropped call).  So the hint-free half of `UnaryOutR` is false there too, until the call model
gets the memo-key case of `+run` (`call-op` `?^ key`: `%cam` on an atom key, `%csm` on a cell key
whose `b-ned` is `this`; no tail call; `sof` false); `DirOk` can be widened in place only then.
No key had a `%10` at axis `0` (`ten0dump.hoon`).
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

/-- **The model has no memo-keyed call**: a direct call with a memo key, not dropped (the goal
of the top is `%done`), is `none` under every `env` (`callDMR`'s `| _, _ => none`), where the pill
emits `%cam` / `%csm` (`tools/hoon/dirokdump.hoon`). -/
theorem finishLUCMR_memo_none (env : Comp.CallEnv) (p q : Nomm) (b : Bell) (k : Noun) :
    Comp.finishLUCMR (S := CSet) (Map := TreapMap mugF) env (Nomm.n2 p q (some (b, some k))) = none := by
  unfold Comp.finishLUCMR
  simp only [Comp.runLCMR, Comp.callLMR, Comp.callDMR]
  cases env.need b <;> rfl

/-- **The record `GateRest8` asked at every key of a `PGood6` state with `jets-hot = ~` whose
nomm is `DirOk`** (K), at the `COLE` of the state's jets and an `env` of the samples.  Not at
every hint-free key: a memo-keyed call is hint-free and not `DirOk` (`finishLUCMR_memo_none`). -/
def GateRest8All (fl : Flags) (Cls : Straight (TreapMap mugF) → Prop) : Prop :=
  ∀ st b e COLE, PGood6 Cls st → st.hot = A 0 → FinMap.get st.long.code b = some e → DirOk e.nomm = true →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (inl : Noun → Option Nomm) (D : Bell → Prop),
      GateRest8 fl st b e NM CA COLE (envOf (codeNoun fl st.long.code) COLE need sure sof) inl D

/-- **The pill's `+compile-unary` at a `DirOk` key of a `PGood6` state with `jets-hot = ~` is
`finishLUCMR` of the key's nomm** under the `env` of the record (rings included, no field on
them: `codeRingAt_of_good`). -/
theorem unaryOut_of_gate8 {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} (hg : PGood6 OptTotal st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (hd : DirOk e.nomm = true) {s : Straight (TreapMap mugF)}
    {n : FinMap Bell (Straight (TreapMap mugF))} {c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some ((s, n), c')) :
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some s := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, inl, D', H⟩ := hGR st b e COLE hg hh he hd hcole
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

/-- **`UnaryOutR` at the keys whose nomm is not `DirOk`** (K, open): the hinted keys (the hinted
twin of the record: `finishLUCH` with the rings dropped) and the hint-free keys with a memo-keyed
call, where it is FALSE until the call model has the memo-key case (`finishLUCMR_memo_none`,
`tools/hoon/dirokdump.hoon`). -/
def UnaryOutH (Ar : ArmsP) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) →
    FinMap.get st.long.code b = some e → DirOk e.nomm = false →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      (e.nomm.noHint = true →
        Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some r.1.1) ∧
      (e.nomm.noHint = false → ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
        Comp.finishLUCH (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing (snP st.long)
          e.nomm = some s')

/-- **`UnaryOutR Ar true` from the record `GateRest8All`** (the `DirOk` keys,
`unaryOut_of_gate8`), `FlagsLoob` at every `PGood6` state (P), and the rest `UnaryOutH`. -/
theorem unaryOutR_of_gate8 {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hH : UnaryOutH Ar true) : UnaryOutR Ar true := by
  intro st b e r hg hh he hr
  cases hd : DirOk e.nomm
  · exact hH st b e r hg hh he hd hr
  · obtain ⟨⟨s, n⟩, c'⟩ := r
    obtain ⟨COLE, need, sure, sof, hcole, h⟩ := unaryOut_of_gate8 hUA hGR hFL hg (hh rfl) he hd hr
    have hnh := dirOk_noHint _ hd
    exact ⟨COLE, need, sure, sof, hcole, fun _ => h, fun h' => absurd (hnh.symm.trans h') (by decide)⟩

end Glue
end SkaModel
end Formalization
