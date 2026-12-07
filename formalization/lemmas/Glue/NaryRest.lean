import lemmas.Glue.AgreeReach
import lemmas.Glue.Answers17

/-!
# `NaryReturns` as a theorem from `RestAll` (track T1b, 2026-12-07)

The field `naryReturns` of `LinkedLeft` (`Glue/Linked17.lean`) asks `NaryReturns ArP (refS (DOf
tabOf)) (TabReach ArP)`: where the reference has an n-ary form at an `Rd17` pair and `nary.cache`
has no entry, the pill's `+compile-scc` returns on the SCC `+scc-of` gave, and its map holds the
bell.  It is ASSEMBLY from the field `rest` (`RestAll (FinRest F) (UnaryRun ArP)`) and the hypothesis `hD`
of the top (track T1, report section 3.2), in five steps:

1. `mid_of_rd`: after `+scc-of` at an `Rd14` pair the SCC is the key's (`q.1 = sccSet ..`) and the
   state is `PGood6` (`dire_mid` at a reached state, `mid_key` / `good6_mid` at the mid state of
   `%full`; the block `key` of `answers17`, cut out here), and the pair is a `UnaryRun` pair
   (`unaryRun_of_rd`).
2. `key_of_refS`: a form of `refS` at either mode is at a key of the table (`refS_key` is the mode
   `true`).
3. `call.cole` (`gateCole_of_good`), `FinRest` and the leaf `callees` from `rest` at the
   `UnaryRun` pair, its two state facts `inl0`, `agree0` by `agree0_of_run`.
4. `sccRet_of_left` (`Glue/SccFinalTab.lean`, the middle of `sccFinal_of_m2`): the gate
   `+compile-scc-in` RETURNS on the SCC, with `KIn M k` at every member.
5. `compileScc_of_ret`: the decode.  The returned `nary.cache` and map are nouns of model maps
   (`strMap_of_pairs`: their pairs are old pairs or `FinW`), the returned cache the noun of a model
   cache (`cacheNoun_of_dec`), so `compileSccP` answers (`cscG_iff`), and its map holds every
   member (`FinMap.get_toNoun`).

**`naryReturns_of_rest`**: `NaryReturns ArP (refS (DOf tabOf)) W` at every `W`, from `hD`, `rest`
and the two theorems `spRestReach17`, `frameGood17` (passed in, as to `fin_of_rest`: the file sits
below `Glue/Linked17.lean`).  No premise of its own.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **Step 1: the state after `+scc-of` at an `Rd14` pair** (the block `key` of `answers17`): the
SCC `+scc-of` returns is the key's, and the state with the new `sccs.cache` is `PGood6`. -/
theorem mid_of_rd {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hrd : Rd14 Ar st b)
    (he : FinMap.get st.long.code b = some e) (hq : Ar.sccOf b st.long st.cache.sccs = some q) :
    q.1 = sccSet st.long.code b ∧ PGood6 OptTotal { st with cache := { st.cache with sccs := q.2 } } := by
  rcases hrd.2 with ⟨-, hg⟩ | ⟨st0, s0, f0, r, ⟨-, hg⟩, e1, rfl, rfl⟩
  · exact dire_mid hR.sccOf hg he hq
  · have hK := skaKeeps_of_armP Ar hR.skaPoke jetsOfGood_P
    exact ⟨(mid_key hR.skaPoke hR.sccOf st0 s0 f0 hg.good5 r e1 q hq).2,
      good6_mid hR.skaPoke hK (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
        st0 s0 f0 hg r e1 q hq⟩

/-- **Step 2: the forms of `refS` are at keys of the table, at either mode** (`refS_key` is the mode
`true`): `refR` and `softR` both bind `realOf L.code b`. -/
theorem key_of_refS {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {m : Bool} {s : Straight (TreapMap mugF)} (hs : refS D L j h b m = some s) :
    ∃ e, FinMap.get L.code b = some e := by
  cases e : Treap.get L.code b with
  | some v => exact ⟨v, e⟩
  | none =>
    exfalso
    have hr : realOf L.code b = none := by simp [realOf, e]
    have h1 : softR D L j h b m = none := by
      unfold softR
      cases m <;> simp only [if_true, Bool.false_eq_true, if_false]
      cases b.less <;> simp [hr]
    have h2 : refR D L j h b m = none := by
      show refDHR CSet D snP L j h b m = none
      unfold refDHR
      cases m <;> simp only [if_true, Bool.false_eq_true, if_false, hr, Option.bind_none]
      cases b.less <;> simp
    unfold refS at hs
    rw [h1, h2] at hs
    split at hs <;> cases hs

/-- **Step 5: the decode of the gate's return at a kind `nestKindOf`**: where `+compile-scc-in`
returns on the sample of the cache `c0` (`SccRet` at the kind whose `nary` and `mono` are those of
`c0`), the pill's `+compile-scc` read back answers, and its map holds every member of the SCC.  The
returned `nary.cache` is a map (`AgreeE`) whose pairs are old pairs or `FinW`, so the noun of a model
map, and so is the returned map (its pairs are pairs of that `nary.cache`); the returned cache is
the noun of a model cache (`cacheNoun_of_dec`). -/
theorem compileScc_of_ret {F : FinData} {st0 st : PSt} {SC : FinMap Bell (FinMap Bell Unit)}
    {inl : Noun → Option Nomm} {env : Comp.CallEnv} {sc : FinMap Bell Unit}
    {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (h : SccRet (Compiler.RKD (sccsNoun SC) (nestKindOf F st0 (c0.nary.toNoun Straight.toNoun)
      (c0.mono.toNoun Straight.toNoun)) inl (fun _ => False)) env st sc c0) :
    ∃ r, compileSccP flagsOf sc st.long st.jets st.hot c0 = some r ∧
      ∀ b, FinMap.get sc b = some () → ∃ x, Treap.get r.1 b = some x := by
  obtain ⟨M, CA', hn, hR, hA, hmem, hmM, hsub⟩ := h
  have hRI := hR.1.1.1
  obtain ⟨NR, REST, hc, hw⟩ := hR.2
  have hc' : CA' = C NR (C (c0.mono.toNoun Straight.toNoun) REST) := hc
  subst hc'
  have hNR : IsMap mugF NR := by
    obtain ⟨-, NR1, MO, SC1, INL, SU, hc1, hNR, -, -, -⟩ := hA
    have hc1' : C NR (C (c0.mono.toNoun Straight.toNoun) REST) = cacheN NR1 MO SC1 INL SU := hc1
    simp only [cacheN, Noun.cell.injEq] at hc1'
    obtain ⟨rfl, -⟩ := hc1'
    exact hNR
  have hpairs : ∀ k v, Get NR k v →
      ∃ (b : Bell) (s : Straight (TreapMap mugF)), k = b.toNoun ∧ v = s.toNoun := fun k v hg => by
    rcases hw k v hg with h1 | ⟨b', -, -, -, -, -, -, s, hk', hv', -⟩
    · obtain ⟨b', s, -, hk', hv'⟩ := (FinMap.get_toNoun _ _ _ _).1 h1
      exact ⟨b', s, hk', hv'⟩
    · exact ⟨b', s, hk', hv'⟩
  obtain ⟨mR, rfl⟩ := strMap_of_pairs hNR hpairs
  obtain ⟨mM, rfl⟩ := strMap_of_pairs hmM fun k v hg => by
    obtain ⟨NU, hNU, hgu⟩ := hsub k v hg
    have e2 : NU = mR.toNoun Straight.toNoun := by simpa [nock_exec] using hNU.symm
    exact hpairs k v (e2 ▸ hgu)
  obtain ⟨c, hcn⟩ := cacheNoun_of_dec (m0 := c0.mono) ⟨by simp [nock_exec], mR, by simp [nock_exec]⟩ hRI
  rw [hcn] at hn
  have hg := (cscG_iff _ _ _ _ _ _).2 hn
  have hx : ∃ r, cscG (cscSam (FinMap.setNoun sc) (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))
      st.hot (cacheNoun c0)) = some (cscResNoun r) := ⟨(mM, c), hg⟩
  refine ⟨Classical.choose hx, by unfold compileSccP; rw [dif_pos hx], fun b hb => ?_⟩
  have e := (Classical.choose_spec hx).symm.trans hg
  simp only [cscResNoun, Option.some.injEq, Noun.cell.injEq] at e
  obtain ⟨v, hv⟩ := hmem b.toNoun ((mem_tapList_set (FinMap.isSet_setNoun sc) _).2 ((FinMap.has_setNoun sc _).2
    ⟨b, hb, rfl⟩))
  rw [← e.1] at hv
  obtain ⟨k, s, h1, hk, -⟩ := (FinMap.get_toNoun _ _ _ _).1 hv
  obtain rfl := TKey.enc_inj _ _ (show TKey.enc b = TKey.enc k from hk)
  exact ⟨s, h1⟩

/-- **`NaryReturns` IS A THEOREM** (track T1b; BESIDE the top): at every `W`, from the hypothesis
`hD` of the top and the field `rest` of `LinkedLeft`, with `hS`, `hFr` the theorems
`spRestReach17`, `frameGood17`.  At an `Rd17` pair with a `refS` form at `false` (so a key,
`key_of_refS`), the state after `+scc-of` is a `PGood6` `UnaryRun` state whose SCC is the key's
(`mid_of_rd`, `unaryRun_of_rd`); `rest` there gives `FinRest` at the state's `call.cole`, and
`agree0_of_run` its two state facts; `sccRet_of_left` gives the gate's return, `compileScc_of_ret`
decodes it. -/
theorem naryReturns_of_rest {F : FinData} {W : LongB FinMap → Prop} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP tabOf) (hP : RestAll (FinRest F) (UnaryRun ArP)) : NaryReturns ArP (refS (DOf tabOf)) W := by
  intro st b s q _ hrd _ hr hq _
  obtain ⟨e, he⟩ := key_of_refS hr
  obtain ⟨hq1, hg6⟩ := mid_of_rd route17 hrd.1 he hq
  have hw : UnaryRun ArP { st with cache := { st.cache with sccs := q.2 } } b := unaryRun_of_rd hrd.1 hq
  obtain ⟨-, -, -, -, -, ca, -, -, -, h190⟩ := gateCole_of_good hg6
  obtain ⟨sof, lr, -⟩ := hP _ b e hw hg6 hrd.2 he ca h190
  obtain ⟨hI, hA⟩ := agree0_of_run hD hS hFr hP hw
  have lf : FinLeft F { st with cache := { st.cache with sccs := q.2 } } q.2 ca sof :=
    { lr with inl0 := hI, agree0 := hA ca sof }
  obtain ⟨r, hr', hmem⟩ := compileScc_of_ret
    (sccRet_of_left (st := { st with cache := { st.cache with sccs := q.2 } }) hg6 hrd.2 h190 (inSc_of_run hw) lf)
  obtain ⟨x, hx⟩ := hmem b (sccSet_get.2 ⟨⟨e, he⟩, Compiler.Reach.refl b, Compiler.Reach.refl b⟩)
  rw [hq1]
  exact ⟨r, x, hr', hx⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.mid_of_rd
open Formalization SkaModel Glue in
#check @Glue.key_of_refS
open Formalization SkaModel Glue in
#check @Glue.compileScc_of_ret
open Formalization SkaModel Glue in
#check @Glue.sccRet_of_left
open Formalization SkaModel Glue in
#check @Glue.naryReturns_of_rest
open Formalization SkaModel Glue in
#print axioms Glue.naryReturns_of_rest
