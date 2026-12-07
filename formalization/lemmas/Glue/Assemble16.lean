import lemmas.Glue.Assemble15
import lemmas.Glue.RefSideR
import lemmas.Glue.RingLeavesR
import lemmas.Ska.BakeHaltNorm
import lemmas.Ska.PokeLeavesF
import lemmas.Compiler.RegisterFastOK
import lemmas.Compiler.RegisterFastHalts
import lemmas.Ska.KruskalBT
import lemmas.Glue.PokeOtherFast

/-!
# The assembly, sixteenth pass (track G): the real compiler with rings

ONE theorem, `gap16`: all eight fields of `Assembly.Gap` (hence `Full`, `full16`) for

* `lib := libP`, `pk := liftPoke (enc flagsOf) (pokeS Ar)` (as `gap15`),
* the reference compiler `refDHR CSet D snP`: track K's RING MODEL (`finishLUCMR` of the
  table's hint-free nomm, `finishLFCR` of `D.inl`; a hinted nomm through `finishLUCH` with the
  rings dropped),
* `InvC := liftInv (enc flagsOf) (InvSMIR Ar libP (refDHR CSet D snP) I14)`: the cache compared
  UP TO RINGS (`CacheOKR`: misfit 11 gone; K's finding that a cached caller keeps `%jmp` while a
  fresh compile emits `%jmf` after a `%jets ~` is inside the invariant),

from `Route14` at `bf := bakeFuel`, `PokeLeaves16` (K's top and reached-state goodness, with NO
`ringFree` / `CodeNoRing`: misfit 9 gone), `CompLeaves16` (no `direGood` since P8: `%dire` is
`direGood6_route` of the route), `PokeStateR`, `ClassLeavesH`
(unchanged: at the no-ring reference `refDH CSet (noRingD D) snP`), the two "it answers"
hypotheses `AnswersOn` and `RootAnswersOnR` (hypotheses of their own since G7, 2026-12-01:
`gap17` DERIVES both, `Answers17.lean`; until then the field `CompLeaves16.answers` and the
one-field record `HaltLeaves16`), the bake leaf, `FormatLeaves13`.

The records are PARAMETRIZED by the pass (`gap17`, `Assemble17.lean`, is the other instance):
the reached states `I`, `Rd` and the Bool `hz` (`true`: the `+compile-unary` leaves are asked only
where `jets-hot = ~`).  `gap_of_leaves` is the one assembly; `gap16` is it at `I14`, `Rd14`,
`hz = false`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## The poke side, with no ring-free record -/

/-- **The leaves of the poke side (owner K)**: what K's running step gives once `GateRest8`
(the record of `+compile-unary` with `env.ring b = ringOf COLE b` and no `ringFree` field)
replaces `GateRest6All`. -/
structure PokeLeaves16 (Ar : ArmsP) : Prop where
  /-- K: `pokeModel_fullReachP9W` (from `spLeaves`, `GateRest8All`, `restKeys`, `unaryKeeps`,
  `otherKeeps` and P's `PokeOther13`). -/
  model : Assembly.PokeModel (liftPoke (enc flagsOf) (pokeS Ar))
  /-- K: `pokeReachGood6K` with `monoLinkGood6K_of_gate8`: every reached state is `PGood6`. -/
  good : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood6 OptTotal st

/-- **The reached states, as `ReachOn` asks**, from `PokeLeaves16`. -/
theorem reachOn16 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hP : PokeLeaves16 Ar) : ReachOn Ar I14 (Rd14 Ar) where
  now := fun st _ hi => ⟨hi.2, Or.inl ⟨hi.1, hP.good st hi.1⟩⟩
  ana := fun st s f r hi hr =>
    ⟨invK_ana14 hR.skaPoke s f _ _ _ r hi.2 hr, Or.inr ⟨st, s, f, r, ⟨hi.1, hP.good st hi.1⟩, hr, rfl, rfl⟩⟩
  kept := by
    intro st ov p st' hi hh h
    refine ⟨?_, pokeS_invK hR.skaPoke st ov p st' hi.2 h⟩
    have hc : CorIn (enc flagsOf st) :=
      corIn_of_tail Assembly.corIn_cor (by simp only [cor_enc flagsOf, enc_slot15]) hi.1
    have hn := issued_noun hh
    have hpk := hP.model (enc flagsOf st) hc ov hn
    rw [liftPoke_enc (enc_inj flagsOf), h] at hpk
    exact PokeReach.poke hi.1 hpk hn

/-! ## `+compile-unary` up to rings -/

/-- **Where the pill's pokes run `+compile-unary`** (G4, 2026-12-01): at a reached state `st1`
(the `%dire` path) or at the state of `%full` after `+ska-poke` from a reached state, at its
root bell, in both cases after `+scc-of` put its `sccs`.  So the cache of such a state is one
the compiler itself built.  The leaves of `+compile-unary` are asked at these states only: at
an arbitrary `PGood6` state the cache is arbitrary (`PGood6` has no clause on the straights of
`nary.cache` nor on the values of `sure.cache`), `+compile-unary` reads the callees' needs from
it, and so no reference, a function of the table, has its code at every cache
(`unaryOutD_cacheBlind`, `Glue/Instance17.lean`). -/
def UnaryRun (Ar : ArmsP) (st : PSt) (b : Bell) : Prop :=
  ∃ (st1 : PSt) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)),
    (PokeReach (enc flagsOf st1) ∨ ∃ (st0 : PSt) (s f : Noun) (r : Bell × LongB FinMap × Noun × Noun),
      PokeReach (enc flagsOf st0) ∧ Ar.skaPoke s f st0.long st0.jets st0.hot = some r ∧ st1 = midSt st0 r ∧ b = r.1) ∧
    Ar.sccOf b st1.long st1.cache.sccs = some q ∧ st = { st1 with cache := { st1.cache with sccs := q.2 } }

/-- The table of a `UnaryRun` state is one the pokes pass through. -/
theorem tabReach_of_run {Ar : ArmsP} {st : PSt} {b : Bell} (h : UnaryRun Ar st b) : TabReach Ar st.long := by
  obtain ⟨st1, q, h1, -, rfl⟩ := h
  rcases h1 with hr | ⟨st0, s, f, r, hr, e1, rfl, -⟩
  · exact ⟨st1, hr, Or.inl rfl⟩
  · exact ⟨st0, hr, Or.inr ⟨s, f, r, e1, rfl⟩⟩

/-- `UnaryRun` at an `Rd14` state after `+scc-of`. -/
theorem unaryRun_of_rd {Ar : ArmsP} {st : PSt} {b : Bell} {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hrd : Rd14 Ar st b) (hq : Ar.sccOf b st.long st.cache.sccs = some q) :
    UnaryRun Ar { st with cache := { st.cache with sccs := q.2 } } b :=
  ⟨st, q, hrd.2.imp (·.1) (fun ⟨st0, s, f, r, hg, e1, h1, h2⟩ => ⟨st0, s, f, r, hg.1, e1, h1, h2⟩), hq, rfl⟩

/-- **Leaf (K, I): `+compile-unary` at a key of a `PGood6` state where the pokes run it
(`UnaryRun`) gives the reference form up to rings, and keeps the cache up to rings** (at
`hz = true` only where `jets-hot = ~`).  From `UnaryOutD` (the pill's `+compile-unary` is the
model at `D.env`) and `UnaryCacheOKR` (I, K), `unaryAtR_of`. -/
def UnaryAtR (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) → UnaryRun Ar st b →
    FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (∃ s', ref st.long st.jets st.hot b true = some s' ∧ SameO Ar r.1.1 s') ∧
      (CacheOKR Ar ref st.long st.jets st.hot st.cache → CacheOKR Ar ref st.long st.jets st.hot r.2)

/-- **`unary` on the `%full` path, up to rings.** -/
theorem unaryMid16 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    {hz : Bool} (hR : Route14 Ar env jet fold frozen bf) (hU : UnaryAtR Ar ref hz) {st0 : PSt} {s f : Noun}
    {r : Bell × LongB FinMap × Noun × Noun} (hg : PGood6 OptTotal st0) (hh : hz = true → st0.hot = A 0)
    (e1 : Ar.skaPoke s f st0.long st0.jets st0.hot = some r) {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (e3 : Ar.sccOf r.1 r.2.1 st0.cache.sccs = some q)
    (hrun : UnaryRun Ar { st0 with long := r.2.1, jets := r.2.2.1, cache := { st0.cache with sccs := q.2 } } r.1)
    {s' : Straight (TreapMap mugF)}
    {n : FinMap Bell (Straight (TreapMap mugF))} {c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hu : Ar.compileUnary r.1 q.1 r.2.1 r.2.2.1 st0.hot { st0.cache with sccs := q.2 } = some ((s', n), c')) :
    (∃ x, ref r.2.1 r.2.2.1 st0.hot r.1 true = some x ∧ SameO Ar s' x) ∧
      (CacheOKR Ar ref r.2.1 r.2.2.1 st0.hot st0.cache → CacheOKR Ar ref r.2.1 r.2.2.1 st0.hot c') := by
  have hK := skaKeeps_of_armP Ar hR.skaPoke jetsOfGood_P
  obtain ⟨⟨eb, heb⟩, hq⟩ := mid_key hR.skaPoke hR.sccOf st0 s f hg.good5 r e1 q e3
  have hm := good6_mid hR.skaPoke hK (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
    st0 s f hg r e1 q e3
  rw [hq] at hu
  exact hU _ r.1 eb _ hm hh hrun heb hu

/-- **`unary` on the `%dire` path, up to rings**, from P's `DireGood6`. -/
theorem unaryDireR_of {Ar : ArmsP} {ref : Ref FinMap (TreapMap mugF) Noun Noun} {hz : Bool} (hDG : DireGood6 Ar)
    (hU : UnaryAtR Ar ref hz) :
    ∀ (st : PSt) b q s n c', PGood6 OptTotal st → (hz = true → st.hot = A 0) → InvK libP st.long →
      Ar.sccOf b st.long st.cache.sccs = some q → UnaryRun Ar { st with cache := { st.cache with sccs := q.2 } } b →
      Ar.compileUnary b q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some ((s, n), c') →
      (∃ x, ref st.long st.jets st.hot b true = some x ∧ SameO Ar s x) ∧
        (CacheOKR Ar ref st.long st.jets st.hot st.cache → CacheOKR Ar ref st.long st.jets st.hot c') := by
  intro st b q s n c' hg hh hk hq hrun hu
  obtain ⟨⟨eb, heb⟩, hq1, hm⟩ := hDG st b q _ hg hk hq hu
  have hu' : Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot { st.cache with sccs := q.2 } =
      some ((s, n), c') := by rw [← hq1]; exact hu
  exact hU _ b eb _ hm hh hrun heb hu'

/-! ## `UnaryAtR` from what K's `GateRest8` must give -/

/-- **What K's record `GateRest8` must give at a key** (K; the replacement of
`unaryOut_of_gate`, with NO `ringFree` field): `+compile-unary` at a hint-free key IS
`finishLUCMR` of the key's nomm under `envOf CODE COLE ..` (whose `ring` is `ringOf COLE`); at
a hinted key its code is the same up to rings as `finishLUCH` with the rings dropped (misfit
10's twin). -/
def UnaryOutR (Ar : ArmsP) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) →
    FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    ∃ (COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
      (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
      slot? 190 (C st.jets (callsNoun st.long)) = some COLE ∧
      (e.nomm.noHint = true →
        Comp.finishLUCMR (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm = some r.1.1) ∧
      (e.nomm.noHint = false → ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
        Comp.finishLUCH (S := CSet) (envOf (codeNoun flagsOf st.long.code) COLE need sure sof).noRing (snP st.long)
          e.nomm = some s')

/-- **Leaf (K, I): the pill's `+compile-unary`, where the pokes run it, is the model at `D.env`**
(G3 / G4, 2026-12-01): the ring model `finishLUCMR` at a hint-free key, the hinted model
`finishLUCH` without rings, up to rings, at a hinted one.  `UnaryOutR` with `D.env` in place of
the existential environment; from K's gate record and the ONE condition `UnaryEnvIsR` that ties
the record's environment to `D`'s (`unaryOutD_of_gate`, `Assemble17.lean`).

HISTORY.  Until G4 the pair was `UnaryOutR` (the code at SOME environment) and
`UnaryEnvIsR D hz : ∀ st b e COLE need sure sof s, PGood6 .. → .. → (finishLUCMR (envOf CODE COLE
need sure sof) e.nomm = some s → finishLUCMR (D.env ..) e.nomm = some s) ∧ ..`, at EVERY `need`,
`sure`, `sof` (the premise `GateRest6Sw` of `UnaryEnvIs14`, which tied them to the gate's, had
been dropped).  That is unsatisfiable: two needs of a callee give two codes at a key with a
direct call (`Glue/Instance17Check.lean`, `tools/hoon/unaryenv.hoon`), so `full17` was vacuous. -/
def UnaryOutD (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) → UnaryRun Ar st b →
    FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (e.nomm.noHint = true →
      Comp.finishLUCMR (S := CSet) (D.env st.long st.jets st.hot b true) e.nomm = some r.1.1) ∧
    (e.nomm.noHint = false → ∃ s', RingSameN r.1.1 s' ∧ RingUniform r.1.1 ∧ RingUniform s' ∧
      Comp.finishLUCH (S := CSet) (D.env st.long st.jets st.hot b true).noRing (snP st.long) e.nomm = some s')

/-- **Leaf (I, K): the cache `+compile-unary` returns keeps `CacheOKR`** (`UnaryCacheOK14` up to
rings), where the pokes run it. -/
def UnaryCacheOKR (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (hz : Bool) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 OptTotal st → (hz = true → st.hot = A 0) → UnaryRun Ar st b →
    FinMap.get st.long.code b = some e →
    Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    CacheOKR Ar ref st.long st.jets st.hot st.cache → CacheOKR Ar ref st.long st.jets st.hot r.2

/-- **`UnaryAtR` from `UnaryOutD` and `UnaryCacheOKR`**, at any reference whose whole-subject
forms are `refDHR`'s (`refR`, and the soft reference `refS` of `gap17`).  At a hinted key the
gate's straight and the reference form are `RingSameN`; statement (R) (`sameO_of_total`, track O3,
2026-12-05; until then the optimizer leaf `OptRing`) carries that through `+optimize` from the
class of the GATE'S straight (`hT`, the leaf `DireParts.unaryKeeps`) and `Comp.finishLUCH_noLti`
of the reference form.  `hT` is asked where `UnaryAtR` gives `jets-hot = ~` (at `hz = true`; track
T3b, 2026-12-07: until then at every `UnaryRun` pair, which is the instance `hz = false`). -/
theorem unaryAtR_of {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {hz : Bool}
    {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    (hm : ∀ long jets hot b, ref long jets hot b true = refDHR CSet D snP long jets hot b true)
    (hop : Ar.optimize = optimizeP)
    (hT : UnaryKeeps Ar OptTotal (fun st b => UnaryRun Ar st b ∧ (hz = true → st.hot = A 0)) KeyScc)
    (hK : UnaryOutD Ar D hz) (hC : UnaryCacheOKR Ar ref hz) : UnaryAtR Ar ref hz := by
  intro st b e r hg hz' hrun he hu
  refine ⟨?_, hC st b e r hg hz' hrun he hu⟩
  obtain ⟨h1, h2⟩ := hK st b e r hg hz' hrun he hu
  have he' : Treap.get st.long.code b = some e := he
  rw [hm]
  simp only [refDHR, if_true, realOf, he', Option.map_some, Option.bind_some]
  by_cases hh : e.nomm.noHint = true
  · rw [if_pos hh]
    exact ⟨r.1.1, h1 hh, sameO_refl Ar _⟩
  · rw [if_neg hh]
    obtain ⟨s', hs, hu1, hu2, hl⟩ := h2 (by simpa using hh)
    have ht := (hT st b _ r ⟨hrun, hz'⟩ ⟨⟨e, he⟩, rfl⟩ hg.good5.good4.good3.good2.good hu).1
    have nl : NoLti s'.blocks := noLti_of_opt (Comp.finishLUCH_noLti hl)
    exact ⟨s', hl, ringSameN_symm (sameO_of_total hop hu2 hu1 (ringSameN_symm hs) (noLti_ringSame hs.1 nl) ht)⟩

/-! ## The leaves of `CompHypOnR` at `refDHR` -/

/-- The reference compiler of `gap16`. -/
noncomputable abbrev refR (D : CompData FinMap (TreapMap mugF) Noun Noun) : Ref FinMap (TreapMap mugF) Noun Noun :=
  refDHR CSet D snP

/-- The no-ring reference of `gap16`'s class leaves (`gap15`'s `refDH`, at `noRingD D`). -/
noncomputable abbrev ref0 (D : CompData FinMap (TreapMap mugF) Noun Noun) : Ref FinMap (TreapMap mugF) Noun Noun :=
  refDH CSet (noRingD D) snP

/-- **"The compile step returns where the reference answers"**, at the states and bells of `Rd`
(the field `answers` of `CompStateOnR`).  A hypothesis of `gap16`; in `gap17` a THEOREM
(`answers17_refS`, `Glue/Answers17.lean`) from the returns leaves `StraightReturns`,
`CalleeNeedsAlloc` and `NaryReturns`. -/
def AnswersOn (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (Rd : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b m s, Rd st b → InvSR Ar libP ref st →
    ref st.long st.jets st.hot b m = some s → (compileStep Ar st b m).isSome

/-- **The compile leaves** at the reference `ref` (`refR D` in `gap16`, at `I14`, `Rd14`; the
soft reference `refS D` in `gap17`, at `I17`, `Rd17`): the state leaves up to rings at `ref`,
the contract-side leaves at the no-ring reference `ref0 D` with the needs of `ref`, asked at
the tables, jets nouns and `jets-hot` in `Tr` (G6, 2026-12-01: `Tr14`, every `InvK` table, in
`gap16`; `TrOf (Rd17 Ar)`, where the compile step runs, in `gap17`), and the
optimizer leaf (H); the ring leaves (K) are the theorem `ringLeaves` since track R2
(`RingLeavesR.lean`), no longer a field.  The four leaves across the pokes (`stable`, `jetRoot`,
`jets`, `fast`) are the record `PokeStateR`; the `+compile-unary` leaf (`UnaryAtR`), `%dire`
(`DireGood6`) and "the compile returns where the reference answers" (`AnswersOn`; the field
`answers` until G7, 2026-12-01) are hypotheses of their own (`gap17` derives all three). -/
structure CompLeaves16 (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (D : CompData FinMap (TreapMap mugF) Noun Noun)
    (FM : MonoClassH) (FN : NaryClass) (I : PSt → Prop) (Rd : PSt → Bell → Prop)
    (Tr : LongB FinMap → Noun → Noun → Prop) : Prop where
  /-- I: `+compile-scc` on the `%dire` path, up to rings; `CacheOKR` of the start in front of
  both conjuncts (finding F2 of track I5: `Glue.SccAt`, `Glue/SccLeaf.lean`).  Asked where `b`
  has no `nary.cache` entry (N10, 2026-12-04; the field of `CompStateOnR`). -/
  scc : ∀ (st : PSt) b q m c', I st → Treap.get st.cache.nary b = none →
    Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    CacheOKR Ar ref st.long st.jets st.hot st.cache →
    (∀ b' s, Treap.get m b' = some s → ∃ s', ref st.long st.jets st.hot b' false = some s' ∧ SameO Ar s s') ∧
      CacheOKR Ar ref st.long st.jets st.hot c'
  /-- C, J, K, A: every compiled nomm of a reached table is in the class, at the no-ring
  reference (as `gap15`, at `noRingD D`), with the needs of `ref`. -/
  inFrag : InFragOnH CSet Ar libP (noRingD D) snP (refN Ar ref) FM FN Tr
  /-- P: the pill's `+optimize` on the no-ring reference forms of reached tables. -/
  optPill : ∀ long jets hot b m s, InvB libP long → Tr long jets hot → ref0 D long jets hot b m = some s →
    nock (C optBody (C s.toNoun optC)) optBody = some (Ar.optimize s).toNoun
  /-- Q (no owner: the pill half): `+inlined` is `inlinedM`. -/
  inlPill : InlPill libP D
  /-- I, J: the needs the compile reads of the callees are those of `ref` (`env.noRing` keeps
  `need`). -/
  callee : ∀ long jets hot b m, InvB libP long → Tr long jets hot →
    Comp.CalleeNeeds (D.env long jets hot b m) (refN Ar ref long jets hot)

/-- **The leaves across the pokes** at the reference `ref` and the reached states `I` (the
fields `stable`, `jetRoot`, `jets`, `fast` of `CompStateOnR`): leaves of `gap16`; DERIVED in
`gap17` by track A's `stable16_of`, `jetRoot16_of`, `jets16_of`, `fast16_of` and the soft
leaves (`Assemble17.pokeState17`). -/
structure PokeStateR (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop) : Prop where
  /-- what is compiled holds across `+ska-poke` up to rings, at reached states. -/
  stable : ∀ (st : PSt) s f r b m x, I st → Ar.skaPoke s f st.long st.jets st.hot = some r →
    InvB libP st.long → ref st.long st.jets st.hot b m = some x →
      ∃ x', ref r.2.1 r.2.2.1 st.hot b m = some x' ∧ SameO Ar x x'
  /-- the jetted root, at reached states. -/
  jetRoot : ∀ (st : PSt) s f r out, I st → Ar.skaPoke s f st.long st.jets st.hot = some r →
    InvB libP st.long → Ar.jetRoot r.2.2.1 st.hot r.1 = some out →
    out.nargs = 1 ∧ out.need = NeedOrd.this ∧
      ContractFwd libP (refN Ar (ref) r.2.1 r.2.2.1 st.hot) s f [s] out ∧
      ContractBwd libP (refN Ar (ref) r.2.1 r.2.2.1 st.hot) s f [s] out
  /-- `%jets ~` keeps the cache UP TO RINGS (K's finding is inside), at reached states. -/
  jets : ∀ st p r, I st → ¬ JetsOvum (Ovum.jets p) → Ar.jetsPoke st p = some r →
    CacheOKR Ar (ref) st.long st.jets st.hot st.cache → CacheOKR Ar (ref) st.long r.2.1 r.2.2.1 r.2.2.2
  /-- `%fast` keeps the cache up to rings, at reached states. -/
  fast : ∀ st rs p r, I st → Ar.fastPoke st rs p = some r →
    CacheOKR Ar (ref) st.long st.jets st.hot st.cache → CacheOKR Ar (ref) st.long r.1 st.hot r.2

/-- **The state half of `CompHypOnR` at the reference `ref`**, where every `Rd` state is an
`Rd14` state (and has `jets-hot = ~` at `hz = true`). -/
theorem compState16 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    {D : CompData FinMap (TreapMap mugF) Noun Noun} {FM : MonoClassH}
    {FN : NaryClass} {I : PSt → Prop} {Rd : PSt → Bell → Prop} {Tr : LongB FinMap → Noun → Noun → Prop} {hz : Bool}
    (hR : Route14 Ar env jet fold frozen bf)
    (hU : UnaryAtR Ar ref hz) (hDG : DireGood6 Ar) (hC : CompLeaves16 Ar ref D FM FN I Rd Tr)
    (hA : AnswersOn Ar ref Rd) (hS : PokeStateR Ar ref I)
    (hRd : ∀ st b, Rd st b → Rd14 Ar st b ∧ (hz = true → st.hot = A 0)) :
    CompStateOnR Ar libP ref I Rd where
  unary := by
    intro st b q s n c' hrd hq hu
    obtain ⟨hrd, hh⟩ := hRd st b hrd
    have hrun := unaryRun_of_rd hrd hq
    rcases hrd.2 with ⟨-, hg⟩ | ⟨st0, s0, f0, r, ⟨-, hg⟩, e1, rfl, rfl⟩
    · exact unaryDireR_of hDG hU st b q s n c' hg hh hrd.1 hq hrun hu
    · exact unaryMid16 hR hU hg hh e1 hq hrun hu
  scc := hC.scc
  answers := hA
  stable := hS.stable
  jetRoot := hS.jetRoot
  jets := hS.jets
  fast := hS.fast

/-- **The contract-side leaves at the no-ring reference**, at tables with `InvK`. -/
theorem contractLeaves16 {Ar : ArmsP} {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    {D : CompData FinMap (TreapMap mugF) Noun Noun} {FM : MonoClassH}
    {FN : NaryClass} {I : PSt → Prop} {Rd : PSt → Bell → Prop} {Tr : LongB FinMap → Noun → Noun → Prop}
    (hTK : ∀ long jets hot, Tr long jets hot → InvK libP long) (hC : CompLeaves16 Ar ref D FM FN I Rd Tr) :
    ContractLeavesOnH CSet Ar libP (ref0 D) (refN Ar ref) (noRingD D) snP FM FN Tr where
  toRefSideMOnH := refSideMOnH_refDH hC.inFrag
  optPill := hC.optPill
  inlAnnot := fun long jets hot b nm _ hT hinl => inlAnnot_of_invK hC.inlPill long jets hot b nm (hTK _ _ _ hT) hinl
  callee := hC.callee

/-- **`CompHypOnR` at the reached states, on the ring model.** -/
theorem compHyp16 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {D : CompData FinMap (TreapMap mugF) Noun Noun} {FM : MonoClassH}
    {FN : NaryClass} {I : PSt → Prop} {Rd : PSt → Bell → Prop} {Tr : LongB FinMap → Noun → Noun → Prop} {hz : Bool}
    (hR : Route14 Ar env jet fold frozen bf)
    (hU : UnaryAtR Ar (refR D) hz) (hDG : DireGood6 Ar)
    (hC : CompLeaves16 Ar (refR D) D FM FN I Rd Tr) (hA : AnswersOn Ar (refR D) Rd) (hS : PokeStateR Ar (refR D) I)
    (hRd : ∀ st b, Rd st b → Rd14 Ar st b ∧ (hz = true → st.hot = A 0))
    (hTK : ∀ long jets hot, Tr long jets hot → InvK libP long) (hRT : ∀ st b, Rd st b → Tr st.long st.jets st.hot)
    (hK : ClassLeavesH CSet libP FM FN) : CompHypOnR Ar libP (refR D) I Rd :=
  compHypOnR_of (compState16 hR hU hDG hC hA hS hRd) (contractLeaves16 hTK hC) hK hR.optimize
    (ringLeaves CSet libP D snP Tr) hRT

/-! ## THE ASSEMBLY -/

/-- **`Gap` from `CompHypOnR` at a reference `ref` and the named leaves, over the reached states
`I`, the cache up to rings**: the one assembly (`gap16`, at `refR D` by `compHyp16`, and
`gap17`, at the soft reference `refS D` by `compHypS`, are its instances).

THE LEAVES OF `halting`: `hH` (the root bell has a whole-subject form after `+ska-poke`, at the
reached states: a hypothesis in `gap16`, the theorem `rootAnswers17` in `gap17`; until G7,
2026-12-01, the one field of a record `HaltLeaves16`), `hJ`, and the bake leaf `hB` (`BakeEnds`
in `gap16`, Q's `BakeDrops` in `gap17`).  `CgHalts` is derived (`cgHalts_of_rg` at
`RegsGood ∘ regOfP`, `fastOK_pill` with `Route14.registerFast`, P's `idxSets`, F's theorem
`regFastRet` (the pill's `+register-fast` returns on tidy socks at `RegsGood`,
`lemmas/Compiler/RegisterFastHalts.lean`) and W's theorem `kruskalBT`: Kruskal's tree theorem for
the pass loop's binary trees, `lemmas/Ska/KruskalBT.lean`). -/
theorem gap_of_leaves (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun)
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    {I : PSt → Prop} {Rd : PSt → Bell → Prop}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hM : Assembly.PokeModel (liftPoke (enc flagsOf) (pokeS Ar)))
    (hRO : ReachOn Ar I Rd) (h0 : I emptySt) (hCH : CompHypOnR Ar libP ref I Rd)
    (hH : RootAnswersOnR Ar libP ref I) (hJ : ∀ st, I st → RegsGood (regOfP st.jets))
    (hB : BakeEnds libP env jet fold frozen (anaFuel env regOfP) (bakeFuel (M := FinMap)) regOfP)
    (hF : FormatLeaves13) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP ref I)) := by
  have hG := gap_of_armPMOnR Ar hCH hRO h0 hR.skaPoke flagsOf
  exact
    { pokeModel := hM
      contract := hG.1
      halting := halting_of_cgMPOnR Ar hCH hRO hR.skaPoke
        (cgHalts_of_rg Ana.kruskalBT env hR.he (fastOK_pill (regFastOK_of idxSets regFastRet) env hR.registerFast) regOfP)
        hJ hB hH flagsOf
      invStart := hG.2.2
      invKept := fun t r q p t' hi hp => hG.2.1 t (Ovum.fast r q) p t' hi id hp
      libSlam := libP_slam
      libFormat := libP_format hF.rendRest hF.softTank hF.skipMsg
      mookFormat := libP_evalMook hF.evalMook hF.skipMsg }

/-- **`Gap` from the named leaves of the sixteenth pass** (`gap_of_leaves` at `refR D`, `I14`,
`Rd14`, `hz = false`). -/
theorem gap16 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeLeaves16 Ar) (hU : UnaryAtR Ar (refR D) false)
    (hDG : DireGood6 Ar) (hC : CompLeaves16 Ar (refR D) D FM FN I14 (Rd14 Ar) Tr14)
    (hA : AnswersOn Ar (refR D) (Rd14 Ar)) (hS : PokeStateR Ar (refR D) I14)
    (hK : ClassLeavesH CSet libP FM FN)
    (hH : RootAnswersOnR Ar libP (refR D) I14) (hJ : ∀ st, I14 st → RegsGood (regOfP st.jets))
    (hB : BakeEnds libP env jet fold frozen (anaFuel env regOfP) (bakeFuel (M := FinMap)) regOfP)
    (hF : FormatLeaves13) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refR D) I14)) :=
  gap_of_leaves Ar (refR D) hR hP.model (reachOn16 hR hP) invStart14
    (compHyp16 (hz := false) hR hU hDG hC hA hS (fun _ _ h => ⟨h, fun e => absurd e Bool.false_ne_true⟩)
      (fun _ _ _ h => h) (fun _ _ h => h.1) hK) hH hJ hB hF

/-- **`Full` from the named leaves** (`gap16`). -/
theorem full16 (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {FM : MonoClassH} {FN : NaryClass}
    {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeLeaves16 Ar) (hU : UnaryAtR Ar (refR D) false)
    (hDG : DireGood6 Ar) (hC : CompLeaves16 Ar (refR D) D FM FN I14 (Rd14 Ar) Tr14)
    (hA : AnswersOn Ar (refR D) (Rd14 Ar)) (hS : PokeStateR Ar (refR D) I14)
    (hK : ClassLeavesH CSet libP FM FN)
    (hH : RootAnswersOnR Ar libP (refR D) I14) (hJ : ∀ st, I14 st → RegsGood (regOfP st.jets))
    (hB : BakeEnds libP env jet fold frozen (anaFuel env regOfP) (bakeFuel (M := FinMap)) regOfP)
    (hF : FormatLeaves13) (hQ : Assembly.CueLink) : Ska.Full :=
  Assembly.full_of (gap16 Ar D hR hP hU hDG hC hA hS hK hH hJ hB hF) hQ

/-- **The assembly on `gap15`'s classes** (hint-free `FragX` ∪ `PlainCalls` ∪ `PlainCallsDM`
and J's hinted class; the class leaves `ClassLeaves15`, unchanged). -/
theorem gap16_plainH (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    (hR : Route14 Ar env jet fold frozen bakeFuel) (hP : PokeLeaves16 Ar) (hU : UnaryAtR Ar (refR D) false)
    (hDG : DireGood6 Ar) (hC : CompLeaves16 Ar (refR D) D (FM15 CSet libP HintClsB) (FN15 CSet libP) I14 (Rd14 Ar) Tr14)
    (hA : AnswersOn Ar (refR D) (Rd14 Ar)) (hS : PokeStateR Ar (refR D) I14) (hL : ClassLeaves15 CSet libP HintClsB)
    (hH : RootAnswersOnR Ar libP (refR D) I14)
    (hJ : ∀ st, I14 st → RegsGood (regOfP st.jets))
    (hB : BakeEnds libP env jet fold frozen (anaFuel env regOfP) (bakeFuel (M := FinMap)) regOfP)
    (hF : FormatLeaves13) :
    Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
      (liftInv (enc flagsOf) (InvSMIR Ar libP (refR D) I14)) :=
  gap16 Ar D hR hP hU hDG hC hA hS (classLeaves15_of (fun snd => rawMonoH_hintCls (hintContract_holds libP snd)) hL)
    hH hJ hB hF

/-- **The bake leaf from Q's strict drops** (`bakeEnds_of_drops`: the model's bake has the
pill's normal floor, so "not a tie" is proved). -/
theorem bake16_of_drops {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} (h : BakeDrops (M := FinMap) libP env jet fold frozen (anaFuel env regOfP) regOfP) :
    BakeEnds libP env jet fold frozen (anaFuel env regOfP) (bakeFuel (M := FinMap)) regOfP :=
  bakeEnds_of_drops h

end Glue
end SkaModel
end Formalization
