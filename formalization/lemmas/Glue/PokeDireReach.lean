import lemmas.Glue.UnaryGate8

/-!
# The interpreter's own `%dire` at a reached state (track P, README Gaps 23)

The statement admits only `%full` and `%fast` from outside; the only `%dire` pokes are those of
`+eval-top` (`%jmp`, `%jsp`, `%cal`, `%csl`, `%meaf`), with both flags.  Here, at a key `b` of a
`PGood7` state with `jets-hot = ~` and a bell `+validate-bell` keeps:

* `dire_mid` (`PokeOtherFast.lean`): the state `+scc-of` returns is `PGood6`, its set the key's SCC;
* **`naryImageAt_of_gate8`**: the image of `+compile-scc` at a `DirOk` key from K's record
  `GateRest8` (the way `unaryImageAt_of_gateDS` reads the gate of `+compile-unary`): its field
  `csi` is the same call of `+compile-scc-in` (`cscG_iff`, `cu_csi_eq`), `top` decodes the map
  (`nmDec_of_top`), `dec` and `rest` the cache (`cacheNoun_of_dec`);
* `imagesAt`: both images at every key, from `GateRest8All` and `FlagsLoob` at a `DirOk` key
  (the mono image through `unaryGateAtS_of_good5`), the leaf `DireLeaves.imageH` elsewhere;
* `cmpLinkAt_key`: `CmpLinkAt` at both flags (`monoLinkAt_of`, `naryLinkAt_of` on the route's
  `compileScc`);
* `cmp_good`: the callee's straight is in the class, and the cache it returns keeps `mono`'s
  class, `CacheGood` and `SccsIs` (`compiledMono_good`, `UnaryCacheKeeps6`, `UnarySccsIs6` at
  `&`; the leaf's `naryHit` / `naryMiss` at `|`); `good7_cache`: a cache write with those keeps
  `PGood7`;
* **`direPokeAt`**: the pill's `%dire` is the model's, and it keeps `PGood7`, `long` and
  `jets-hot = ~` (the `%dire` case of `NonJets9`, at a key).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap

/-- **The open leaves of the interpreter's `%dire`**, at a key `b` of a `PGood6` state with
`jets-hot = ~` (owners in the field comments). -/
structure DireLeaves (Ar : ArmsP) (Cls : Straight (TreapMap mugF) → Prop) : Prop where
  /-- I / K: the images of `+compile-unary` and `+compile-scc` at a key whose nomm is not
  `DirOk` (at a `DirOk` key K's record `GateRest8All` gives both: `imagesAt`) -/
  imageH : ∀ (st : PSt) b (e : VarEntry FinMap), PGood6 Cls st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    DirOk e.nomm = false →
    UnaryImageAt flagsOf st b (sccSet st.long.code b) ∧ NaryImageAt flagsOf st (sccSet st.long.code b)
  /-- D / H: a straight of the `nary` cache is in the class -/
  naryHit : ∀ (st : PSt) b s, PGood6 Cls st → st.hot = A 0 → FinMap.get st.cache.nary b = some s → Cls s
  /-- D / K: `+compile-scc` on a key's SCC gives the key a straight of the class, and the cache it
  returns keeps `mono`'s class, `CacheGood` and `SccsIs` -/
  naryMiss : ∀ (st : PSt) b (e : VarEntry FinMap) r, PGood6 Cls st → st.hot = A 0 →
    FinMap.get st.long.code b = some e →
    Ar.compileScc (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (∀ s, FinMap.get r.1 b = some s → Cls s) ∧ MonoIn Cls r.2 ∧ CacheGood st.long.code r.2 ∧
      SccsIs st.long.code r.2.sccs

/-- **The image of `+compile-scc` from K's record** at the key's SCC. -/
theorem naryImageAt_of_gate8 {fl : Flags} {st : PSt} {b : Bell} {e : VarEntry FinMap} {NM CA COLE : Noun}
    {env : Comp.CallEnv} {inl : Noun → Option Nomm} {D : Bell → Prop}
    (H : GateRest8 fl st b e NM CA COLE env inl D) : NaryImageAt fl st (sccSet st.long.code b) := by
  have hc := H.csi
  rw [cu_csi_eq] at hc
  exact naryImageAt_of_csi fl hc (nmDec_of_top H.csi (topDec_of_Sh H.top)) (cacheNoun_of_dec H.dec H.rest.1)

variable {Cls : Straight (TreapMap mugF) → Prop}

/-- **Both images at a key**: from K's record and `FlagsLoob` at a `DirOk` key, from the leaf
elsewhere. -/
theorem imagesAt {Ar : ArmsP} (hGR : GateRest8All flagsOf Cls)
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code) (hX : DireLeaves Ar Cls) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} (hg : PGood6 Cls st) (hh : st.hot = A 0) (he : FinMap.get st.long.code b = some e) :
    UnaryImageAt flagsOf st b (sccSet st.long.code b) ∧ NaryImageAt flagsOf st (sccSet st.long.code b) := by
  cases hd : DirOk e.nomm
  · exact hX.imageH st b e hg hh he hd
  · obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
    obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hg hh he hcole
    rw [dirOk_noHint _ hd] at H
    obtain ⟨inl, D, H⟩ := H
    have H5 := gateRest5_of_Sw hg.good5 (gateRest5Sw_of_8 he hcole (codeRingAt_of_good hg hh (hFL st hg) he hcole) H)
    obtain ⟨ht, HS⟩ := unaryGateAtS_of_good5 hg.good5 H5
    exact ⟨unaryImageAt_of_gateDS HS, naryImageAt_of_gate8 H⟩

/-- **The callee's link at a key**, at both flags. -/
theorem cmpLinkAt_key {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf Cls) (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code)
    (hX : DireLeaves Ar Cls) {st : PSt} {b : Bell} {e : VarEntry FinMap} (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (m : Bool) : CmpLinkAt flagsOf Ar m st b (sccSet st.long.code b) := by
  obtain ⟨hU, hN⟩ := imagesAt hGR hFL hX hg hh he
  cases m
  · exact naryLinkAt_of flagsOf Ar hR.compileScc st b _ hN
  · exact (cmpLinkAt_true flagsOf Ar st b _).2 (monoLinkAt_of flagsOf Ar hR.compileUnary st b _ hU (monoMissAt_of flagsOf st b _))

/-- **What the callee returns at a key**: its straight is in the class, and its cache keeps
`mono`'s class, `CacheGood` and `SccsIs`. -/
theorem cmp_good {Ar : ArmsP} (hU : UnaryKeeps Ar Cls) (hCK : UnaryCacheKeeps6 Ar Cls) (hUS : UnarySccsIs6 Ar Cls)
    (hX : DireLeaves Ar Cls) {st : PSt} {b : Bell} {e : VarEntry FinMap} (hg : PGood6 Cls st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e) (m : Bool)
    {p : Straight (TreapMap mugF) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hp : (if m then compiledMono Ar st b (sccSet st.long.code b) else compiledNary Ar st b (sccSet st.long.code b)) =
      some p) :
    Cls p.1 ∧ MonoIn Cls p.2 ∧ CacheGood st.long.code p.2 ∧ SccsIs st.long.code p.2.sccs := by
  have g2 := hg.good5.good4.good3.good2
  cases m
  · simp only [Bool.false_eq_true, if_false] at hp
    unfold compiledNary at hp
    split at hp
    · rename_i s hs
      cases hp
      exact ⟨hX.naryHit st b s hg hh hs, g2.good.mono, g2.cache, hg.good5.sccsIs⟩
    · obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨h1, h2, h3, h4⟩ := hX.naryMiss st b e r hg hh he hr
      exact ⟨h1 s hs, h2, h3, h4⟩
  · simp only [if_true] at hp
    obtain ⟨c1, c2⟩ := compiledMono_good hU st g2.good b _ p hp
    unfold compiledMono at hp
    split at hp
    · cases hp
      exact ⟨c1, c2, g2.cache, hg.good5.sccsIs⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨c1, c2, cacheGood_mono _ (hCK st b e r hg he hr), (hUS st b e r hg he hr).1⟩

/-- **A cache write keeps `PGood7`** when the new cache keeps `mono`'s class, `CacheGood` and
`SccsIs`. -/
theorem good7_cache {st : PSt} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)} (hg : PGood7 Cls st)
    (hm : MonoIn Cls c) (hc : CacheGood st.long.code c) (hs : SccsIs st.long.code c.sccs) :
    PGood7 Cls { st with cache := c } := by
  have g3 := hg.good6.good5.good4.good3
  have h3 : PGood3 Cls { st with cache := c } :=
    ⟨⟨⟨g3.good2.good.maps, g3.good2.good.jets, hm⟩, g3.good2.closed, hc⟩, g3.vars⟩
  exact ⟨⟨⟨good4_long hg.good6.good5.good4 h3 rfl, hg.good6.good5.invB, hs, hg.good6.good5.cole⟩, hg.good6.coleDom⟩,
    hg.backSets, hg.pendSets, hg.regsOK⟩

/-- **The interpreter's `%dire` at a reached state**: at a key `b` of a `PGood7` state with
`jets-hot = ~`, on a bell `+validate-bell` keeps, at both flags, the pill's `+poke` is the
model's (`pokeN_dire`: `SccLink` is `sccLink_of .. sccImage`, `CmpLinkAt` is `cmpLinkAt_key`,
`+optimize` on the callee's straight is `optLinkOn_optimizeP` on the class), and the state it
returns is `PGood7` with the same `long` and `jets-hot = ~`.  Leaves: K's record `GateRest8All`,
P's `FlagsLoob`, D's `UnaryKeeps`, the `%full` chain's `UnaryCacheKeeps6` and `UnarySccsIs6`, and
`DireLeaves`. -/
theorem direPokeAt {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hU : UnaryKeeps Ar OptTotal) (hCK : UnaryCacheKeeps6 Ar OptTotal) (hUS : UnarySccsIs6 Ar OptTotal)
    (hX : DireLeaves Ar OptTotal) {st : PSt} (hg : PGood7 OptTotal st) (hh : st.hot = A 0) {b : Bell}
    {e : VarEntry FinMap} (he : FinMap.get st.long.code b = some e) (hb : Bell.ofNoun? b.toNoun = some b)
    (m : Bool) :
    pokeN (enc flagsOf st) (Ovum.dire b m).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) (enc flagsOf st) (Ovum.dire b m)).map (fun r => C r.1.toNoun r.2) ∧
    ∀ p c', pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = some (C p c') →
      ∃ st', PGood7 OptTotal st' ∧ st'.long = st.long ∧ st'.hot = A 0 ∧ enc flagsOf st' = c' := by
  have h1 := pokeN_dire flagsOf Ar st b m hb (sccLink_of flagsOf hR.sccOf sccImage)
    (fun q hq => by
      obtain ⟨hq1, hm⟩ := dire_mid hR.sccOf hg.good6 he hq
      rw [hq1]
      exact cmpLinkAt_key hR hGR hFL hX hm hh he m)
    (fun q p hq hp => by
      obtain ⟨hq1, hm⟩ := dire_mid hR.sccOf hg.good6 he hq
      rw [hq1] at hp
      exact optLinkOn_optimizeP hR.optimize _ (cmp_good hU hCK hUS hX hm hh he m hp).1)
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
      obtain ⟨-, h2, h3, h4⟩ := cmp_good hU hCK hUS hX hm hh he m hc
      exact ⟨_, good7_cache ⟨hm, hg.backSets, hg.pendSets, hg.regsOK⟩ h2 h3 h4, rfl, hh, hp.2⟩

end Glue
end SkaModel
end Formalization
