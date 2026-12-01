import lemmas.Glue.UnaryGate8
import lemmas.Compiler.PokeLinkFastKeep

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
  `jets-hot = ~` (the `%dire` case of `NonJets9`, at a key);
* `DireOnKeys` (the ONE leaf off the keys: a `%dire` that returns is at a valid key of `code`,
  `tools/hoon/direoff.hoon`), `direStep9` (a `%dire` at a reached state, any bell), `reach9_of`
  (every reached core is a `PGood9` state: `%full` by K's leaf, `%fast` by `fastStep9`, `%dire`
  by `direStep9`; `PokeReach` has no other step) and `pokeDire_of` (`PokeDire`).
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
  /-- D / H: a straight of the `nary` cache is in the class, at a REACHED state.  (Until
  2026-12-01 it was asked at every `PGood6` state with `jets-hot = ~`: false, `PGood` has no
  clause on the class of the `nary` straights, so a `PGood6` state with another straight at a
  `nary` key refutes it.) -/
  naryHit : ∀ (st : PSt) b s, PokeReach (enc flagsOf st) → FinMap.get st.cache.nary b = some s → Cls s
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
    (he : FinMap.get st.long.code b = some e) (hN : ∀ s, FinMap.get st.cache.nary b = some s → Cls s) (m : Bool)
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
      exact ⟨hN s hs, g2.good.mono, g2.cache, hg.good5.sccsIs⟩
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

/-- **The interpreter's `%dire` at a reached state**: at a key `b` of a reached `PGood7` state with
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
    (hX : DireLeaves Ar OptTotal) {st : PSt} (hr : PokeReach (enc flagsOf st)) (hg : PGood7 OptTotal st)
    (hh : st.hot = A 0) {b : Bell}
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
      exact optLinkOn_optimizeP hR.optimize _ (cmp_good hU hCK hUS hX hm hh he (hX.naryHit st b · hr) m hp).1)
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
      obtain ⟨-, h2, h3, h4⟩ := cmp_good hU hCK hUS hX hm hh he (hX.naryHit st b · hr) m hc
      exact ⟨_, good7_cache ⟨hm, hg.backSets, hg.pendSets, hg.regsOK⟩ h2 h3 h4, rfl, hh, hp.2⟩

/-- **Leaf (P, N): a `%dire` that returns is at a valid key of `code`**, in the pill and in the
model, at a reached state: the bell is a key of the code table, and `+validate-bell` keeps it.
So the bells the interpreter pokes where its poke returns (the callees of the code it runs, the
bell of a `%meaf` frame it renders) are valid keys, and `direPokeAt` is all that is asked of a
`%dire`.  `+eval-mook` renders ANY trace the statement gives it (`Reach.mook`), so the bell of
a `%meaf` frame is any noun: this leaf, not an invariant of compiled code, covers it.
Checked on the real compiler, `tools/hoon/direoff.hoon`: after each of 31 pokes (`%full`,
`%fast`, `%dire` at keys) every key of `code` is kept by `+validate-bell`, every key of
`mono.cache` and `nary.cache` is a key of `code`, and all 926 `%dire` pokes at bells that are
not keys (both flags) crash.  The pill's half at a bell `+validate-bell` rejects is proved
(`pokeDireBad`); at `&` the model's miss is `compileUnaryP_key`. -/
def DireOnKeys (Ar : ArmsP) : Prop :=
  ∀ (st : PSt) (b : Bell) (m : Bool), PokeReach (enc flagsOf st) →
    (pokeN (enc flagsOf st) (Ovum.dire b m).toNoun ≠ none ∨ pokeS Ar st (Ovum.dire b m) ≠ none) →
    (∃ e, FinMap.get st.long.code b = some e) ∧ Bell.ofNoun? b.toNoun = some b

/-- **What the interpreter's `%dire` asks**: the hypotheses of `direPokeAt` that K's gate leaves
(`GateRest8All`, `FlagsLoob`) do not hold already, and the leaf `DireOnKeys`. -/
structure DireParts (Ar : ArmsP) : Prop where
  /-- D: `+compile-unary` gives a straight of the class and keeps `mono`'s class. -/
  unaryKeeps : UnaryKeeps Ar OptTotal
  /-- K / Q (the `%full` chain's): `+compile-unary` keeps `CacheGood` at a key. -/
  cacheKeeps : UnaryCacheKeeps6 Ar OptTotal
  /-- K / Q (the `%full` chain's): `+compile-unary` keeps `SccsIs` at a key. -/
  sccsIs : UnarySccsIs6 Ar OptTotal
  /-- I / K, D / H, D / K: the images at a key that is not `DirOk`, the class of the `nary` straights. -/
  leaves : DireLeaves Ar OptTotal
  /-- P, N: a `%dire` that returns is at a valid key of `code`. -/
  onKeys : DireOnKeys Ar

/-- **A `%dire` at a reached `PGood9` state, at any bell**: the pill's poke is the model's, and
it keeps `PGood9`.  At a valid key this is `direPokeAt`; elsewhere both crash (`DireOnKeys`). -/
theorem direStep9 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) {st : PSt} (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st) (b : Bell) (m : Bool) :
    pokeN (enc flagsOf st) (Ovum.dire b m).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) (enc flagsOf st) (Ovum.dire b m)).map (fun r => C r.1.toNoun r.2) ∧
    ∀ p c', pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = some (C p c') →
      ∃ st', PGood9 OptTotal st' ∧ enc flagsOf st' = c' := by
  by_cases hv : (∃ e, FinMap.get st.long.code b = some e) ∧ Bell.ofNoun? b.toNoun = some b
  · obtain ⟨⟨e, he⟩, hb⟩ := hv
    have H := direPokeAt hR hGR hFL hD.unaryKeeps hD.cacheKeeps hD.sccsIs hD.leaves hr hg.good8.good7 hg.hot he hb m
    refine ⟨H.1, fun p c' hp => ?_⟩
    obtain ⟨st', h1, h2, h3, h4⟩ := H.2 p c' hp
    exact ⟨st', ⟨⟨h1, fun lib => h2 ▸ hg.good8.invK lib⟩, h3⟩, h4⟩
  · have hp : pokeN (enc flagsOf st) (Ovum.dire b m).toNoun = none :=
      Classical.byContradiction fun h => hv (hD.onKeys st b m hr (Or.inl h))
    have hm : pokeS Ar st (Ovum.dire b m) = none :=
      Classical.byContradiction fun h => hv (hD.onKeys st b m hr (Or.inr h))
    refine ⟨?_, fun p c' h => by rw [hp] at h; cases h⟩
    rw [hp, liftPoke_enc_fl, hm]
    rfl

/-- **Every reached core is the core of a `PGood9` state**: the start (`good9_empty`), `%full`
by the leaf `hFK` (K, P's chain), `%fast` by P's theorem `fastStep9`, `%dire` by `direStep9`.
No other poke is a step of `PokeReach`. -/
theorem reach9_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar)
    (hFK : ∀ (st : PSt) s f p c', PokeReach (enc flagsOf st) → PGood9 OptTotal st →
      pokeN (enc flagsOf st) (Ovum.full s f).toNoun = some (C p c') → ∃ st', PGood9 OptTotal st' ∧ enc flagsOf st' = c') :
    ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr := by
  intro cr h
  induction h with
  | start => exact ⟨emptySt, good9_empty OptTotal libP, (cor_enc flagsOf).symm⟩
  | @poke c ovo p c' hc hp hh ih =>
    obtain ⟨st, hg, rfl⟩ := ih
    have hci : CorIn (enc flagsOf st) :=
      corIn_of_tail Assembly.corIn_cor (by simp only [cor_enc flagsOf, enc_slot15]) hc
    obtain ⟨ov, rfl⟩ := Assembly.pokeValid Assembly.ovumMold _ hci ovo _ hp
    rcases iss_cases hh with ⟨s, f, rfl⟩ | ⟨rs, q, rfl⟩ | ⟨b, m, rfl⟩
    · exact hFK st s f p c' hc hg hp
    · obtain ⟨st', h1, h2, h3, h4⟩ := fastStep9 flagsOf OptTotal st rs q p c' hg.good8.good7 hg.hot hp
      exact ⟨st', ⟨⟨h1, fun lib => h2 ▸ hg.good8.invK lib⟩, h3⟩, h4⟩
    · exact (direStep9 hR hGR hFL hD hc hg b m).2 p c' hp

/-- **The interpreter's `%dire` is the model's on every `CorIn` core** (`PokeDire`, the `%dire`
case of `PokeOther13`), from `PGood9` at the reached cores. -/
theorem pokeDire_of {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 OptTotal st ∧ enc flagsOf st = cr) : PokeDire Ar := by
  intro cr hc b m
  obtain ⟨st, hg, rfl⟩ := hG cr hc.2.2
  exact (direStep9 hR hGR hFL hD hc.2.2 hg b m).1

end Glue
end SkaModel
end Formalization
