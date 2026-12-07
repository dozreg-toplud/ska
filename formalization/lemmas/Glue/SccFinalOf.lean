import lemmas.Glue.SccFinalNested
import lemmas.Compiler.CompSccLoopSoft2T
import lemmas.Glue.FinalPassSure
import lemmas.Ska.SccLoopRanked

/-!
# `SccFinal` as a theorem from named leaves (track I11, LEDGER 10 row 17)

`SccFinal Ar F I` (`Glue/SccLeaf.lean`) speaks of the model results `(m, c')` of the route's
`+compile-scc`.  Here it is proved from what the gate `+compile-scc-in` returns as NOUNS.

* `FinW F st k v` (`Glue/SccFinalNested.lean`): the pair `[k v]` is a bell and the noun of the
  soft model's straight (`finishLFCS2`) at data `F` admits: the right disjunct of `SccFinal.nary`,
  as nouns.
* `SccOut F st NARY MONO M CA'`: one run returned the map `M` and the cache `CA'`:
  `CA' = [NARYU MONO REST]` (`mono.cache` kept), the pairs of `M` are pairs of `NARYU`, and every
  pair of `NARYU` is a pair of the old `NARY` or a `FinW`.
* `SccGate F st sc c0`: wherever the gate returns on the encoded sample, `SccOut` holds.
* **`sccFinal_of`** (THE DECODE): `SccFinal Ar F I` from `SccGate` at every state of `I`, for a
  route whose `+compile-scc` is the pill's gate read back (`compileSccP`; at `ArP` by `rfl`).
* **`sccGate_hit`** (THE HIT): `SccGate` when every member is in `nary.cache` (`csi_hit`): the
  gate returns the old entries and the cache unchanged.  No leaf.
* `LoopHyp` (track K35: at a rest predicate `R`, a parameter; `RNest` is the instance of
  `sccGate_loop`, the tower's `RKD .. Pf` with bells in progress the instance of a nested sample;
  **`loopGate_out`** is the gate at any `R`): the hypotheses of `csi_gate_ranked_soft2T` (track I17: the gate whose sweeps may
  compile a missing callee inside `+run-shape`, `SweepLeftT`; until then `csi_gate_ranked_soft2F`,
  whose `SweepLeft` asks every outside callee to be a hit, which is false at reached states:
  `tools/hoon/sweepleaf.txt`) at the sample and at the rest predicate
  `RNest` (track I16), each a NAMED field, and the leaf beyond it (`fdata`).  **`sccGate_loop`**
  (THE LOOP): `SccGate` from it; the entries a nested compile wrote and `mono.cache` kept are read
  off the loop's relation at `RNest` (`nested_of_rNest`: no longer a field).  The
  entries of the members are `FinEnt`s, each at its state of the model's final pass (track I14),
  through the threaded invariant (`doneInvS2`, `soft2_entries`), the returned cache is the `+uni:by` of the last member run's `nary.cache`
  with them (`UniSpec`).
* `SccCase`: the hit, the loop, or the gate fact itself (`one`: the SCC of one bell with no self
  call, where `+compile-scc-in` is the final pass alone: `csi_gate_one_soft`,
  `Compiler/CompSccOfSoftOne.lean`; not assembled here).
* **`sccFinal_of_cases`**: `SccFinal Ar F I` from `SccCase` at every state of `I`.

What is NOT proved here and is a leaf: `LoopHyp.sweepMay`, `sweepMust`, `doneCall`
(the hypotheses of the loop gate that remain), the side facts of the sample (provable at a
reached state: K's `sccLoopAtD_realS` proves their like for its own record), `fdata` (`F` holds
of the data `FinAt` of a member's `%done` compile; `FinS2 D` is the smallest such `F`,
`finS2_of`), and `SccCase.one`.  The content of the entries a nested compile writes into
`nary.cache` during the member runs is asked where they are written: in `doneCall`, stated at the
rest predicate `RNest` (the caches of the `%done` runs keep it), and, for a callee a sweep compiles,
in K's leaf `SweepMissStep` at `RNest` inside `sweepMay` / `sweepMust` (`SweepCallee`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## The nouns of a run -/

/-- **What one run of `+compile-scc-in` returns, as nouns**: the cache `CA'` is `[NARYU MONO REST]`
with the old `mono.cache`, `NARYU` and the returned map `M` are maps (track I22: with the pairs
below they decode, `strMap_of_pairs`), the pairs of `M` are pairs of `NARYU`, and every pair
of `NARYU` is a pair of the old `NARY` or a `FinW`. -/
def SccOut (F : FinData) (st : PSt) (NARY MONO M CA' : Noun) : Prop :=
  ∃ NARYU REST, CA' = C NARYU (C MONO REST) ∧ IsMap mugF NARYU ∧ IsMap mugF M ∧
    (∀ k v, Get M k v → Get NARYU k v) ∧ ∀ k v, Get NARYU k v → Get NARY k v ∨ FinW F st k v

/-- **The gate fact at a state**: wherever `+compile-scc-in` returns on the encoded sample `[sc
[code jets calls] jets-hot c0]`, `SccOut` holds of its product. -/
def SccGate (F : FinData) (st : PSt) (sc : FinMap Bell Unit) (c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)) :
    Prop :=
  ∀ M CA', nock (C csiBody (C (csiSam (FinMap.setNoun sc)
      (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) st.hot (cacheNoun c0)) compK)) csiBody
        = some (C M CA') →
    SccOut F st (c0.nary.toNoun Straight.toNoun) (c0.mono.toNoun Straight.toNoun) M CA'

/-- The pairs of the noun of a map of straights are its entries. -/
theorem get_strNoun (m : FinMap Bell (Straight (TreapMap mugF))) (b : Bell) (s : Straight (TreapMap mugF)) :
    Get (m.toNoun Straight.toNoun) b.toNoun s.toNoun ↔ m.1 b = some s := by
  rw [FinMap.get_toNoun]
  constructor
  · rintro ⟨k, v, h1, h2, h3⟩
    obtain rfl := TKey.enc_inj _ _ (show TKey.enc b = TKey.enc k from h2)
    rw [straight_toNoun_inj h3]
    exact h1
  · intro h
    exact ⟨b, s, h, rfl, rfl⟩

open Classical in
/-- **A map noun whose pairs are bells and straights is the noun of a model map** (track I22: the
decode that `CacheDec` asks of the new `nary.cache`; `isMap_ext`). -/
theorem strMap_of_pairs {N : Noun} (hm : IsMap mugF N)
    (hp : ∀ k v, Get N k v → ∃ (b : Bell) (s : Straight (TreapMap mugF)), k = b.toNoun ∧ v = s.toNoun) :
    ∃ m : FinMap Bell (Straight (TreapMap mugF)), N = m.toNoun Straight.toNoun := by
  let f : Bell → Option (Straight (TreapMap mugF)) := fun b =>
    if h : ∃ s : Straight (TreapMap mugF), Get N b.toNoun s.toNoun then some (Classical.choose h) else none
  let l : List Bell := (tapList N).filterMap fun x =>
    if h : ∃ b : Bell, ∃ v, x = C b.toNoun v then some (Classical.choose h) else none
  have hf : ∀ b, f b ≠ none → ∃ s : Straight (TreapMap mugF), Get N b.toNoun s.toNoun := by
    intro b hb
    apply Classical.byContradiction
    intro hc
    exact hb (dif_neg hc)
  have hfin : ∀ b, f b ≠ none → b ∈ l := by
    intro b hb
    obtain ⟨s, hs⟩ := hf b hb
    have hx : C b.toNoun s.toNoun ∈ tapList N := (mem_tapList hm _).2 ⟨_, _, rfl, hs⟩
    have hex : ∃ b' : Bell, ∃ v, C b.toNoun s.toNoun = C b'.toNoun v := ⟨b, _, rfl⟩
    refine List.mem_filterMap.2 ⟨_, hx, ?_⟩
    show (if h : ∃ b' : Bell, ∃ v, C b.toNoun s.toNoun = C b'.toNoun v then some (Classical.choose h) else none)
      = some b
    rw [dif_pos hex]
    obtain ⟨v, hv⟩ := Classical.choose_spec hex
    exact congrArg some (bell_toNoun_inj (Noun.cell.inj hv).1).symm
  refine ⟨⟨f, l, hfin⟩, isMap_ext hm (FinMap.isMap_toNoun _ _) fun k v =>
    Iff.trans ?_ (FinMap.get_toNoun Straight.toNoun _ k v).symm⟩
  constructor
  · intro hg
    obtain ⟨b, s, rfl, rfl⟩ := hp k v hg
    have h : ∃ s' : Straight (TreapMap mugF), Get N b.toNoun s'.toNoun := ⟨s, hg⟩
    refine ⟨b, Classical.choose h, dif_pos h, rfl, ?_⟩
    have h1 := getF_some hm (Classical.choose_spec h)
    have h2 := getF_some hm hg
    rw [h1] at h2
    simp only [Option.some.injEq, Noun.cell.injEq, true_and] at h2
    exact h2.symm
  · rintro ⟨b, s, hb, rfl, rfl⟩
    have hb' : f b = some s := hb
    obtain ⟨s', hs'⟩ := hf b (by rw [hb']; simp)
    have h : ∃ s' : Straight (TreapMap mugF), Get N b.toNoun s'.toNoun := ⟨s', hs'⟩
    have e : f b = some (Classical.choose h) := dif_pos h
    rw [e] at hb'
    obtain rfl := Option.some.inj hb'
    exact Classical.choose_spec h

/-- **From the nouns to the maps** (track K58: cut out of `sccFinal_of`, for `+compile-unary` too):
if the new `mono.cache` noun is the old one and every pair of the new `nary.cache` noun is an old
pair or a `FinW`, then every straight of the new `mono.cache` is an old one and every straight of
the new `nary.cache` is an old one or `finishLFCS2` at data `F` admits. -/
theorem writes_of_nouns {F : FinData} {st : PSt} {c c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (e : c'.mono.toNoun Straight.toNoun = c.mono.toNoun Straight.toNoun)
    (hnary : ∀ k v, Get (c'.nary.toNoun Straight.toNoun) k v →
      Get (c.nary.toNoun Straight.toNoun) k v ∨ FinW F st k v) :
    (∀ b' s, Treap.get c'.mono b' = some s → Treap.get c.mono b' = some s) ∧
    ∀ b' s, Treap.get c'.nary b' = some s → Treap.get c.nary b' = some s ∨
      ∃ env nm ord pes cape data, F st b' env nm ord pes ∧ b'.less = Sock.mk cape data ∧
        (realOf st.long.code b').isSome ∧
        Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b', np)) = some s := by
  refine ⟨fun b' s h => (get_strNoun _ _ _).1 (e ▸ (get_strNoun c'.mono b' s).2 h), fun b' s h => ?_⟩
  rcases hnary _ _ ((get_strNoun c'.nary b' s).2 h) with h1 | ⟨b2, env, nm, ord, pes, cape, data, s2, hk, hv, hF, hl, hr,
    hfin⟩
  · exact Or.inl ((get_strNoun _ _ _).1 h1)
  · obtain rfl : b' = b2 := TKey.enc_inj _ _ (show TKey.enc b' = TKey.enc b2 from hk)
    obtain rfl := straight_toNoun_inj hv
    exact Or.inr ⟨env, nm, ord, pes, cape, data, hF, hl, hr, hfin⟩

/-- **THE DECODE: `SccFinal` from the gate fact**, for a route whose `+compile-scc` is the pill's
gate read back. -/
theorem sccFinal_of {Ar : ArmsP} (hAr : Ar.compileScc = compileSccP flagsOf) {F : FinData} {I : PSt → Prop}
    (hG : ∀ (st : PSt) b (e : VarEntry FinMap) q, I st → FinMap.get st.long.code b = some e →
      Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
      SccGate F st q.1 { st.cache with sccs := q.2 }) : SccFinal Ar F I := by
  have key : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
      Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
      Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
      c'.mono.toNoun Straight.toNoun = st.cache.mono.toNoun Straight.toNoun ∧
      (∀ k v, Get (m.toNoun Straight.toNoun) k v → Get (c'.nary.toNoun Straight.toNoun) k v) ∧
      ∀ k v, Get (c'.nary.toNoun Straight.toNoun) k v →
        Get (st.cache.nary.toNoun Straight.toNoun) k v ∨ FinW F st k v := by
    intro st b e q m c' hi he hn hq hs
    rw [hAr] at hs
    obtain ⟨NARYU, REST, hca, -, -, hret, hnary⟩ := hG st b e q hi he hn hq _ _ (compileSccP_csi hs)
    simp only [cacheNoun, Noun.cell.injEq] at hca
    obtain ⟨e1, e2, -⟩ := hca
    rw [e1]
    exact ⟨e2, hret, hnary⟩
  refine ⟨fun st b e0 q m c' hi he hn hq hs b' s h => ?_, fun st b e0 q m c' hi he hn hq hs b' s h => ?_,
    fun st b e0 q m c' hi he hn hq hs b' s h => ?_⟩
  · obtain ⟨e, -, hnary⟩ := key st b e0 q m c' hi he hn hq hs
    exact (writes_of_nouns e hnary).1 b' s h
  · obtain ⟨-, hret, -⟩ := key st b e0 q m c' hi he hn hq hs
    exact (get_strNoun _ _ _).1 (hret _ _ ((get_strNoun m b' s).2 h))
  · obtain ⟨e, -, hnary⟩ := key st b e0 q m c' hi he hn hq hs
    exact (writes_of_nouns e hnary).2 b' s h

/-! ## The hit -/

theorem lastVal_mem {k v : Noun} : ∀ {l : List (Noun × Noun)}, lastVal k l = some v → (k, v) ∈ l
  | [], h => by simp [lastVal] at h
  | (k', v') :: rest, h => by
    simp only [lastVal] at h
    cases e : lastVal k rest with
    | some w =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      exact List.mem_cons_of_mem _ (lastVal_mem e)
    | none =>
      rw [e] at h
      by_cases hk : k' = k
      · simp only [hk, if_true, Option.some.injEq] at h
        subst hk h
        exact List.mem_cons_self
      · simp [hk] at h

/-- A key of a list has a last value in the list of the pairs `(b, vals b)`. -/
theorem lastVal_map_mem (vals : Noun → Noun) {k : Noun} : ∀ {l : List Noun}, k ∈ l →
    lastVal k (l.map fun b => (b, vals b)) = some (vals k)
  | [], h => by simp at h
  | a :: rest, h => by
    simp only [List.map_cons, lastVal]
    by_cases hk : k ∈ rest
    · rw [lastVal_map_mem vals hk]
    · have e : a = k := by
        rcases List.mem_cons.1 h with h | h
        · exact h.symm
        · exact absurd h hk
      cases e' : lastVal k (rest.map fun b => (b, vals b)) with
      | some w =>
        obtain ⟨k', hk', e2⟩ := List.mem_map.1 (lastVal_mem e')
        simp only [Prod.mk.injEq] at e2
        exact absurd (e2.1 ▸ hk') hk
      | none => simp [e]

/-- **THE HIT, AS A RUN** (track I22: cut out of `sccGate_hit`, which kept only the conditional
fact): when every member is in `nary.cache` the gate RETURNS (`csi_hit`), a map `OUT` of old
entries and the cache unchanged, and `OUT` holds the entry of EVERY member (so on an SCC of two
bells it is no one-entry map: `Glue.topDecSh_hit_false`). -/
theorem csi_hit_at (st : PSt) (sc : FinMap Bell Unit)
    (c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)) (hhit : ∀ b, sc.1 b = some () → (c0.nary.1 b).isSome) :
    ∃ OUT, nock (C csiBody (C (csiSam (FinMap.setNoun sc)
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) st.hot (cacheNoun c0)) compK)) csiBody
          = some (C OUT (cacheNoun c0)) ∧ IsMap mugF OUT ∧
      (∀ k v, Get OUT k v → Get (c0.nary.toNoun Straight.toNoun) k v) ∧
      ∀ b s, sc.1 b = some () → c0.nary.1 b = some s → Get OUT b.toNoun s.toNoun := by
  have hmap : IsMap mugF (c0.nary.toNoun Straight.toNoun) := FinMap.isMap_toNoun _ _
  let vals : Noun → Noun := fun k => match getF mugF k (c0.nary.toNoun Straight.toNoun) with
    | some (Noun.cell _ v) => v
    | _ => A 0
  have hv : ∀ k ∈ tapList (FinMap.setNoun sc),
      getF mugF k (c0.nary.toNoun Straight.toNoun) = some (C (A 0) (vals k)) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := (FinMap.has_setNoun sc k).1 ((mem_tapList_set (FinMap.isSet_setNoun sc) k).1 hk)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hhit b hb)
    have hg := getF_some hmap ((get_strNoun c0.nary b s).2 hs)
    show _ = some (C (A 0) (vals (TKey.enc b)))
    have e : vals (TKey.enc b) = s.toNoun := by
      show (match getF mugF (TKey.enc b) (c0.nary.toNoun Straight.toNoun) with
        | some (Noun.cell _ v) => v
        | _ => A 0) = _
      rw [show TKey.enc b = b.toNoun from rfl, hg]
    rw [e]
    exact hg
  obtain ⟨OUT, hgas, hmO, hget⟩ := gasF_spec (mug := mugF)
    ((tapList (FinMap.setNoun sc)).map fun b => (b, vals b)) (A 0) IsMap.nil
  have hh := csi_hit (FinMap.setNoun sc) (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) st.hot
    (c0.nary.toNoun Straight.toNoun) (C (c0.mono.toNoun Straight.toNoun) (C (c0.sccs.toNoun FinMap.setNoun)
      (C c0.rest.1 c0.rest.2))) OUT (Tree.of_isSet (FinMap.isSet_setNoun sc)) vals hv hgas
  refine ⟨OUT, hh, hmO, fun k v hg => ?_, fun b s hb hs => ?_⟩
  · rcases (hget k v).1 hg with h1 | ⟨-, h2⟩
    · obtain ⟨k', hk', e'⟩ := List.mem_map.1 (lastVal_mem h1)
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact getF_get_map hmap (hv _ hk')
    · exact absurd h2 (by simp [get_nil])
  · have hk : b.toNoun ∈ tapList (FinMap.setNoun sc) :=
      (mem_tapList_set (FinMap.isSet_setNoun sc) _).2 ((FinMap.has_setNoun sc _).2 ⟨b, hb, rfl⟩)
    have h3 := (getF_some hmap ((get_strNoun c0.nary b s).2 hs)).symm.trans (hv _ hk)
    have e : s.toNoun = vals b.toNoun := (Noun.cell.inj (Option.some.inj h3)).2
    rw [e]
    exact (hget _ _).2 (Or.inl (lastVal_map_mem vals hk))

/-- **THE HIT: the gate fact when every member is in `nary.cache`** (`csi_hit_at`): the gate returns
the old entries of the members and the cache unchanged.  No leaf. -/
theorem sccGate_hit (F : FinData) (st : PSt) (sc : FinMap Bell Unit)
    (c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)) (hhit : ∀ b, sc.1 b = some () → (c0.nary.1 b).isSome) :
    SccGate F st sc c0 := by
  intro M CA' hn
  obtain ⟨OUT, hh, hmO, hO, -⟩ := csi_hit_at st sc c0 hhit
  have e : (some (C M CA') : Option Noun) = some (C OUT (cacheNoun c0)) := hn.symm.trans hh
  simp only [Option.some.injEq, Noun.cell.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, rfl, FinMap.isMap_toNoun _ _, hmO, hO, fun k v hg => Or.inl hg⟩

/-! ## The loop -/

/-- **The side facts of the sample of the loop gate** (track I14: cut out of `LoopHyp`, which
`extends` it): what `csi_gate_ranked_soft2T` asks of the nouns of the sample, of the configuration
and of the start state, beside its gates.  `loopSide_of` (`Glue/SccFinalSide.lean`) derives all of
them from the invariant of the cache (`AgreeIP`, the rest predicate), the `sccs` entry of the SCC and
the rings of `call.cole`.  Track I16: over the rest predicate `R` of the gate (`cell`, `q0`).
Track I18: `hot`, no ring of `call.cole` has an entry in `jets-hot` (at a state of `I17` `jets-hot`
is `~`, `PGood9.hot`): with `cole` and `coleEnv` it gives K's `RinAt` of every bell in a member's
sweep run (`rinAt_sweep`), which is what the sweeps ask of a callee's `call.cole` entry. -/
structure LoopSide (snd : Nomm → NeedOrd → Bool) (SCC CODE JETS CALLS JH NARY CR : Noun) (r : RealCfg) (xs : ShapeX)
    (order : List Noun) (kids : Noun → List Noun) (env : Comp.CallEnv) (R : GenRest → Prop)
    (P : Noun → Prop) (x : GenRest) (st0 : St Noun NeedOrd) (COLE : Noun) : Prop where
  sam : SamOK SCC CALLS NARY
  miss : ∃ b ∈ tapList SCC, getF mugF b NARY = some (A 0)
  cfg : CfgOf (cfgRealSS2 r xs snd order kids) SCC (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
  bell : ∀ k ∈ tapList SCC, ∃ b' : Bell, b'.toNoun = k
  mem : ∀ b ∈ r.scc, b ∈ tapList SCC
  fresh : ∀ b ∈ r.scc, ∀ N u, slot? 31 x.cache = some N → getF mugF b N ≠ some (C (A 0) u)
  scc : r.scc = tapList SCC
  prog : ∀ k ∈ tapList SCC, ¬ P k
  envEq : r.env = env
  ring : ∀ b, RinOk (r.env.ring b)
  cole : slot? 190 (C JETS CALLS) = some COLE
  coleEnv : ∀ b : Bell, getF mugF b.toNoun COLE = some (unitNoun id (r.env.ring b))
  hot : ∀ (b : Bell) (u : Noun), r.env.ring b = some u → getF mugF u JH = some (A 0)
  set : ∀ k, hasInF mugF k SCC = some (decide (k ∈ r.scc))
  code : CodeNomms xs.cod CODE
  cell : ∀ CA, QK env R P SCC x CA → ∃ NR REST, CA = C NR REST ∧ IsMap mugF NR
  ml0 : ∀ b, st0.ml b = none
  sure0 : SureHolds r.scc st0.sure (C NARY CR)
  q0 : QK env R P SCC x (C NARY CR)

/-- **The loop gate's own hypotheses at a sample, each a named leaf** (track I17: cut out of
`LoopHyp`, which `extends` it, so that the assembly at a reached state, `sccCase_at17` of
`Glue/SccFinalSide.lean`, can ask them as one record): at a rest predicate `R` (track K35: a
PARAMETER; until then it was `RNest F st NARY MONO SC0 inl` of track I16: `RK`, `mono.cache` is
`MONO`, every pair of `nary.cache` is a pair of `NARY` or a `FinW`, NO bell in progress.  A nested
`+compile-scc-in` runs with the outer SCCs' members in progress, and that set is inert for it
(the author, digest [466]): its instance is `Compiler.RKD SC0 (nestKindOf F st N MONO) inl Pf` at
any `Pf`, `Glue/SccNestCallee.lean`; `RNest` is the instance `sccGate_loop` and `SccCase.loop`
take).  `Rs` is the rest predicate of the CONCLUSION of the two sweep leaves: `LoopHyp` takes
`Rs := R`; at `Rs := fun _ => False` K's miss leaf `SweepMissStep` inside `SweepLeftT` is vacuous
(its premise `SweepMissK` holds `Rs` of a rest), so `LoopOwn` there asks the STATIC part of the
sweeps only, and `Glue.loopOwn_of_below` gives `Rs := R` at the tower's `RKD .. Pf` from the
induction hypothesis of the height (`Compiler.sweepLeftT_of_below`).  `sweepMay`, `sweepMust` (track
A's sweeps), `doneCall` (K's run link and the model's answers per `%done` call) are the hypotheses
of `csi_gate_ranked_soft2T` (its `Ranked` is the theorem `ranked_real`).  `fdata`: `F` admits the data of the `%done`
compile of a member (`FinAt`: the run, its shape, the finish) at the state the model's final pass
has reached before that member, from the state `sw` the model's sweeps left (track I14: before, at
any state of the model), and the bell is a key of `code`.  What was the field `nested` until track
I16 (the cache the gate returns keeps `mono.cache`, and every pair of its `nary.cache` that is no
pair of the returned map is an old one or a `FinW`) is `nested_of_rNest` on the gate's own
conclusion; its content is asked in `doneCall`, whose `MemDoneCallS2` at `RNest` says that the
caches of a `%done` run (a nested compile of a callee's SCC writes there) keep `RNest`.
Track I17: `sweepMay` / `sweepMust` are `SweepLeftT` (`Compiler/CompRunShapeSweepT.lean`), not
`SweepLeft`: a direct callee outside the SCC need not be a hit of `nary.cache` at the cache of
`+inlined`; it takes K's leaf `SweepMissStep` at `RNest` (a miss inside `+run-shape` is compiled to
a cache that keeps `RNest` and the members' keys).  `SweepLeft` was false at reached states: the
first sweep compiles such a callee (`tools/hoon/sweepleaf.txt`: 513 direct calls of 10,208 on ten
corpora, 7 on the 18 formulas of `sccloop.py`; the smallest input is its case `miss1`).  Until
track I18 both asked that the callee has NO entry in `call.cole` (LEDGER 10.3 F6), which is false
where a loop calls a registered (`~/`) gate, itself included (60 calls there, case `ring1`).  That
clause is gone from `SweepCallLeftT` / `MeanLeftT`: the branch takes K's `RinAt` (any entry, no hot
driver), which the gate proves of every bell from the side facts `cole`, `coleEnv`, `hot`
(`rinAt_sweep`).  So a sweep's direct call or `%mean` to a registered bell is inside the leaves. -/
structure LoopOwn (F : FinData) (st : PSt) (SCC CODE JETS CALLS JH NARY CR : Noun) (r : RealCfg) (xs : ShapeX)
    (order : List Noun) (kids : Noun → List Noun) (nout : Noun → NeedOrd) (env : Comp.CallEnv)
    (inl : Noun → Option Nomm) (Rs R : GenRest → Prop) (P : Noun → Prop) (x : GenRest) (st0 : St Noun NeedOrd) :
    Prop where
  /-- PILL LINK, static at `Rs := fun _ => False`: a `%may` compile of a member (`+inlined`
  returns the member's nomm and keeps the cache's invariant, the nomm is in the sweep class
  `RsClsF`, every callee has a code entry, a callee outside the SCC is not in progress and has a
  need in `env`, the model's `+run-shape` answers).  At `Rs := R` also K's `SweepMissStep` per
  outside callee, a theorem from `CCBelowD` (`Compiler.sweepLeftT_of_below`).
  Track K56: ASKED AT THE STATES OF THE `%may` SWEEP ONLY (`Compiler.MaySt`: after a prefix of
  `order` from `st0`); the loop gate runs a `%may` compile nowhere else (`may_roll`). -/
  sweepMay : ∀ (s : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
    MaySt (cfgRealSS2 r xs (snP st.long) order kids) st0 s →
    LoopRS r.scc (fun _ => []) nout (QK env R P SCC x) s.ml s.sure ML CACHE →
    SweepLeftT r xs order kids inl env Rs P SCC x Mode.may (fun _ => NeedOrd.none) (A 0) s
      SCC CODE (C JETS CALLS) JH b ML CACHE
  /-- PILL LINK, NOT static: the `%done` compile of a member, `MemDoneCallS2`: `+inlined`, the
  model's run `runLCS2` answers, K's threaded run link `CompRunAtXTS` of the member's nomm from the
  cache of `+inlined` to caches that keep `QK` at `R` (so the nested compiles of its callees keep
  `R`: under the tower this takes `CCBelowD` at the height of the SCC), and the model's finish
  (`shapeCol`, `needOrdAllocRegs`, `sureOf`, `finishLFCS2`).  Theorems that give it at `RKD .. Pf`:
  `Compiler.memDoneCallS2_of_link`, `memDoneCallS2_of_softChain` (one nomm class each).
  Track K55 (K54's 1.2): ASKED AT THE STATES OF THE FINAL PASS ONLY, in the form of the one fact of
  those states the member class needs: at every member the state's entry of `sure.cache` is the
  callers' (final) sure need; and as the fact itself (`FinalSt`: `s` is the state after a prefix of
  the model's final pass), which is where the model's `%done` run has to answer.  The loop gate discharges the premise at every state its final pass
  goes through (`final_pass_sure_env`, from the leaf `henv`); at a state of a sweep, where the entry
  of a member is not final yet, `SofIsTest` of the member run can fail and nothing is asked. -/
  doneCall : ∀ (s : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
    FinalSt (cfgRealSS2 r xs (snP st.long) order kids) st0 s →
    (∀ c : Bell, c.toNoun ∈ r.scc → s.sure c.toNoun = some (env.sure c)) →
    LoopR r.scc (fun _ => []) nout (QK env R P SCC x) s.ml s.sure ML CACHE →
    MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout env R P SCC x s
      keep (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (A 0) csiBody SCC CODE (C JETS CALLS) JH (C NARY CR)
      b ML CACHE
  /-- PILL LINK, static at `Rs := fun _ => False`: a `%must` compile of a member, as `sweepMay`,
  against the `top` of the `%may` sweep.  Track K56: ASKED AT THE STATES OF THE `%must` SWEEPS ONLY
  (`Compiler.MustSt`: after a prefix of `order` in a sweep the model's loop starts; `trap_loop`). -/
  sweepMust : ∀ TOP, TopN (maySweep (cfgRealSS2 r xs (snP st.long) order kids) st0).ml TOP →
    ∀ (s : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
    MustSt (cfgRealSS2 r xs (snP st.long) order kids) st0 s →
    LoopRS r.scc (fun _ => []) nout (QK env R P SCC x) s.ml s.sure ML CACHE →
    SweepLeftT r xs order kids inl env Rs P SCC x Mode.must
      (topOf (cfgRealSS2 r xs (snP st.long) order kids) (maySweep (cfgRealSS2 r xs (snP st.long) order kids) st0)) TOP s
      SCC CODE (C JETS CALLS) JH b ML CACHE
  /-- MODEL FACT: `F` admits the data of a member's `%done` compile at the state the model's final
  pass has reached (`FinS2 D` is the smallest such `F`, `finS2_of`), and the bell is a key of
  `code`.  Track L3 (2026-12-07, a NARROWING): `F` admits it at an environment `env'` that agrees with
  the pass's where the final pass reads it (`Comp.FinOn`: `sof` at the arguments the soft run passes,
  the needs where `EnvOn` reads them), no longer at the pass's environment itself (which no `F` that
  is the table's can admit: `finT_gate_need`, `fix_gate_sof` in `Glue/LeftModel.lean`); the entry
  written is the same (`Comp.FinOn.finish`). -/
  fdata : ∀ (n : Nat) (sw : St Noun NeedOrd) (pre post : List Noun) (cape : Cape) (DATA FOL : Noun) (nm : Nomm)
    (ord : NeedOrd) (pes : Option NeedOrd),
    sweepsOf (cfgRealSS2 r xs (snP st.long) order kids) n st0 = some sw →
    r.scc = pre ++ C (C cape.toNoun DATA) FOL :: post →
    FinAt { r with laze := lazeReal xs } (snP st.long) order kids
      (pre.foldl (doneStep r xs (snP st.long) order kids) sw) (C (C cape.toNoun DATA) FOL) cape DATA nm ord pes →
    (∃ env', F st ⟨Sock.mk cape DATA, FOL⟩ env' nm ord pes ∧
      Comp.FinOn (envDoneS2 { r with laze := lazeReal xs } (snP st.long) order kids
        (pre.foldl (doneStep r xs (snP st.long) order kids) sw)) env' nm ⟨Sock.mk cape DATA, FOL⟩ pes) ∧
      (realOf st.long.code ⟨Sock.mk cape DATA, FOL⟩).isSome

/-- **The hypotheses of the loop gate `csi_gate_ranked_soft2T` at a sample, each a named leaf**:
the side facts of the sample (`LoopSide`: `sam` .. `q0`), the gate's own hypotheses and the leaf
beyond it (`LoopOwn`: `sweepMay`, `doneCall`, `sweepMust`, `fdata`; the model's loop ends by `ranked_real`), and `loop` (the SCC
is not one bell with no self call: the case `sccCase_split` leaves). -/
structure LoopHyp (F : FinData) (st : PSt) (SCC CODE JETS CALLS JH NARY CR : Noun) (r : RealCfg) (xs : ShapeX)
    (order : List Noun) (kids : Noun → List Noun) (nout : Noun → NeedOrd) (env : Comp.CallEnv)
    (inl : Noun → Option Nomm) (R : GenRest → Prop) (P : Noun → Prop) (x : GenRest) (st0 : St Noun NeedOrd)
    (COLE : Noun) : Prop
    extends LoopSide (snP st.long) SCC CODE JETS CALLS JH NARY CR r xs order kids env R P x st0 COLE,
      LoopOwn F st SCC CODE JETS CALLS JH NARY CR r xs order kids nout env inl R R P x st0 where
  loop : (∀ n, SCC ≠ C n (C (A 0) (A 0))) ∨ ∃ n, SCC = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n

/-- **MODEL FACT, NAMED, NOT PROVED (track I23): the environment reads, at the members, what the
model's loop ends with.**  For the configuration `cfgRealSS2 r xs snd order kids` and the start
state `st0`: wherever the model's loop `compileSccIn` returns a state `s`, `env.need` of a member
is its need `s.ml` and `env.sure` its `s.sure`.  No statement about the pill.  It is the hypothesis
`henv` of `loopGate_agree`, the argument `henv` of `SccCase.loop`, and in content the field `henv`
of `Glue.NestLoopLeaves` (the table's own configuration: `tabOf_agree`).  It rests on the invariant
the author was asked about there: the entries of `nary.cache` / `sure.cache` are final once the
`+compile-scc-in` that made them has returned. -/
def LoopEnvIs (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (r : RealCfg) (xs : ShapeX) (order : List Noun)
    (kids : Noun → List Noun) (st0 : St Noun NeedOrd) : Prop :=
  ∀ (rk : Ranked (cfgRealSS2 r xs snd order kids)) (s : St Noun NeedOrd),
    compileSccIn (cfgRealSS2 r xs snd order kids) false (rk.fuel st0) st0 = some s →
    ∀ b' : Bell, b'.toNoun ∈ r.scc →
      env.need b' = s.ml b'.toNoun ∧ ∀ v, s.sure b'.toNoun = some v → env.sure b' = v

/-- **THE LOOP GATE AT ANY REST PREDICATE, with the entries of the members** (track K35; it was
the first half of the proof of `sccGate_loop`, at `RNest`): from `LoopHyp` at a rest predicate `R`
with `RestOK`, `csi_gate_ranked_soft2T` at the invariant `doneInvS2` returns `[M [NARYU REST]]` on
the sample, with the loop's relation at its last cache `[NR REST]`, `NARYU` the `+uni:by` of `NR`
and `M`, and EVERY PAIR OF `M` A `FinW` (`soft2_entries`: each entry of a member is a `FinEnt`, so
a `FinW` by `fdata`).  Track I22: also what the gate says of the two maps (`NR` and `NARYU` are maps)
and of the keys of `M` (the model's `ml` is defined exactly at the members), which `sccRet_of_case`
needs for `RK` of the returned cache (`rk_uni`), and that `s` is the state the MODEL's loop returns
(what a leaf `henv` of the environment speaks of: `loopGate_agree`).  `sccGate_loop` is the instance at `RNest`; the kind's leaf of a nested
sample (`Glue.kindLeafAt_loop`) is the instance at the tower's `RKD .. Pf`. -/
theorem loopGate_out {F : FinData} {st : PSt} {SCC CODE JETS CALLS JH NARY CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {SC0 : Noun}
    {inl : Noun → Option Nomm} {R : GenRest → Prop} [RestOK SC0 inl R] {P : Noun → Prop} {x : GenRest}
    {st0 : St Noun NeedOrd} {COLE : Noun}
    (h : LoopHyp F st SCC CODE JETS CALLS JH NARY CR r xs order kids nout env inl R P x st0 COLE)
    (henv : LoopEnvIs env (snP st.long) r xs order kids st0) :
    ∃ (M NR REST NARYU : Noun) (s : St Noun NeedOrd),
      LoopRS r.scc (fun _ => []) nout (QK env R P SCC x) s.ml s.sure M (C NR REST) ∧ UniSpec NR M NARYU ∧
      nock (C csiBody (C (csiSam SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) compK)) csiBody
        = some (C M (C NARYU REST)) ∧
      (∀ k v, Get M k v → FinW F st k v) ∧
      IsMap mugF NR ∧ IsMap mugF NARYU ∧ (∀ b ∈ r.scc, (s.ml b).isSome) ∧ (∀ k, k ∉ r.scc → s.ml k = none) ∧
      ∃ rk : Ranked (cfgRealSS2 r xs (snP st.long) order kids),
        compileSccIn (cfgRealSS2 r xs (snP st.long) order kids) false (rk.fuel st0) st0 = some s := by
  have rk := ranked_real r xs (snP st.long) order kids
  have hdc : ∀ (s : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
      (FinalSt (cfgRealSS2 r xs (snP st.long) order kids) st0 s ∧
        ∀ c : Bell, c.toNoun ∈ r.scc → s.sure c.toNoun = some (env.sure c)) →
      LoopR r.scc (fun _ => []) nout (QK env R P SCC x) s.ml s.sure ML CACHE →
      MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout env R P SCC x s
        keep (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (A 0) csiBody SCC CODE (C JETS CALLS) JH (C NARY CR)
        b ML CACHE := fun s keep b ML CACHE hb hd => h.doneCall s keep b ML CACHE hb hd.1 hd.2
  obtain ⟨s, hs, hsome, hout, M, NR, REST, NARYU, hLR, hNR, hNU, hus, hgate, m, hm, hneed, sw, hsw, hJ⟩ :=
    csi_gate_ranked_soft2T r xs (snP st.long) order kids rk nout env R P x SCC CODE JETS CALLS JH NARY CR h.sam
      h.miss h.loop h.cfg h.bell h.mem h.fresh h.scc h.prog h.envEq h.ring COLE h.cole h.coleEnv h.hot h.set h.code
      h.sweepMay
      hdc st0 h.sweepMust h.cell h.ml0 h.sure0 h.q0
      (doneInvS2 r xs (snP st.long) order kids nout env R P x SCC CODE JETS CALLS JH NARY CR h.mem
        h.fresh h.ring COLE h.cole h.coleEnv hdc)
      (fun sw hsw hcov pre post e => ⟨⟨_, sw, pre, post, hsw, e, rfl⟩, fun cb hcb => final_pass_sure_env _ _ _ env
        (fun s hs b' hb' => (henv rk s hs b' hb').2) sw hsw hcov pre post e cb hcb⟩)
      (fun _ h => h) (fun _ h => h)
  obtain ⟨-, hent⟩ := soft2_entries (scc := r.scc) hLR hout hJ
  refine ⟨M, NR, REST, NARYU, s, hLR, hus, hgate, fun k v h1 => ?_, hNR, hNU, hsome, hout, rk, hs⟩
  obtain ⟨pre, post, hsplit, cape, DATA, FOL, nm, ord, pes, sv, rfl, hat, hfin, rfl⟩ := hent k v h1
  obtain ⟨⟨env', hF, hE⟩, hr⟩ := h.fdata _ sw pre post cape DATA FOL nm ord pes hsw hsplit hat
  exact ⟨⟨Sock.mk cape DATA, FOL⟩, env', nm, ord, pes, cape, DATA, sv, rfl, rfl, hF, rfl, hr,
    (Comp.FinOn.finish (S := CSet) (Map := TreapMap mugF) hE (snP st.long) TreapMap.tap ord cape _).symm.trans hfin⟩

/-- **`AgreeIP` after the gate's `+uni:by`** (track I22; the PILL HALF of the leaf `agree` of the
gate record, cut out of the proof of K's `calleeCompiled_scc`, which has it inline for its own
gate): the loop's last cache `[NR REST]` agrees with `env` with the members in progress, the
returned map `M` holds exactly the needs `ml` of the members, `sure.cache` holds their `sure`, and
`NARYU` is the union.  So the returned cache agrees with `env` with the members no longer in
progress, PROVIDED `env` reads `ml` and `sure` at the members (`henv`: a fact of the MODEL and of
the environment, no statement about the pill). -/
theorem agreeIP_uni {env : Comp.CallEnv} {P : Noun → Prop} {S NR REST M NARYU xs xf : Noun} {bs : List Noun}
    {ml sure : Noun → Option NeedOrd} (hbs : bs = tapList S)
    (hAq : AgreeIP env (fun k => P k ∨ k ∈ tapList S) ⟨C NR REST, xs, xf⟩)
    (hml : MlExact ml M) (hsh : SureHolds bs sure (C NR REST)) (hNU : IsMap mugF NARYU)
    (hus : UniSpec NR M NARYU) (hsome : ∀ k ∈ bs, (ml k).isSome) (hout : ∀ k, k ∉ bs → ml k = none)
    (hssome : ∀ k ∈ bs, (sure k).isSome)
    (henv : ∀ b' : Bell, b'.toNoun ∈ bs →
      env.need b' = ml b'.toNoun ∧ ∀ v, sure b'.toNoun = some v → env.sure b' = v) :
    AgreeIP env P ⟨C NARYU REST, xs, xf⟩ := by
  subst hbs
  have hmemM : ∀ k v, Get M k v → k ∈ tapList S := by
    intro k v hv
    obtain ⟨n, t, hn, -⟩ := hml.2.1 k v hv
    refine Classical.byContradiction fun hk => ?_
    rw [hout k hk] at hn
    cases hn
  obtain ⟨hns', NRa, MOa, SCa, INLa, SUa, hca, hnra, hsua, haga, hsaa⟩ := hAq
  obtain ⟨ea1, ea2⟩ := Noun.cell.inj hca
  subst ea1
  obtain ⟨S31, hS31, hall⟩ := hsh
  have eS : S31 = SUa := by
    rw [ea2] at hS31
    simpa [nock_exec] using hS31.symm
  subst eS
  refine ⟨hns', NARYU, MOa, SCa, INLa, S31, congrArg (C NARYU) ea2, hNU, hsua, fun b' u hu => ?_,
    fun b' v hv hP => ?_⟩
  · rcases (hus _ _).1 (getF_get_map hNU hu) with hm | ⟨hn, -⟩
    · obtain ⟨n, t, hn, rfl⟩ := hml.2.1 _ _ hm
      have hb'S := hmemM _ _ hm
      refine ⟨⟨n, by rw [(henv b' hb'S).1, hn], by simp [nock_exec]⟩, ?_⟩
      rcases hall _ hb'S with ⟨v, -, hgv⟩ | ⟨hv, -⟩
      · exact ⟨_, hgv⟩
      · have := hssome _ hb'S
        rw [hv] at this
        cases this
    · exact haga b' u (getF_some hnra hn)
  · by_cases hbS' : b'.toNoun ∈ tapList S
    · rcases hall _ hbS' with ⟨w, hw, hgw⟩ | ⟨hw, -⟩
      · rw [hv] at hgw
        simp only [Option.some.injEq, Noun.cell.injEq, true_and] at hgw
        subst hgw
        refine ⟨by rw [(henv b' hbS').2 w hw], ?_⟩
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hsome _ hbS')
        obtain ⟨t, hg⟩ := hml.2.2 _ _ hn
        exact ⟨_, uni_M hNU hus hg⟩
      · have := hssome _ hbS'
        rw [hw] at this
        cases this
    · obtain ⟨h1, u, hu⟩ := hsaa b' v hv (fun h => h.elim hP hbS')
      exact ⟨h1, uni_key hnra hNU hus hu⟩

/-- **THE LOOP GATE KEEPS THE AGREEMENT WITH THE ENVIRONMENT** (track I22, the pill half of the
leaf `agree`): from `LoopHyp` at any rest predicate and the model fact `henv` (the environment
reads, at the members, the need and the `sure` the MODEL's loop ends with: what `tabOf_agree` is
at the table's own configuration), the gate returns a cache that has `AgreeIP env P`.  At the top
(`P := fun _ => False`) that is `AgreeE` (`agreeE_of_IP`).  Wired since track I23: `sccRet_of_case` (the same step, on the run
`loopGate_out` gives) at the environment `env` of `SccCase`, a parameter now. -/
theorem loopGate_agree {F : FinData} {st : PSt} {SCC CODE JETS CALLS JH NARY CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {SC0 : Noun}
    {inl : Noun → Option Nomm} {R : GenRest → Prop} [RestOK SC0 inl R] {P : Noun → Prop} {x : GenRest}
    {st0 : St Noun NeedOrd} {COLE : Noun}
    (h : LoopHyp F st SCC CODE JETS CALLS JH NARY CR r xs order kids nout env inl R P x st0 COLE)
    (henv : LoopEnvIs env (snP st.long) r xs order kids st0) :
    ∃ M CA', nock (C csiBody (C (csiSam SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) compK)) csiBody
        = some (C M CA') ∧ AgreeIP env P ⟨CA', x.soft, x.sofs⟩ := by
  obtain ⟨M, NR, REST, NARYU, s, hLR, hus, hgate, -, -, hNU, hsome, hout, rk, hs⟩ := loopGate_out h henv
  exact ⟨M, C NARYU REST, hgate, agreeIP_uni h.scc hLR.1.2.2.2.1 hLR.1.1 hLR.1.2.1 hNU hus hsome hout
    (compileSccIn_sure_some _ _ _ s hs) (henv rk s hs)⟩

/-- **THE LOOP: the gate fact on a cache miss of an SCC that goes through the loop**, from
`LoopHyp` at the rest predicate `RNest` of the sample: `loopGate_out` (the entries of the members
are `FinW`s), the rest of the new `nary.cache` by `UniSpec` and `nested_of_rNest` (the loop's
relation at its last cache holds `RNest`). -/
theorem sccGate_loop {F : FinData} {st : PSt} {sc : FinMap Bell Unit}
    {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)} {CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun}
    {kids : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {SC0 : Noun} {inl : Noun → Option Nomm}
    {P : Noun → Prop} {x : GenRest} {st0 : St Noun NeedOrd} {COLE : Noun}
    (hc : cacheNoun c0 = C (c0.nary.toNoun Straight.toNoun) CR)
    (h : LoopHyp F st (FinMap.setNoun sc) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
      (c0.nary.toNoun Straight.toNoun) CR r xs order kids nout env inl
      (RNest F st (c0.nary.toNoun Straight.toNoun) (c0.mono.toNoun Straight.toNoun) SC0 inl) P x st0
      COLE) (henv : LoopEnvIs env (snP st.long) r xs order kids st0) : SccGate F st sc c0 := by
  intro M0 CA' hn
  obtain ⟨M, NR, REST, NARYU, s, hLR, hus, hgate, hM, -, hNU, -⟩ := loopGate_out h henv
  rw [hc] at hn
  have e : (some (C M0 CA') : Option Noun) = some (C M (C NARYU REST)) := hn.symm.trans hgate
  simp only [Option.some.injEq, Noun.cell.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨⟨REST', rfl⟩, hnest⟩ := nested_of_rNest hLR hus
  refine ⟨NARYU, REST', rfl, hNU, hLR.1.1.1, fun k v hg => (hus k v).2 (Or.inl hg), fun k v hg => ?_⟩
  rcases hnest k v hg with h1 | h1 | h1
  · exact Or.inr (hM k v h1)
  · exact Or.inl h1
  · exact Or.inr h1

/-! ## The smallest `F` of the loop -/

/-- **The state of the model's final pass at a member** (track I14): from the state `sw` the sweeps
left, the `%done` steps (`doneStep`) over the members before the member. -/
noncomputable abbrev passAt (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) (sw : St Noun NeedOrd) (pre : List Noun) : St Noun NeedOrd :=
  pre.foldl (doneStep r xs snd order kids) sw

/-- **The final pass's data, defined from `FinAt`** (the content of `FinEnt`): `F st b env nm ord
pes` holds when, for a configuration and a start state `D` admits at the state, `env` is the
environment of the views at the state `passAt .. sw pre` of the model's pass and `nm`, `ord`, `pes`
are the nomm, the shape and the finish of the `%done` compile of `b` there.  Track I14: that state
IS a state the final pass goes through: `sw` is the state the model's sweeps leave from `D`'s start
state (`sweepsOf`, at any fuel where they return), `pre` are the members before `b` in the order of
the pass (`r.scc`), and the state is the fold of the model's `%done` steps over them (before, it
was any state). -/
def FinS2 (D : PSt → RealCfg → ShapeX → List Noun → (Noun → List Noun) → St Noun NeedOrd → Prop) : FinData :=
  fun st b env nm ord pes => ∃ r xs order kids st0 n sw pre post cape data, D st r xs order kids st0 ∧
    sweepsOf (cfgRealSS2 r xs (snP st.long) order kids) n st0 = some sw ∧ r.scc = pre ++ b.toNoun :: post ∧
    b.less = Sock.mk cape data ∧
    env = envDoneS2 { r with laze := lazeReal xs } (snP st.long) order kids
      (passAt r xs (snP st.long) order kids sw pre) ∧
    FinAt { r with laze := lazeReal xs } (snP st.long) order kids (passAt r xs (snP st.long) order kids sw pre)
      b.toNoun cape data nm ord pes

/-- The first half of `LoopHyp.fdata` at `FinS2 D`, for a configuration and a start state `D`
admits. -/
theorem finS2_of {D : PSt → RealCfg → ShapeX → List Noun → (Noun → List Noun) → St Noun NeedOrd → Prop} {st : PSt}
    {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun} {st0 : St Noun NeedOrd}
    (hD : D st r xs order kids st0) (n : Nat) (sw : St Noun NeedOrd) (pre post : List Noun) (cape : Cape)
    (DATA FOL : Noun) (nm : Nomm) (ord : NeedOrd) (pes : Option NeedOrd)
    (hsw : sweepsOf (cfgRealSS2 r xs (snP st.long) order kids) n st0 = some sw)
    (hpre : r.scc = pre ++ C (C cape.toNoun DATA) FOL :: post)
    (h : FinAt { r with laze := lazeReal xs } (snP st.long) order kids (passAt r xs (snP st.long) order kids sw pre)
      (C (C cape.toNoun DATA) FOL) cape DATA nm ord pes) :
    FinS2 D st ⟨Sock.mk cape DATA, FOL⟩ (envDoneS2 { r with laze := lazeReal xs } (snP st.long) order kids
      (passAt r xs (snP st.long) order kids sw pre)) nm ord pes :=
  ⟨r, xs, order, kids, st0, n, sw, pre, post, cape, DATA, hD, hsw, hpre, rfl, rfl, h⟩

/-! ## The three cases, and `SccFinal` -/

/-- **How a run of `+compile-scc-in` at a state goes**: a hit (every member in `nary.cache`), a
loop (`LoopHyp` at some configuration), or an SCC of one bell with no self call, where the gate
is the final pass alone and the gate fact itself is the leaf (`csi_gate_one_soft` is its pill
link; not assembled here).  Track I22: the `sccs.cache` noun `SC0` and the model `inl` of
`inl.cache` of the loop's rest predicate `RNest` are PARAMETERS (they were arguments of `loop`,
so whoever read the case could not name them): `sccRet_of_case` gives `RK SC0 inl` of the cache the
gate returns.  Track I23: so is the ENVIRONMENT `env` of the loop (whoever reads the case names the
environment the returned cache agrees with: `sccRet_of_case` gives `AgreeE env`), and the loop case
is the TOP run: no bell in progress (`fun _ => False`) and the rest `cuRest (cacheNoun c0)` of the
sample (both were arguments of `loop`; its one constructor site, `sccCase_at17`, gave these), with
the model fact `henv` (`LoopEnvIs`: `env` reads at the members what the model's loop ends with; a
NAMED leaf, not proved). -/
inductive SccCase (F : FinData) (SC0 : Noun) (inl : Noun → Option Nomm) (env : Comp.CallEnv) (st : PSt)
    (sc : FinMap Bell Unit) (c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)) : Prop
  | hit (h : ∀ b, sc.1 b = some () → (c0.nary.1 b).isSome)
  | loop (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun) (nout : Noun → NeedOrd)
      (st0 : St Noun NeedOrd) (COLE : Noun)
      (h : LoopHyp F st (FinMap.setNoun sc) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
        (c0.nary.toNoun Straight.toNoun)
        (C (c0.mono.toNoun Straight.toNoun) (C (c0.sccs.toNoun FinMap.setNoun) (C c0.rest.1 c0.rest.2)))
        r xs order kids nout env inl
        (RNest F st (c0.nary.toNoun Straight.toNoun) (c0.mono.toNoun Straight.toNoun) SC0 inl) (fun _ => False)
        (cuRest (cacheNoun c0)) st0 COLE)
      (henv : LoopEnvIs env (snP st.long) r xs order kids st0)
  | one (n : Noun) (hone : FinMap.setNoun sc = setOne n) (hself : NoSelfCall n (callsNoun st.long))
      (h : SccGate F st sc c0)

theorem sccGate_of_case {F : FinData} {SC0 : Noun} {inl : Noun → Option Nomm} {env : Comp.CallEnv} {st : PSt}
    {sc : FinMap Bell Unit} {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)} (h : SccCase F SC0 inl env st sc c0) :
    SccGate F st sc c0 := by
  cases h with
  | hit h => exact sccGate_hit F st sc c0 h
  | loop r xs order kids nout st0 COLE h henv => exact sccGate_loop rfl h henv
  | one n hone hself h => exact h

/-- **`SccCase` reads the state through `long-ska`, `jets`, `jets-hot` and `F st` only** (track
I22): the case at `st` is the case at `st` with any other cache, for the data `fun _ => F st`.
So the case `sccCase_at17` gives at the state BEFORE `+scc-of` is the case at the `UnaryRun`
state after it (the same table, jets and sample; only `st.cache.sccs` differs). -/
theorem sccCase_cache {F : FinData} {SC0 : Noun} {inl : Noun → Option Nomm} {env : Comp.CallEnv} {st : PSt}
    {sc : FinMap Bell Unit} {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (c : Cache FinMap (TreapMap mugF) (Noun × Noun))
    (h : SccCase F SC0 inl env st sc c0) : SccCase (fun _ => F st) SC0 inl env { st with cache := c } sc c0 := by
  cases h with
  | hit h => exact SccCase.hit h
  | loop r xs order kids nout st0 COLE h henv =>
    exact SccCase.loop r xs order kids nout st0 COLE
      ⟨h.toLoopSide, ⟨h.sweepMay, h.doneCall, h.sweepMust, h.fdata⟩, h.loop⟩ henv
  | one n hone hself h => exact SccCase.one n hone hself h

/-- **The maps of `SccOut` decode** (track I22): the new `nary.cache` and the returned map are
nouns of model maps of straights (`strMap_of_pairs`: they are maps, and their pairs are old pairs
of the model's `nary.cache` or `FinW`s).  The second is what the field `top` of the gate record of
`+compile-unary` is used for (`nmDec_of_top`). -/
theorem maps_of_out {F : FinData} {st : PSt} {nary : FinMap Bell (Straight (TreapMap mugF))} {MONO M CA : Noun}
    (h : SccOut F st (nary.toNoun Straight.toNoun) MONO M CA) :
    (∃ m : FinMap Bell (Straight (TreapMap mugF)), slot? 2 CA = some (m.toNoun Straight.toNoun)) ∧
      ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun := by
  obtain ⟨NARYU, REST, rfl, hm, hmM, hsub, hp⟩ := h
  have key : ∀ k v, Get NARYU k v → ∃ (b : Bell) (s : Straight (TreapMap mugF)), k = b.toNoun ∧ v = s.toNoun := by
    intro k v hg
    rcases hp k v hg with h1 | ⟨b', env, nm, ord, pes, cape, data, s, hk, hv, -⟩
    · obtain ⟨b, s, -, hk, hv⟩ := (FinMap.get_toNoun _ _ _ _).1 h1
      exact ⟨b, s, hk, hv⟩
    · exact ⟨b', s, hk, hv⟩
  obtain ⟨m, rfl⟩ := strMap_of_pairs hm key
  exact ⟨⟨m, by simp [nock_exec]⟩, strMap_of_pairs hmM fun k v hg => key k v (hsub k v hg)⟩

/-! ## The return and the rest of the cache (track I22) -/

/-- **`RK` after the gate's `+uni:by`** (a PILL-SIDE fact of the nouns: the returned `nary.cache`
`NARYU` is the union of the loop's last `nary.cache` `NR` and the returned map `M`): `inl.cache` and
`sccs.cache` are untouched, and `NARYU` is closed under the SCCs of `SC0` because `NR` is and the
keys of `M` are exactly the members of `SCC`, whose `sccs.cache` entry is `SCC` itself. -/
theorem rk_uni {SC0 : Noun} {inl : Noun → Option Nomm} {NR REST M NARYU SCC a b a' b' : Noun}
    (hk : Compiler.RK SC0 inl ⟨C NR REST, a, b⟩) (hNR : IsMap mugF NR) (hNU : IsMap mugF NARYU)
    (hus : UniSpec NR M NARYU) (hM : ∀ k v, Get M k v → k ∈ tapList SCC) (hall : ∀ k ∈ tapList SCC, KIn M k)
    (hsc : ∀ k ∈ tapList SCC, getF mugF k SC0 = some (C (A 0) SCC)) :
    Compiler.RK SC0 inl ⟨C NARYU REST, a', b'⟩ := by
  obtain ⟨⟨NR1, MO, INL, SU, hc, hmi, hE⟩, NRc, h2, hcl⟩ := hk
  have hc' : C NR REST = cacheN NR1 MO SC0 INL SU := hc
  simp only [cacheN, Noun.cell.injEq] at hc'
  have hR : REST = C MO (C SC0 (C INL SU)) := hc'.2
  subst hR
  have h2' : slot? 2 (cacheN NR MO SC0 INL SU) = some NRc := h2
  rw [cacheN_slot2] at h2'
  have eN : NR = NRc := Option.some.inj h2'
  rw [← eN] at hcl
  refine ⟨⟨NARYU, MO, INL, SU, rfl, hmi, hE⟩, NARYU, cacheN_slot2 _ _ _ _ _, fun k u hu => ?_⟩
  have hg : Get NARYU k u := getF_get_map hNU hu
  rcases (hus k u).1 hg with h | ⟨h, -⟩
  · refine ⟨SCC, hsc k (hM k u h), fun k' hk' => ?_⟩
    obtain ⟨v, hv⟩ := (uniSpec_kin hus k').2 (Or.inr (hall k' hk'))
    exact ⟨v, getF_some hNU hv⟩
  · obtain ⟨S, hS, hall'⟩ := hcl k u (getF_some hNR h)
    refine ⟨S, hS, fun k' hk' => ?_⟩
    obtain ⟨u', hu'⟩ := hall' k' hk'
    obtain ⟨v, hv⟩ := (uniSpec_kin hus k').2 (Or.inl ⟨u', getF_get_map hNR hu'⟩)
    exact ⟨v, getF_some hNU hv⟩

/-- **THE LOOP GATE'S RETURN AT ANY REST PREDICATE, NO BELL IN PROGRESS** (track I25; it was the
loop branch of `sccRet_of_case`, at `RNest`): from `LoopHyp` at a rest predicate `R` with `RestOK`,
the model fact `henv` (`LoopEnvIs`) and the `sccs.cache` entry of every member (`hsc`), the gate
returns `[M [NARYU REST]]`, the loop's last cache `[NR REST]` holds `R`, `NARYU` is the `+uni:by` of
`NR` and `M`, every pair of `M` is a `FinW`, and the returned cache has `RK` (`rk_uni`) and agrees
with `env` (`agreeIP_uni`).  The instances: `R := RNest ..` (`sccRet_of_case`, the case of
`SccCase`), and the tower's `R := RKD SC0 MO0 inl ∅` at any kind, where `NestKind.uni` then gives the
kind of the returned cache (`Glue.sccRet_of_leaves` at the kind `Noun`: the loop case of the gate
of `+compile-unary` from the leaf `TableLeaves.loop`, the same leaves the field `table` takes). -/
theorem loopGate_ret {F : FinData} {st : PSt} {SCC CODE JETS CALLS JH NARY CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {SC0 : Noun}
    {inl : Noun → Option Nomm} {R : GenRest → Prop} [RestOK SC0 inl R] {x : GenRest}
    {st0 : St Noun NeedOrd} {COLE : Noun}
    (h : LoopHyp F st SCC CODE JETS CALLS JH NARY CR r xs order kids nout env inl R (fun _ => False) x st0 COLE)
    (henv : LoopEnvIs env (snP st.long) r xs order kids st0)
    (hsc : ∀ k ∈ tapList SCC, getF mugF k SC0 = some (C (A 0) SCC)) :
    ∃ M NR REST NARYU, nock (C csiBody (C (csiSam SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) compK)) csiBody
        = some (C M (C NARYU REST)) ∧
      R ⟨C NR REST, x.soft, x.sofs⟩ ∧ UniSpec NR M NARYU ∧ IsMap mugF NARYU ∧ IsMap mugF M ∧
      (∀ k v, Get M k v → FinW F st k v) ∧
      Compiler.RK SC0 inl ⟨C NARYU REST, x.soft, x.sofs⟩ ∧ AgreeE env ⟨C NARYU REST, x.soft, x.sofs⟩ ∧
      ∀ k ∈ tapList SCC, KIn M k := by
  obtain ⟨M, NR, REST, NARYU, s, hLR, hus, hgate, hfin, hNR, hNU, hsome, hout, rk, hs⟩ := loopGate_out h henv
  have hex := hLR.1.1
  have hR := hLR.1.2.2.2.2.2.1
  have hag : AgreeIP env (fun _ => False) ⟨C NARYU REST, x.soft, x.sofs⟩ :=
    agreeIP_uni (P := fun _ => False) h.scc hLR.1.2.2.2.1 hLR.1.1 hLR.1.2.1 hNU hus hsome hout
      (compileSccIn_sure_some _ _ _ s hs) (henv rk s hs)
  have hall : ∀ k ∈ tapList SCC, KIn M k := fun k hk => by
    have hk' : k ∈ r.scc := by rw [h.scc]; exact hk
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hsome k hk')
    obtain ⟨t, ht⟩ := hex.2.2 k n hn
    exact ⟨_, ht⟩
  refine ⟨M, NR, REST, NARYU, hgate, hR, hus, hNU, hex.1, hfin,
    rk_uni (SCC := SCC) (RestOK.rk _ hR) hNR hNU hus (fun k v hg => ?_) hall hsc, agreeE_of_IP hag, hall⟩
  obtain ⟨n, t, hn, -⟩ := hex.2.1 k v hg
  have hin : k ∈ r.scc := by
    apply Classical.byContradiction
    intro hc
    rw [hout k hc] at hn
    cases hn
  exact h.mem k hin

/-- **The gate RETURNS, the cache it returns keeps the rest predicate `R` and agrees with `env`, and
the returned map holds every member** (track I22: the run and `RK`, what the leaves `csi` and `rest`
of the gate record of `+compile-unary` say of `+compile-scc-in` on the sample; track I23: and
`AgreeE env`, what its field `agree` says, and an entry of every member of the SCC in the returned
map, from which `+compile-unary` reads the need of a callee inside the SCC: `Glue.anyCalleeH_read`).
Track I25: the rest predicate `R` is a PARAMETER (it was `RK SC0 inl`; the gate record takes the
tower's `RKD SC0 MONO inl ∅` at the kind `Noun`, which holds `CacheDec` of the returned cache), and
the returned map is a map whose pairs are pairs of the returned `nary.cache` (what the gate record
read off `SccOut` until then). -/
def SccRet (R : GenRest → Prop) (env : Comp.CallEnv) (st : PSt) (sc : FinMap Bell Unit)
    (c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)) : Prop :=
  ∃ M CA', nock (C csiBody (C (csiSam (FinMap.setNoun sc)
      (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) st.hot (cacheNoun c0)) compK)) csiBody
        = some (C M CA') ∧ R (cuRest CA') ∧ AgreeE env (cuRest CA') ∧
      (∀ k ∈ tapList (FinMap.setNoun sc), KIn M k) ∧ IsMap mugF M ∧
      ∀ k v, Get M k v → ∃ NU, slot? 2 CA' = some NU ∧ Get NU k v

/-- **THE RETURN, `RK` AND THE AGREEMENT FROM THE CASE** (track I22; `AgreeE` by track I23): at a
sample whose cache has `RK SC0 inl` (`hrk`) and agrees with `env` (`hagr`: a STATE FACT, the cache
BEFORE the gate) and whose SCC is the `sccs.cache` entry of each of its members (`hsc`), the gate
returns and the returned cache has `RK SC0 inl` and agrees with `env`.
* A HIT, whatever the case says (decided first): `csi_hit_at`, the cache is unchanged, so `hrk`
  and `hagr` are the answer.  This is the only use of `hagr`.
* The loop: `loopGate_ret` at `RNest` (track I25: the R-generic statement of what was proved here:
  `loopGate_out`, the loop's last cache holds the rest predicate, so `RK`, then `rk_uni`; the
  agreement is `agreeIP_uni`, the pill half, with the model fact `henv` of the case, `LoopEnvIs`).
* An SCC of one bell with no self call, WITH A MEMBER THAT MISSES (I23: the premise `hmiss`; at a
  hit the leaf is not asked): `hone`, the leaf (the pill link is `csi_gate_one_soft`,
  `Glue.sccRet_one`; `SccCase.one` holds only the conditional fact). -/
theorem sccRet_of_case {F : FinData} {SC0 : Noun} {inl : Noun → Option Nomm} {env : Comp.CallEnv} {st : PSt}
    {sc : FinMap Bell Unit} {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)} (h : SccCase F SC0 inl env st sc c0)
    (hrk : Compiler.RK SC0 inl (cuRest (cacheNoun c0)))
    (hagr : AgreeE env (cuRest (cacheNoun c0)))
    (hsc : ∀ k ∈ tapList (FinMap.setNoun sc), getF mugF k SC0 = some (C (A 0) (FinMap.setNoun sc)))
    (hone : ∀ n, FinMap.setNoun sc = setOne n → NoSelfCall n (callsNoun st.long) →
      (∃ k, sc.1 k = some () ∧ c0.nary.1 k = none) → SccRet (Compiler.RK SC0 inl) env st sc c0) :
    SccRet (Compiler.RK SC0 inl) env st sc c0 := by
  by_cases hh : ∀ b, sc.1 b = some () → (c0.nary.1 b).isSome
  · obtain ⟨OUT, hh', hmO, hO, hin⟩ := csi_hit_at st sc c0 hh
    refine ⟨OUT, _, hh', hrk, hagr, fun k hk => ?_, hmO, fun k v hg =>
      ⟨c0.nary.toNoun Straight.toNoun, by simp [cacheNoun, nock_exec], hO k v hg⟩⟩
    obtain ⟨c, hc', rfl⟩ := (FinMap.has_setNoun sc k).1 ((mem_tapList_set (FinMap.isSet_setNoun sc) k).1 hk)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hh c hc')
    exact ⟨_, hin c s hc' hs⟩
  have hmiss : ∃ k, sc.1 k = some () ∧ c0.nary.1 k = none := by
    refine Classical.byContradiction fun hno => hh fun b hb => ?_
    cases e : c0.nary.1 b with
    | some v => rfl
    | none => exact absurd ⟨b, hb, e⟩ hno
  cases h with
  | hit h => exact absurd h hh
  | one n hn hself _ => exact hone n hn hself hmiss
  | loop r xs order kids nout st0 COLE h henv =>
    obtain ⟨M, NR, REST, NARYU, hgate, -, hus, hNU, hM, -, hrk', hag, hall⟩ := loopGate_ret h henv hsc
    exact ⟨M, C NARYU REST, hgate, hrk', hag, hall, hM,
      fun k v hg => ⟨NARYU, by simp [nock_exec], (hus k v).2 (Or.inl hg)⟩⟩

/-- **`SccFinal` AS A THEOREM**, from the case of every run at a state of `I` (`SccCase`: the hit
is proved, the loop is `LoopHyp`, the one-bell compile is a gate fact), for a route whose
`+compile-scc` is the pill's gate read back.  At `ArP` (`Glue/Instance17.lean`) `hAr` is `rfl`.

N10 (2026-12-04): `SccFinal` is asked at a key `b` with no `nary.cache` entry, so the case is
asked there only (`he`, `hn`).  The case `SccCase.hit` (every member of the SCC has an entry,
`sccGate_hit`) cannot occur at such a `b` when `b` is in the set `+scc-of` returns, so it is no
longer needed for `SccFinal`; it is kept (a caller may still give it). -/
theorem sccFinal_of_cases {Ar : ArmsP} (hAr : Ar.compileScc = compileSccP flagsOf) {F : FinData} {I : PSt → Prop}
    (hC : ∀ (st : PSt) b (e : VarEntry FinMap) q, I st → FinMap.get st.long.code b = some e →
      Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
      ∃ SC0 inl env, SccCase F SC0 inl env st q.1 { st.cache with sccs := q.2 }) : SccFinal Ar F I :=
  sccFinal_of hAr fun st b e q hi he hn hq => by
    obtain ⟨SC0, inl, env, h⟩ := hC st b e q hi he hn hq
    exact sccGate_of_case h

end Glue
end SkaModel
end Formalization

-- I22 (2026-12-04): the statements added or changed with the return and the rest of the cache
#check @Formalization.SkaModel.Glue.SccOut
#check @Formalization.SkaModel.Glue.strMap_of_pairs
#check @Formalization.SkaModel.Glue.csi_hit_at
#check @Formalization.SkaModel.Glue.agreeIP_uni
#check @Formalization.SkaModel.Glue.loopGate_agree
#check @Formalization.SkaModel.Glue.LoopEnvIs
#check @Formalization.SkaModel.Glue.sccGate_of_case
#print axioms Formalization.SkaModel.Glue.loopGate_agree
#check @Formalization.SkaModel.Glue.maps_of_out
#print axioms Formalization.SkaModel.Glue.maps_of_out
#check @Formalization.SkaModel.Glue.lastVal_map_mem
#check @Formalization.SkaModel.Glue.loopGate_out
#check @Formalization.SkaModel.Glue.SccCase
#check @Formalization.SkaModel.Glue.sccCase_cache
#check @Formalization.SkaModel.Glue.rk_uni
#check @Formalization.SkaModel.Glue.SccRet
#check @Formalization.SkaModel.Glue.sccRet_of_case
#check @Formalization.SkaModel.Glue.loopGate_ret
#print axioms Formalization.SkaModel.Glue.loopGate_ret
#check @Formalization.SkaModel.Glue.sccFinal_of_cases
#print axioms Formalization.SkaModel.Glue.strMap_of_pairs
#print axioms Formalization.SkaModel.Glue.sccCase_cache
#print axioms Formalization.SkaModel.Glue.sccRet_of_case
