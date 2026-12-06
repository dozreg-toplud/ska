import lemmas.Glue.SccFinalTab

/-!
# `agree0` at every reached pair (track K59, 2026-12-05)

The last premise of `fin_of_m2`, `cache_of_left` and of the leaves under `hT.env` that related the
pill's cache nouns to the table model was the state fact `agree0` (`GateLeaves.agree0`,
`FinLeft.agree0`).  Here it is a THEOREM, carried through the pokes by the induction of
`reachInl_of` over one more clause (`reachClause_of`, `Glue/PokeDireReach.lean`), with NO clause
added to `PGood9` or any state invariant and no hypothesis of `full17_top` changed:

* `AgrT cf st`: the clause; `RestAll`: the one hypothesis shape (choice, totality, model facts);
* the keepers: the start (`agreeE_empty`), `+scc-of` (`agrT_sccs`), `+ska-poke` (**`agrT_mid`**: the
  frame of the table model at the good states, `FrameGood ArP (tabOf cf)`), the gate
  at a `UnaryRun` pair (**`agr_cmp`**, on `cmp_agree`), `%full` (`agr_full`), `%dire` at both flags
  (`agr_dire`), `%fast` (`agrT_fast`);
* **`agrReach`**, `agree0_of_reach`, `agree0_of_run`;
* the corollaries: **`fin_of_rest`**, `unaryWrites_of_rest`, **`cache_of_rest`**,
  **`gateLeavesAll_of_rest`**, `gateRest8All_of_rest`.

Theorems BESIDE the top: nothing uses them.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan SccLoop

/-- **The frame of `+ska-poke` at the good states** (track V2, 2026-12-06): `FrameTab` at every old
bell of a `PGood9` state of `I14`.  It is what the reach of the clause reads (`agrT_mid`, where the
state is `PGood9` by the induction), and what `FramePoke` at any class of tables follows from once
the reach gives `PGood9` at every `I14` state (`framePoke_of_good`).  So the frame may use the state
facts of `PGood9` (the old table closed, `InfoCalls`, the flags of `PGood5`) with no cycle. -/
def FrameGood (Ar : ArmsP) (T : FinTab) : Prop :=
  ∀ (st : PSt) s f r b nb, PGood9 OptTotal st → I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r →
    realOf st.long.code b = some nb → FrameTab T st.long st.hot r.2.1 b

/-- The frame at the good states from the frame at every `I14` state of a class holding them all. -/
theorem FrameGood.of_poke {Ar : ArmsP} {T : FinTab} (h : FramePoke Ar T (TabReach Ar)) : FrameGood Ar T :=
  fun st s f r b nb _ hi e1 hb => h st s f r b nb (tabReach_of_i14 hi) hi e1 hb

/-- **THE CLAUSE** (track K59; `GateLeaves.agree0` and `FinLeft.agree0` at every `COLE` and `sof`,
which `AgreeE` does not read): the cache the state holds agrees with the table model `tabOf cf` at
the state's own table.  In words (`Comp.AgreeE`): `nary.cache` and `sure.cache` are maps; every
entry `b ↦ straight` of `nary.cache` has, at axis 2 of the straight, the need `(tabOf cf).need L ~ b`
(which is `some`), and `b` has a `sure.cache` entry; every entry `b ↦ v` of `sure.cache` is
`(tabOf cf).sure L ~ b`, and `b` has a `nary.cache` entry (so the two caches have the same keys).
Nothing is asked of the REST of a `nary.cache` straight, of `mono.cache`, `sccs.cache`, `inl.cache`. -/
def AgrT (cf : Nat) (st : PSt) : Prop :=
  ∀ COLE sof, AgreeE (envTab cf st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache))

/-- **THE ONE HYPOTHESIS SHAPE of the reach of the clause** (track K59): at every pair of a class `W`
(the instance: `UnaryRun ArP`, where the pokes run the gate) whose state is `PGood6` with
`jets-hot = ~`, at a key and the state's `call.cole`: a test `sof` (CHOICE, `FinRest.sofIs`), the
record `FinRest` at the state's own `sccs.cache` (`answers`, `ans` TOTALITY; `oneF` MODEL FACT;
`loop` TOTALITY and MODEL FACTS) and the leaf `callees` of `GateLeaves` (MODEL FACT: each callee
whose need the mono run reads has a need in the table).  It is the `hleft` of `cache_of_left`
without the two state facts `inl0`, `agree0`, and without the guard `X st.long`. -/
def RestAll (cf : Nat) (F : FinData) (W : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap), W st b → PGood6 OptTotal st → st.hot = A 0 →
    FinMap.get st.long.code b = some e → ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ sof, FinRest cf F st st.cache.sccs COLE sof ∧
      ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
        ∃ nb, (envTab cf st.long COLE (A 0) sof).need b' = some nb

/-- The clause from its instance at one `COLE` and one `sof` (`agreeE_env`: `AgreeE` reads `need`
and `sure` only). -/
theorem agrT_of_one {cf : Nat} {st : PSt} {COLE : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (h : AgreeE (envTab cf st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache))) : AgrT cf st :=
  fun _ _ => agreeE_env h fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- **`+scc-of` keeps the clause** (`agreeE_cache`: `AgreeE` does not read `sccs.cache`).  So the
clause at a reached state gives it at the first kind of `UnaryRun` pair. -/
theorem agrT_sccs {cf : Nat} {st : PSt} {sc : FinMap Bell (FinMap Bell Unit)} (h : AgrT cf st) :
    AgrT cf { st with cache := { st.cache with sccs := sc } } :=
  fun COLE sof => agreeE_cache (h COLE sof) rfl rfl

/-- **`%fast` keeps the clause**: the table is kept, and the cache is kept or `nary.cache` and
`sure.cache` are emptied (`fastCacheP`; `agreeE_empty`). -/
theorem agrT_fast {cf : Nat} {st : PSt} {j ca ca' : Noun} (h : AgrT cf st) :
    AgrT cf { st with jets := j, cache := fastCacheP ca ca' st.cache } := by
  intro COLE sof
  show AgreeE (envTab cf st.long COLE (A 0) sof) (cuRest (cacheNoun (fastCacheP ca ca' st.cache)))
  unfold fastCacheP
  split
  · exact h COLE sof
  · exact agreeE_empty _ rfl rfl

/-- **`+ska-poke` KEEPS THE CLAUSE, UNDER THE FRAME OF THE TABLE MODEL** (track K59; the keeper of
the table growth, so the clause at the second kind of `UnaryRun` pair, the mid state of a `%full`).
The cache is the old one and the table grew, so each old entry must agree with the GROWN table's
need and sure need of its bell.  The bell is a key of the old table (`CacheGood.naryKeys`), and the
MODEL FACT `hFr` (`FrameGood ArP (tabOf cf)`, at the good states: the shape of the field `frame` of
`FinTabOK` at the table `tabOf cf`; proved by `tabOf_frame_of` only under its hypothesis `hrun`)
says the table model answers the same at an old key after `+ska-poke`.  Used of it: `need` and
`sure` at the bell itself (`Reach.refl`), at the keys of `nary.cache`. -/
theorem agrT_mid {Ar : ArmsP} (cf : Nat) (hFr : FrameGood Ar (tabOf cf)) {st : PSt} {s f : Noun}
    {r : Bell × LongB FinMap × Noun × Noun} (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st)
    (e1 : Ar.skaPoke s f st.long st.jets st.hot = some r) (hA : AgrT cf st) : AgrT cf (midSt st r) := by
  intro COLE sof
  have g2 := hg.good8.good7.good6.good5.good4.good3.good2
  have hi : I14 st := ⟨hr, hg.good8.invK libP⟩
  refine agreeE_env (hA COLE sof) fun NR MO SC INL SU e hNR b u hb => ?_
  have e' : cacheNoun st.cache = cacheN NR MO SC INL SU := e
  simp only [cacheNoun, cacheN, Noun.cell.injEq] at e'
  obtain ⟨rfl, -⟩ := e'
  obtain ⟨b', s', hget, hk, -⟩ := (FinMap.get_toNoun _ _ _ _).1 (get_of_getF hNR hb)
  obtain rfl := bell_toNoun_inj hk
  obtain ⟨en, hen⟩ := g2.cache.naryKeys _ s' hget
  have hreal : realOf st.long.code b = some en.nomm := by
    show (Treap.get st.long.code b).map (·.nomm) = some en.nomm
    rw [show Treap.get st.long.code b = some en from hen]
    rfl
  have hF := hFr st s f r b _ hg hi e1 hreal
  have hn := hF.need b (Reach.refl b)
  have hs := hF.sure b (Reach.refl b)
  rw [hg.hot] at hn hs
  exact ⟨hn, hs⟩

/-- **`GateLeaves` from `FinRest`, the clause and the leaf `callees`** (track K59): `agree0` is the
clause, `table` is `leaves_of_rest` at the kind `Noun`. -/
theorem gateLeaves_of_rest (cf : Nat) {F : FinData} {st : PSt} {b : Bell} {e : VarEntry FinMap} {COLE : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} (hg6 : PGood6 OptTotal st) (hh : st.hot = A 0)
    (h190 : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (lr : FinRest cf F st st.cache.sccs COLE sof)
    (hagr : AgreeE (envTab cf st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache)))
    (hneed : ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
      ∃ nb, (envTab cf st.long COLE (A 0) sof).need b' = some nb) : GateLeaves cf st b e COLE sof :=
  { agree0 := hagr
    callees := hneed
    table := ⟨F, st, (leaves_of_rest cf (st := st) (sc := st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      hg6 hh h190 lr).1⟩ }

/-- **The gate record at the `UnaryRun` pairs that have both clauses, from `RestAll`** (the `hGR` of
`reachClause_of` at `Q := AgrT cf`): `gateRest8All_of_leaves` on `gateLeaves_of_rest`, where
`agree0` is the class's own conjunct. -/
theorem gateRest_of_rest (cf : Nat) {F : FinData} (hP : RestAll cf F (UnaryRun ArP)) :
    GateRest8All flagsOf OptTotal fun st b =>
      UnaryRun ArP st b ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ AgrT cf st :=
  gateRest8All_of_leaves cf flagsLoob_good (fun _ _ h => inSc_of_run h.1) (fun _ _ h => h.2.1)
    fun st b e COLE hw hg hh he hcole => by
      obtain ⟨sof, lr, hneed⟩ := hP st b e hw.1 hg hh he COLE hcole
      exact ⟨sof, gateLeaves_of_rest cf hg hh hcole lr (hw.2.2 COLE sof) hneed⟩

/-- **THE GATE'S KEEPER OF THE CLAUSE AT A `UnaryRun` PAIR** (track K59): the cache
`+compiled-mono` / `+compiled-nary` returns at the pair has the clause.  `RestAll` and the clause
at the pair (the induction hypothesis) give `GateLeaves` (`gateLeaves_of_rest`), so the record
`GateRestAt` AT THE TABLE'S `env` (`gateRestAt_of_leaves`), and `cmp_agree` reads the agreement of
the returned cache off the record.  THE NEW `sure.cache` ENTRIES: the record's `agree` (derived in
`sccRet_of_leaves` from `agree0`, the pill half `agreeIP_uni` with the model fact `LoopEnvIs` in a
loop, the leaves of `table` at one bell) says each is `(tabOf cf).sure`; no further link. -/
theorem agr_cmp (cf : Nat) {F : FinData} (hP : RestAll cf F (UnaryRun ArP)) {st : PSt} {b : Bell}
    {e : VarEntry FinMap} (hw : UnaryRun ArP st b) (hg : PGood6 OptTotal st) (hh : st.hot = A 0)
    (he : FinMap.get st.long.code b = some e)
    (hI : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1) (hA : AgrT cf st) (m : Bool)
    {p : Straight (TreapMap mugF) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hp : (if m then compiledMono ArP st b (sccSet st.long.code b) else compiledNary ArP st b (sccSet st.long.code b)) =
      some p) : AgrT cf { st with cache := p.2 } := by
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨sof, lr, hneed⟩ := hP st b e hw hg hh he COLE hcole
  obtain ⟨NM, CA, H⟩ := gateRestAt_of_leaves cf sof hg hh (flagsLoob_good st hg) he hcole (inSc_of_run hw) hI
    (gateLeaves_of_rest cf hg hh hcole lr (hA COLE sof) hneed)
  exact agrT_of_one (st := { st with cache := p.2 }) (COLE := COLE) (sof := sof)
    (cmp_agree route17.compileScc route17.compileUnary hg hh (flagsLoob_good st hg) he hcole H (hA COLE sof) m hp)

/-- **The model's `%full` keeps the clause**: `+ska-poke` (`agrT_mid`, the frame), then `+jet-root`
(the mid state) or `+scc-of` (`agrT_sccs`) and `+compiled-mono` at the root, a `UnaryRun` pair of the
second kind (`agr_cmp`; its put into `mono.cache` is inside `cmp_agree`). -/
theorem agr_full (cf : Nat) {F : FinData} (hFr : FrameGood ArP (tabOf cf))
    (hP : RestAll cf F (UnaryRun ArP)) {st : PSt} {s f : Noun} {q : SkaModel.Prod (TreapMap mugF) × PSt}
    (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st)
    (hI : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1) (hA : AgrT cf st)
    (h : pokeS ArP st (Ovum.full s f) = some q) : AgrT cf q.2 := by
  have h6 := hg.good8.good7.good6
  simp only [pokeS] at h
  obtain ⟨r, e1, h⟩ := Option.bind_eq_some_iff.1 h
  have hmidA : AgrT cf (midSt st r) := agrT_mid cf hFr hr hg e1 hA
  have hmidI := inlEnt_mid route17.skaPoke h6 e1 hI
  split at h
  · cases h
    exact hmidA
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    unfold compileStep at hp
    obtain ⟨q, e3, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 hp
    cases e
    simp only [if_true] at hp'
    have hK := skaKeeps_of_armP ArP route17.skaPoke jetsOfGood_P
    have hmid := good6_mid route17.skaPoke hK (sccOfKeeps_of route17.sccOf) (sccOfIsK_of route17.sccOf) tarjanExists
      jetsOfCole6_P st s f h6 r e1 q e3
    obtain ⟨⟨eb, heb⟩, hq⟩ := mid_key route17.skaPoke route17.sccOf st s f h6.good5 r e1 q e3
    rw [hq] at hp'
    exact agr_cmp cf hP
      (st := { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } })
      ⟨midSt st r, q, Or.inr ⟨st, s, f, r, hr, e1, rfl, rfl⟩, e3, rfl⟩ hmid hg.hot heb hmidI (agrT_sccs (st := midSt st r) hmidA) true
      (by simp only [if_true]; exact hp')

/-- **The model's `%dire` keeps the clause, at both flags**: the poke returns at a key only
(`direOnKeys`), `+scc-of` (`agrT_sccs`), then `+compiled-mono` or `+compiled-nary` at a `UnaryRun`
pair of the first kind (`agr_cmp`). -/
theorem agr_dire (cf : Nat) {F : FinData} (hP : RestAll cf F (UnaryRun ArP)) {st : PSt} {b : Bell} {m : Bool}
    {q : SkaModel.Prod (TreapMap mugF) × PSt}
    (hr : PokeReach (enc flagsOf st)) (hg : PGood9 OptTotal st)
    (hI : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1) (hA : AgrT cf st)
    (h : pokeS ArP st (Ovum.dire b m) = some q) : AgrT cf q.2 := by
  have h6 := hg.good8.good7.good6
  obtain ⟨⟨e, he⟩, -⟩ := direOnKeys route17 hr hg b m (Or.inr (by rw [h]; exact Option.some_ne_none _))
  simp only [pokeS] at h
  obtain ⟨p, hp, e'⟩ := Option.map_eq_some_iff.1 h
  cases e'
  unfold compileStep at hp
  obtain ⟨q', hq, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨pc, hc, e'⟩ := Option.map_eq_some_iff.1 hp
  cases e'
  obtain ⟨hq1, hm⟩ := dire_mid route17.sccOf h6 he hq
  rw [hq1] at hc
  exact agr_cmp cf hP (st := { st with cache := { st.cache with sccs := q'.2 } })
    ⟨st, q', Or.inl hr, hq, rfl⟩ hm hg.hot he hI (agrT_sccs (st := st) hA) m hc

/-- **THE CLAUSE AT EVERY REACHED CORE** (track K59): `reachClause_of` at `Q := AgrT cf`, jointly
with `PGood9` and `InlEnt` (the three need one another: the gate record from the leaves asks
`agree0` and `InlEnt` at the pair, and its keepers ask the record).  Premises: `hD`, `hS` (the
reach's own: the hypothesis `hD` of `full17_top`, and `spRestReach_of_leaves` there), the MODEL FACT
`hFr` (the frame of the table model, `agrT_mid`), and `hP` (`RestAll`: choice, totality, model
facts).  NO CLAUSE IS ADDED TO `PGood9` and no premise says what a compiler function returns. -/
theorem agrReach (cf : Nat) {F : FinData} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) :
    ∀ cr, PokeReach cr → ∃ st, (PGood9 OptTotal st ∧
      Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ AgrT cf st) ∧ enc flagsOf st = cr :=
  reachClause_of route17 (Q := AgrT cf) (gateRest_of_rest cf hP) flagsLoob_good hD hS
    (fun _ _ => agreeE_empty _ rfl rfl) (fun _ _ h => agrT_sccs h)
    (fun _ _ _ _ hr hg e1 hA => agrT_mid cf hFr hr hg e1 hA)
    (fun _ _ _ _ hr hg hI hA h => agr_full cf hFr hP hr hg hI hA h)
    (fun _ _ _ _ hr hg hI hA h => agr_dire cf hP hr hg hI hA h)
    (fun _ _ _ _ hA => agrT_fast hA)

/-- **`agree0` (AND `inl0`, `PGood9`) AT A REACHED STATE** (track K59): `agrReach` and `enc_inj`. -/
theorem agree0_of_reach (cf : Nat) {F : FinData} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) {st : PSt}
    (h : PokeReach (enc flagsOf st)) :
    PGood9 OptTotal st ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ AgrT cf st := by
  obtain ⟨st', h', he⟩ := agrReach cf hD hS hFr hP _ h
  obtain rfl := enc_inj flagsOf _ _ he
  exact h'

/-- **`agree0` AND `inl0` AT EVERY `UnaryRun` PAIR** (track K59): the first kind is a reached state
with a new `sccs.cache` (`agrT_sccs`), the second the mid state of a `%full` (`inlEnt_mid`,
`agrT_mid`). -/
theorem agree0_of_run (cf : Nat) {F : FinData} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) {st : PSt} {b : Bell}
    (h : UnaryRun ArP st b) :
    Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 ∧ AgrT cf st := by
  obtain ⟨st1, q, h1, -, rfl⟩ := h
  rcases h1 with hr | ⟨st0, s, f, r, hr, e1, rfl, -⟩
  · obtain ⟨-, hI, hA⟩ := agree0_of_reach cf hD hS hFr hP hr
    exact ⟨hI, agrT_sccs hA⟩
  · obtain ⟨hg, hI, hA⟩ := agree0_of_reach cf hD hS hFr hP hr
    exact ⟨inlEnt_mid route17.skaPoke hg.good8.good7.good6 e1 hI, agrT_sccs (agrT_mid cf hFr hr hg e1 hA)⟩

/-- **THE LEAVES UNDER `hT.env` WITH `agree0` DISCHARGED** (track K59): `GateLeavesAll` at the
`UnaryRun` pairs from `RestAll` (`agree0_of_run`, `gateLeaves_of_rest`). -/
theorem gateLeavesAll_of_rest (cf : Nat) {F : FinData} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) :
    GateLeavesAll cf OptTotal (UnaryRun ArP) :=
  fun st b e COLE hw hg hh he hcole => by
    obtain ⟨sof, lr, hneed⟩ := hP st b e hw hg hh he COLE hcole
    exact ⟨sof, gateLeaves_of_rest cf hg hh hcole lr ((agree0_of_run cf hD hS hFr hP hw).2 COLE sof) hneed⟩

/-- **`hG` of `full17_top` (the record of `hT.env`) with no state fact left as a premise**:
`gateRest8All_top` on `gateLeavesAll_of_rest`. -/
theorem gateRest8All_of_rest (cf : Nat) {F : FinData} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) :
    GateRest8All flagsOf OptTotal (UnaryRun ArP) :=
  gateRest8All_top cf hD hS (gateLeavesAll_of_rest cf hD hS hFr hP)

/-- **THE FIELD `fin` OF `FinTabOK` WITH NO PILL-TO-MODEL PREMISE** (track K59; a corollary of
`fin_of_m2`, which stays): `FinRest` in the place of `FinLeft` at the pairs where the field is asked
(`hleft`), the two state facts by `agree0_of_reach` at the state of `I17` (the pair's `sccs.cache`
is not read, `agreeE_cache`).  The induction's premises `hD`, `hS`, `hFr`, `hP` are beside. -/
theorem fin_of_rest (cf : Nat) {F : FinData} {X : LongB FinMap → Prop} (hD : DireParts ArP) (hS : SpRestReach ArP)
    (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP))
    (hleft : ∀ (st : PSt) b (e : VarEntry FinMap) q, I17 st ∧ X st.long → FinMap.get st.long.code b = some e →
      Treap.get st.cache.nary b = none → ArP.sccOf b st.long st.cache.sccs = some q →
      ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE → ∃ sof, FinRest cf F st q.2 COLE sof) :
    SccFinal ArP F fun st => I17 st ∧ X st.long :=
  fin_of_m2 cf fun st b e q hi he hn hq COLE h190 => by
    obtain ⟨sof, lr⟩ := hleft st b e q hi he hn hq COLE h190
    obtain ⟨-, hI, hA⟩ := agree0_of_reach cf hD hS hFr hP hi.1.1.1
    exact ⟨sof, { lr with inl0 := hI, agree0 := agreeE_cache (hA COLE sof) rfl rfl }⟩

/-- **The link `UnaryWrites` with no pill-to-model premise** (track K59; a corollary of
`unaryWrites_of_left`): `RestAll` at the `UnaryRun` pairs is its `hleft` without the two state facts,
which are `agree0_of_run`. -/
theorem unaryWrites_of_rest (cf : Nat) {T : FinTab} {F : FinData} {X : LongB FinMap → Prop} (hD : DireParts ArP)
    (hS : SpRestReach ArP) (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) :
    UnaryWrites T F X :=
  unaryWrites_of_left cf fun st b e _ hg6 hh hw he COLE h190 => by
    obtain ⟨sof, lr, hneed⟩ := hP st b e hw hg6 hh he COLE h190
    obtain ⟨hI, hA⟩ := agree0_of_run cf hD hS hFr hP hw
    exact ⟨sof, { lr with inl0 := hI, agree0 := hA COLE sof }, hneed⟩

/-- **THE FIELD `cache` OF `FinTabOK` WITH NO PILL-TO-MODEL PREMISE** (track K59; a corollary of
`cache_of_left`, which stays): `cache_of_writes` on `unaryWrites_of_rest`.  Left: `hP` (`RestAll`),
`hFr` (model fact), `hDF`, `hE` (model facts at `J`), `hJ`, and the reach's `hD`, `hS`. -/
theorem cache_of_rest (cf : Nat) {T : FinTab} {F : FinData} {X : LongB FinMap → Prop} {J : PSt → Prop}
    (hDF : DFix (DOf T) F J) (hE : SoftAgree ArP (DOf T) J)
    (hJ : ∀ (st : PSt) b, X st.long → PGood6 OptTotal st → st.hot = A 0 → UnaryRun ArP st b → J st)
    (hD : DireParts ArP) (hS : SpRestReach ArP) (hFr : FrameGood ArP (tabOf cf))
    (hP : RestAll cf F (UnaryRun ArP)) :
    ∀ (st : PSt) b (e : VarEntry FinMap) r, X st.long → PGood6 OptTotal st → st.hot = A 0 →
      UnaryRun ArP st b → FinMap.get st.long.code b = some e →
      ArP.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot st.cache →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot r.2 :=
  cache_of_writes hDF hE hJ (unaryWrites_of_rest (T := T) cf hD hS hFr hP)

/-- **`FramePoke` at ANY class of tables from the frame at the good states** (track V2): every `I14`
state is `PGood9` (`agree0_of_reach`, whose induction reads the frame at good states only).  So
`hT.frame` is built LAST, after the reach, with no cycle. -/
theorem framePoke_of_good (cf : Nat) {F : FinData} {X : LongB FinMap → Prop} (hD : DireParts ArP)
    (hS : SpRestReach ArP) (hFr : FrameGood ArP (tabOf cf)) (hP : RestAll cf F (UnaryRun ArP)) :
    FramePoke ArP (tabOf cf) X :=
  fun st s f r b nb _ hi e1 hb => hFr st s f r b nb (agree0_of_reach cf hD hS hFr hP hi.1).1 hi e1 hb

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.FrameGood
#check @Formalization.SkaModel.Glue.FrameGood.of_poke
#check @Formalization.SkaModel.Glue.framePoke_of_good
#check @Formalization.SkaModel.Glue.AgrT
#check @Formalization.SkaModel.Glue.RestAll
#check @Formalization.SkaModel.Glue.agrT_of_one
#check @Formalization.SkaModel.Glue.agrT_sccs
#check @Formalization.SkaModel.Glue.agrT_fast
#check @Formalization.SkaModel.Glue.agrT_mid
#check @Formalization.SkaModel.Glue.gateLeaves_of_rest
#check @Formalization.SkaModel.Glue.gateRest_of_rest
#check @Formalization.SkaModel.Glue.agr_cmp
#check @Formalization.SkaModel.Glue.agr_full
#check @Formalization.SkaModel.Glue.agr_dire
#check @Formalization.SkaModel.Glue.agrReach
#check @Formalization.SkaModel.Glue.agree0_of_reach
#check @Formalization.SkaModel.Glue.agree0_of_run
#check @Formalization.SkaModel.Glue.gateLeavesAll_of_rest
#check @Formalization.SkaModel.Glue.gateRest8All_of_rest
#check @Formalization.SkaModel.Glue.fin_of_rest
#check @Formalization.SkaModel.Glue.unaryWrites_of_rest
#check @Formalization.SkaModel.Glue.cache_of_rest
#print axioms Formalization.SkaModel.Glue.agrT_mid
#print axioms Formalization.SkaModel.Glue.agr_cmp
#print axioms Formalization.SkaModel.Glue.agrReach
#print axioms Formalization.SkaModel.Glue.agree0_of_reach
#print axioms Formalization.SkaModel.Glue.agree0_of_run
#print axioms Formalization.SkaModel.Glue.gateLeavesAll_of_rest
#print axioms Formalization.SkaModel.Glue.gateRest8All_of_rest
#print axioms Formalization.SkaModel.Glue.fin_of_rest
#print axioms Formalization.SkaModel.Glue.unaryWrites_of_rest
#print axioms Formalization.SkaModel.Glue.cache_of_rest
#print axioms Formalization.SkaModel.Glue.framePoke_of_good
