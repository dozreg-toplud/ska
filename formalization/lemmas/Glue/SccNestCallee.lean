import lemmas.Glue.SccFinalSide
import lemmas.Compiler.CompSccOfSweepNest
import lemmas.Compiler.CompSccOfSoftMem
import lemmas.Compiler.CompSccOfSoftCall

/-!
# The callee tower at the loop's rest predicate `RNest` (track K29, LEDGER 10 row 17)

`RNest F st NARY MONO SC0 inl` (`Glue/SccFinalNested.lean`) is the tower's rest predicate `RKD` at
the kind `NestPairs` (`Compiler/CompSccOfDecDefs.lean`) with no bell in progress:

* `nestKindOf F st NARY MONO`: `mono` is `MONO`, a pair of `nary` is one of `NARY` or a `FinW`;
* `rNest_iff_rKD`: `RNest .. x ↔ RKD SC0 (nestKindOf ..) inl ∅ x`;
* **`sweepMissStep_rNest`**: the leaf `SweepMissStep` of `SweepLeftT.callee` (`LoopOwn.sweepMay`,
  `sweepMust`) at `RNest`, from `CCBelowD` at the kind `nestKindOf` (`sweepMissStep_of_below`);
* `memDoneCallS2_rNest`: the leaf `doneCall` at `RNest` from `MemDoneCallS2` at that `RKD`;
* `kindLeafAt_rNest`: the kind's own leaf `KindLeafAt` (what the height induction takes per callee
  to give `CCBelowD` at this kind): every pair of the map a nested `+compile-scc-in` returns is a
  pair of `NARY`, of the nested sample's own `nary.cache`, or a `FinW`;
* `sccLoopOut_of_soft2T` (track K33): the table's loop record `SccLoopOut` from the loop gate's
  hypotheses at any rest predicate;
* `NestLoopLeaves` (track K35): THE RECORD OF LEAVES of the loop of one SCC at a nested sample, a
  docstring per field; `loopOwn_of_below`, `loopHyp_nest`: `LoopHyp` at the tower's `RKD .. Pf`
  from it and the induction hypothesis at the height of the SCC; `sccLoopOut_nest` (the table's
  loop half), `finW_nest` (the kind's leaf of a loop callee);
* `MemDoneStat`, **`memDoneCallS2_nest`** (track K36): the leaf `doneCall` of the loop at the tower's
  rest predicate is a THEOREM where the member's nomm is in a class of `Compiler.OneStat`
  (`Compiler.memDoneCallS2_of_stat`, calls of members included); `NestLoopLeaves.own` is asked
  UNDER that theorem, so the pill link of a member's `%done` run stands only outside the class;
* `SweepStat`, **`sweepLeftT_nest`** (track K36): the static part of the sweep leaves from the gate
  `+inlined` (`inlKeep_closed`) and the state / model facts of the calls; `own` is asked under it too;
* `NestCalleeLeaves`, **`cCBelowD_rNest`** (track K35; K32's statement took the gate fact `hgate`
  as a hypothesis): `CCBelowD` at the kind `nestKindOf F st N MONO` from the leaves of the loops
  and of the one-bell compiles, nothing circular (the circle is cut at `ht b`, track K32).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **The kind of `RNest`**: `mono.cache` is `MONO`, every pair of `nary.cache` is a pair of `NARY`
or a `FinW`. -/
def nestKindOf (F : FinData) (st : PSt) (NARY MONO : Noun) : Compiler.NestPairs :=
  ⟨MONO, fun k v => Get NARY k v ∨ FinW F st k v⟩

/-- **`RNest` is the tower's rest predicate at the kind `nestKindOf`, no bell in progress.** -/
theorem rNest_iff_rKD {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm} (x : GenRest) :
    Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl (fun _ => False) x ↔ RNest F st NARY MONO SC0 inl x :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨Compiler.rKP_empty.2 h.1, h.2⟩⟩

/-- **The leaf `SweepMissStep` at `RNest` is a theorem from the tower's induction hypothesis**
(`CCBelowD` at the kind `nestKindOf`, at the height `h` of the SCC `S` whose sweep runs): for a
callee `b` of the domain below `h`, at the cache `CA1` of `+inlined` with the loop's `QK` and the
members' `sure` entries (`qK_inlKeep`), with no bell in progress outside `S`. -/
theorem sweepMissStep_rNest {F : FinData} {st : PSt} {NARY MONO SC0 CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {env : Comp.CallEnv} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {P : Noun → Prop} {S : Noun} {x : GenRest} {ls : St Noun NeedOrd} {CA1 ctx : Noun} {b : Bell} {nb : NeedOrd}
    (hIH : CCBelowD env SC0 (nestKindOf F st NARY MONO) CODE JETS CALLS JH inl ht D h)
    (hP : ∀ k, ¬ P k) (hS : ∀ k ∈ tapList S, ht k = h) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hD : D b) (hlt : ht b.toNoun < h) (hctx : CtxK CODE JETS CALLS JH ctx) (hnb : env.need b = some nb)
    (hQ : QK env (RNest F st NARY MONO SC0 inl) P S x CA1) (hsh : SureHolds (tapList S) ls.sure CA1) :
    SweepMissStep ctx env (RNest F st NARY MONO SC0 inl) P S x CA1 b nb :=
  sweepMissStep_congr rNest_iff_rKD
    (sweepMissStep_of_below hIH ⟨fun k hp => (hP k hp).elim, fun k hf => hf.elim⟩ hS hbell hD hlt hctx hnb
      (qK_congr (fun y => (rNest_iff_rKD y).symm) hQ) hsh)

/-- **The leaf of the kind `nestKindOf` for one callee** (`KindLeafAt`), from what the gate
`+compile-scc-in` returns on the callee's SCC at a nested sample `[NR CR]` (a rest with the tower's
rest predicate at this kind, the SCC's bells missing): every pair of the returned map is a pair of
`NARY`, or a pair of the nested sample's own `nary.cache` `NR`, or a `FinW`.  Track K32: the middle
disjunct is new.  It is the form of the conclusion of the loop gate at the nested sample (`SccOut F
st NR MONO M T` of `Glue/SccFinalOf.lean`, what `sccGate_of_case` proves from `SccCase`: the pairs
of `M` are pairs of the new `nary.cache`, and those are pairs of `NR` or `FinW`s), and the pairs of
`NR` are pairs of `NARY` or `FinW`s by the rest predicate itself. -/
theorem kindLeafAt_rNest {F : FinData} {st : PSt} {NARY MONO SC0 CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {env : Comp.CallEnv} {Ab : (Noun → Prop) → (Noun → Prop) → Prop} {b : Bell}
    (H : ∀ (S : Noun) (P Pf : Noun → Prop), Ab P Pf → ∀ (x : GenRest) (NR CR : Noun),
      getF mugF b.toNoun SC0 = some (C (A 0) S) →
      LoopRest env (Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl Pf) P S x NR CR → ∀ M T,
      nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
      ∀ k v, Get M k v → Get NARY k v ∨ Get NR k v ∨ FinW F st k v) :
    KindLeafAt (nestKindOf F st NARY MONO) env SC0 CODE JETS CALLS JH inl Ab b :=
  kindLeafAt_pairs fun S P Pf hab x NR CR hsc hLR M T hn k v hg => by
    rcases H S P Pf hab x NR CR hsc hLR M T hn k v hg with h | h | h
    · exact Or.inl h
    · obtain ⟨NR1, REST, hc, hw⟩ := hLR.2.1.2
      rw [hLR.2.2.1] at hc
      simp only [Noun.cell.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact hw k v h
    · exact Or.inr h

/-- **The leaf `doneCall` at `RNest` is `MemDoneCallS2` at the tower's rest predicate of the kind
`nestKindOf`** (`Compiler.memDoneCallS2_of_link`, `memDoneCallS2_of_softChain` conclude that one). -/
theorem memDoneCallS2_rNest {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm}
    {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun} {kids : Noun → List Noun}
    {outC : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {P : Noun → Prop}
    {S : Noun} {x : GenRest} {ls : St Noun NeedOrd} {keep : Bool} {DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE : Noun}
    (H : MemDoneCallS2 r snd order kids outC nout env (Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl (fun _ => False))
      P S x ls keep DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE) :
    MemDoneCallS2 r snd order kids outC nout env (RNest F st NARY MONO SC0 inl) P S x ls keep DN KIDS ML0 CB SCC CODE
      LSR JH CACHE0 b ML CACHE :=
  memDoneCallS2_congr rNest_iff_rKD H

/-- **THE TABLE'S LOOP RECORD FROM THE LOOP GATE OF TRACK I, the in-progress set inert** (track
K33, LEDGER 10.3 F8): `Compiler.SccLoopOut`, the loop half of the field `table` (`SccLoopGate` in
`CalleeHDS` / `CalleeHSDSw`), at ANY rest predicate `R` with `RestOK` (so at the tower's
`RKD SC0 (nestKindOf F st N MONO) inl Pf` with bells in progress, the instance `restOK_rKD`, and
not only at `RNest`, which is `Pf = ∅`), from the hypotheses of `csi_gate_ranked_soft2T` at the
nested sample: the side facts `LoopSide` at the start state `St.empty`, the model's ranking, the
sweeps' leaves `SweepLeftT` (through rings, track I18), the `%done` leaf `MemDoneCallS2`, the case
`loop`, and `henv` (the table's `env` is the model's at the members, as K's loop data ask it).  So
the one loop link that is through rings, hints and soft calls feeds the record under `hG`.  Track
K55: `hcallDone` is asked at the states of the model's final pass (`FinalSt`), with the fact that
their `sure` entries of the members are the callers' sure needs (by `henv`: `final_pass_sure_env`).  What
it does not give: the leaves themselves at `RKD .. Pf` (`sweepMissStep_of_below` at `(P, Pf)` is
the sweeps' callee, `LoopOwn` is still stated at `RNest`), `LoopSide` at a nested sample, `henv`. -/
theorem sccLoopOut_of_soft2T {r : RealCfg} {xs : ShapeX} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} (rk : Ranked (cfgRealSS2 r xs snd order kids)) {nout : Noun → NeedOrd}
    {env : Comp.CallEnv} {SC0 : Noun} {inl : Noun → Option Nomm} {R : GenRest → Prop} [RestOK SC0 inl R]
    {P : Noun → Prop} {x : GenRest} {SCC CODE JETS CALLS JH NARY CR COLE : Noun}
    (hs : LoopSide snd SCC CODE JETS CALLS JH NARY CR r xs order kids env R P x St.empty COLE)
    (hnd : (∀ n, SCC ≠ C n (C (A 0) (A 0))) ∨ ∃ n, SCC = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hleftMay : ∀ (st : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
      MaySt (cfgRealSS2 r xs snd order kids) St.empty st →
      LoopRS r.scc (fun _ => []) nout (QK env R P SCC x) st.ml st.sure ML CACHE →
      SweepLeftT r xs order kids inl env R P SCC x Mode.may (fun _ => NeedOrd.none) (A 0) st SCC CODE (C JETS CALLS) JH
        b ML CACHE)
    (hcallDone : ∀ (st : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
      (FinalSt (cfgRealSS2 r xs snd order kids) St.empty st ∧
        ∀ c : Bell, c.toNoun ∈ r.scc → st.sure c.toNoun = some (env.sure c)) →
      LoopR r.scc (fun _ => []) nout (QK env R P SCC x) st.ml st.sure ML CACHE →
      MemDoneCallS2 { r with laze := lazeReal xs } snd order kids (fun _ => []) nout env R P SCC x st keep
        (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (A 0) csiBody SCC CODE (C JETS CALLS) JH (C NARY CR)
        b ML CACHE)
    (hleftMust : ∀ TOP, TopN (maySweep (cfgRealSS2 r xs snd order kids) (St.empty : St Noun NeedOrd)).ml TOP →
      ∀ (st : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
      MustSt (cfgRealSS2 r xs snd order kids) St.empty st →
      LoopRS r.scc (fun _ => []) nout (QK env R P SCC x) st.ml st.sure ML CACHE →
      SweepLeftT r xs order kids inl env R P SCC x Mode.must
        (topOf (cfgRealSS2 r xs snd order kids) (maySweep (cfgRealSS2 r xs snd order kids) St.empty)) TOP st
        SCC CODE (C JETS CALLS) JH b ML CACHE)
    (henv : ∀ (s : St Noun NeedOrd), compileSccIn (cfgRealSS2 r xs snd order kids) false (rk.fuel St.empty) St.empty
      = some s → ∀ b' : Bell, b'.toNoun ∈ (cfgRealSS2 r xs snd order kids).scc →
        env.need b' = s.ml b'.toNoun ∧ ∀ v, s.sure b'.toNoun = some v → env.sure b' = v) :
    Compiler.SccLoopOut env R P SCC CODE JETS CALLS JH x NARY CR := by
  obtain ⟨s, hsm, hsome, hout, M, NR, REST, NARYU, hLR, hNR, hNU, hus, hgate, m, hm, -⟩ :=
    csi_gate_ranked_soft2T r xs snd order kids rk nout env R P x SCC CODE JETS CALLS JH NARY CR hs.sam hs.miss hnd
      hs.cfg hs.bell hs.mem hs.fresh hs.scc hs.prog hs.envEq hs.ring COLE hs.cole hs.coleEnv hs.hot hs.set hs.code
      hleftMay hcallDone St.empty hleftMust hs.cell hs.ml0 hs.sure0 hs.q0 (DoneInv.triv _ _ _ _)
      (fun sw hsw hcov pre post e => ⟨⟨_, sw, pre, post, hsw, e, rfl⟩, fun cb hcb => final_pass_sure_env _ _ _ env
        (fun s hs b' hb' => (henv s hs b' hb').2) sw hsw hcov pre post e cb hcb⟩)
      (fun _ h => h) (fun _ h => h)
  exact ⟨(cfgRealSS2 r xs snd order kids).scc, s, hs.cfg.scc, hsome, hout, Compiler.compileSccIn_sure_some _ _ _ s hsm,
    henv s hsm, M, NR, REST, NARYU, hLR.1.1, hLR.1.2.1, hLR.1.2.2.2, hNR, hNU, hus, hgate, m, hm⟩

/-- `sccLoopOut_of_soft2T` at the tower's rest predicate of the kind `nestKindOf`, any bells in
progress `Pf`: the instance the table's field asks (`SccLoopGate` is `SccLoopOut` at
`RKD SC0 MO0 inl Pf`). -/
example {F : FinData} {st : PSt} {N MONO SC0 : Noun} {inl : Noun → Option Nomm} {Pf : Noun → Prop} :
    RestOK SC0 inl (Compiler.RKD SC0 (nestKindOf F st N MONO) inl Pf) := inferInstance

/-! ## The loop gate under the table, from the loop's leaves (track K35) -/

/-- **`LoopOwn` at the tower's rest predicate from its static part** (`Rs := fun _ => False`: the
sweeps' leaves without K's miss leaf): the two sweep fields by `Compiler.sweepLeftT_of_below`, from
the induction hypothesis `CCBelowD` at the height `h` of the SCC, the bells in progress `(P, Pf)`
above it, and `CalleeLow` of every callee of every member's nomm (`hlow`). -/
theorem loopOwn_of_below {F : FinData} {st : PSt} {S CODE JETS CALLS JH NR CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv}
    {inl : Noun → Option Nomm} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {ht : Noun → Nat} {D : Bell → Prop}
    {h : Nat} {P Pf : Noun → Prop} {x : GenRest} {st0 : St Noun NeedOrd}
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h) (hab : Above ht h P Pf)
    (hS : ∀ k ∈ tapList S, ht k = h) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hrs : r.scc = tapList S)
    (hlow : ∀ b ∈ r.scc, ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c) Option.none
      (r.info b).nm)
    (H : LoopOwn F st S CODE JETS CALLS JH NR CR r xs order kids nout env inl (fun _ => False)
      (Compiler.RKD SC0 MO0 inl Pf) P x st0) :
    LoopOwn F st S CODE JETS CALLS JH NR CR r xs order kids nout env inl (Compiler.RKD SC0 MO0 inl Pf)
      (Compiler.RKD SC0 MO0 inl Pf) P x st0 :=
  { ranked := H.ranked
    sweepMay := fun s b ML CACHE hb hd hR =>
      sweepLeftT_of_below hIH hab hS hbell hR.1.2.2.2 (by rw [← hrs]; exact hR.1.2.1) (hlow b hb)
        (H.sweepMay s b ML CACHE hb hd hR)
    doneCall := H.doneCall
    sweepMust := fun TOP hT s b ML CACHE hb hd hR =>
      sweepLeftT_of_below hIH hab hS hbell hR.1.2.2.2 (by rw [← hrs]; exact hR.1.2.1) (hlow b hb)
        (H.sweepMust TOP hT s b ML CACHE hb hd hR)
    fdata := H.fdata }

open Comp in
/-- **WHAT THE `%done` COMPILE OF A MEMBER `b` ASKS ONCE ITS PILL LINK IS A THEOREM** (track K36): at
the state `s` of the model's final pass, for the configuration `r xs order kids` of the loop on `S`
(height `h`).  With these, `MemDoneCallS2` at the tower's rest predicate is `memDoneCallS2_nest`:
no run link, no `+inlined`, no cache clause is asked. -/
structure MemDoneStat (st : PSt) (env : Comp.CallEnv) (SC0 CODE JETS CALLS JH : Noun) (inl : Noun → Option Nomm)
    (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (S : Noun) (r : RealCfg) (xs : ShapeX) (order : List Noun)
    (kids : Noun → List Noun) (s : St Noun NeedOrd) (b : Noun) : Prop where
  /-- STATE FACT: what the gate `+inlined` asks of the state (`Compiler.InlGateSt`; at a reached
  state `inlGateSt_reached`). -/
  gate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
    InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl
  /-- STATE FACT: `CodeAna` of the code noun (`codeAna_of_good`). -/
  ana : CodeAna CODE
  /-- CHOICE: the model's `+sound` test of the configuration is the code table's. -/
  snd : snP st.long = sfSnd CODE
  /-- The member's nomm and data (`inl`, `r.info`: CHOICE of the configuration), the STATIC FACTS
  of the nomm at the model's environment of the pass (`Compiler.OneStat`: the hinted class with
  every direct call `sof` `|`, or the soft class; a callee is a member, or in the table below the
  SCC), and the MODEL FACTS, NOT DERIVED: the run on the fixed soft model answers (`hrunL`) and
  the finish (`Compiler.MemFinS2`: `+shape-collapse`, the registers, `+sure-of`, `finishLFCS2`). -/
  run : ∃ (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
    b = C (C cape.toNoun DATA) FOL ∧ inl b = some nm ∧ r.info b = ⟨nm, cape, DATA, fuel⟩ ∧
    OneStat env (envDoneS2 { r with laze := lazeReal xs } (sfSnd CODE) order kids s) CODE JH ht D h S s nm ∧
    runLCS2 (envDoneS2 { r with laze := lazeReal xs } (sfSnd CODE) order kids s) (sfSnd CODE) Option.none nm
      (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
    MemFinS2 { r with laze := lazeReal xs } (sfSnd CODE) order kids s b cape DATA FOL nm fuel nex g1

/-- **THE LEAF `doneCall` AT THE TOWER'S REST PREDICATE, FROM `MemDoneStat`** (track K36):
`MemDoneCallS2` of the `%done` compile of a member, as `LoopOwn.doneCall` states it at
`R := RKD SC0 MO0 inl Pf`, from the loop's relation at the cache of the call, the induction
hypothesis of the tower at the height of the SCC, the side facts of `NestLoopLeaves` (`sccEq`,
`envEq`, `cole`, `coleMap`, `ring`, `rinOk`) and `MemDoneStat`.  It is
`Compiler.memDoneCallS2_of_stat`; the rings of the pass's environment are those of `call.cole`
(`cole_ringOf`), a member has its `sccs.cache` entry (`SccsGood`), the set test of `scc` is
`mem_tapList_set`. -/
theorem memDoneCallS2_nest {st : PSt} {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun}
    {P Pf : Noun → Prop} {x : GenRest} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {nout : Noun → NeedOrd} {COLE : Noun}
    (hrs : r.scc = tapList S) (hre : r.env = env) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcm : IsMap mugF COLE) (hring : env.ring = ringOf COLE) (hrin : ∀ b, RinOk (ringOf COLE b))
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h) (hab : Above ht h P Pf)
    (hSh : ∀ k ∈ tapList S, ht k = h) (hsg : SccsGood SC0) {b0 : Bell}
    (hsc : getF mugF b0.toNoun SC0 = some (C (A 0) S))
    {s : St Noun NeedOrd} {b ML CACHE : Noun} (keep : Bool) (DN KIDS ML0 CB CACHE0 : Noun) (hb : b ∈ r.scc)
    (hR : LoopR r.scc (fun _ => []) nout (QK env (Compiler.RKD SC0 MO0 inl Pf) P S x) s.ml s.sure ML CACHE)
    (hm : MemDoneStat st env SC0 CODE JETS CALLS JH inl ht D h S r xs order kids s b) :
    MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout env
      (Compiler.RKD SC0 MO0 inl Pf) P S x s keep DN KIDS ML0 CB S CODE (C JETS CALLS) JH CACHE0 b ML CACHE := by
  obtain ⟨⟨code, calls, single, CALL, G⟩, hana, hsnd, nm, cape, DATA, FOL, fuel, nex, g1, hbe, hinl, hinfo, hst,
    hrunL, hfin⟩ := hm
  have hSet : IsSet mugF S := (hsg _ _ hsc).1
  have hbS : b ∈ tapList S := hrs ▸ hb
  obtain ⟨bl, rfl⟩ := ((hsg _ _ hsc).2.2 b hbS).2
  have hset : ∀ k, hasInF mugF k S = some (decide (k ∈ tapList S)) := by
    intro k
    obtain ⟨t, ht', htk⟩ := hasInF_spec mugF S k hSet
    rw [ht']
    congr 1
    cases t with
    | true => exact (decide_eq_true ((mem_tapList_set hSet k).2 (htk.1 rfl))).symm
    | false =>
      refine (decide_eq_false fun hk => ?_).symm
      have := htk.2 ((mem_tapList_set hSet k).1 hk)
      cases this
  rw [hsnd]
  exact memDoneCallS2_of_stat G hana { r with laze := lazeReal xs } order kids nout env P Pf S x hrs hab hSh
    (fun k hk => ((hsg _ _ hsc).2.2 k hk).2) hset hIH hcs s keep DN KIDS ML0 CB CACHE0 ML CACHE bl hR
    ⟨S, ((hsg _ _ hsc).2.2 _ hbS).1⟩ nm hinl cape DATA FOL fuel hbe hinfo
    (fun c => by
      show RinOk (r.env.ring c)
      rw [hre, hring]; exact hrin c)
    (fun c => by
      show getF mugF c.toNoun COLE = some (unitNoun id (r.env.ring c))
      rw [hre, hring]; exact cole_ringOf hcm c)
    hst nex g1 hrunL hfin

open Comp in
/-- **WHAT A SWEEP'S COMPILE OF A MEMBER `b` ASKS ONCE `+inlined` IS A THEOREM** (track K36; I25 3.2):
the static part of `SweepLeftT` (`Rs := fun _ => False`) without its pill link.  With these,
`SweepLeftT .. (fun _ => False)` is `sweepLeftT_nest`. -/
structure SweepStat (env : Comp.CallEnv) (SC0 CODE JETS CALLS JH : Noun) (inl : Noun → Option Nomm) (P : Noun → Prop)
    (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun) (mode : Mode) (top : Noun → NeedOrd)
    (s : St Noun NeedOrd) (b : Noun) : Prop where
  /-- STATE FACT: what the gate `+inlined` asks of the state (`Compiler.InlGateSt`). -/
  gate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
    InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl
  /-- The member's nomm and data (`inl`, `r.info`: CHOICE of the configuration; I25's "tie"); the
  STATE FACTS of the code table: the sweep class `RsClsF` and `CallCode` of the nomm, and per direct
  call `jet` false (the choice of `xs.jet` at `jets-hot = ~`) and, with no key, `SfClosed` of
  `(made p sup)` and `less ≠ %void`; the MODEL FACTS, NOT DERIVED: a callee (and a `%mean` bell
  whose need the compiler reads) is a member, or not in progress with a need in the table's `env`
  (heights and the leaf `callees`), and the model's `+run-shape` answers (`lazeReal`).  Track K55:
  at a direct call the need is asked in the form `memoNeed k (env.need c)`, as `SoftCallStat` asks
  it: NOTHING at a cell memo key, where neither `+run-shape` (Hoon line 4486) nor the model
  `runShape` reads the callee's need. -/
  run : ∃ (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
    b = C (C cape.toNoun DATA) FOL ∧ inl b = some nm ∧ r.info b = ⟨nm, cape, DATA, fuel⟩ ∧
    RsClsF (shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s)) CODE nm ∧
    CallCode CODE (shapeCE (shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s))) nm ∧
    ShapeOKQT
      (fun p q c k sup => (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, memoNeed k (env.need c) = some nb)) ∧
        xs.jet c = false ∧ (k = Option.none → SfClosed xs.cod 3 (made p sup) ∧ c.less ≠ Sock.void))
      (fun c k => meanKonstS (shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s)) c k = some false →
        (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, env.need c = some nb))) Option.none nm ∧
    (lazeReal xs mode (envSw r xs order kids top s) ⟨nm, cape, DATA, fuel⟩).isSome

/-- **THE STATIC PART OF A SWEEP LEAF (`sweepMay`, `sweepMust` of `LoopOwn` at `Rs := fun _ => False`)
FROM `SweepStat`** (track K36): the one Nock statement of `SweepLeftT`, the gate `+inlined` with
`InlKeep`, is `Compiler.inlKeep_closed` on the cache of the loop's `QK` (`hcoh_of_entries`); K's
miss leaf inside `SweepCallee` is vacuous at `Rs := fun _ => False`; a member has its `sccs.cache`
entry (`SccsGood`).  Executed as stated by track I25 (`tools/hoon/loopleaf.txt`: 0 failing). -/
theorem sweepLeftT_nest {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm} {S : Noun} {P Pf : Noun → Prop} {x : GenRest} {r : RealCfg}
    {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun} {mode : Mode} {top : Noun → NeedOrd}
    (hrs : r.scc = tapList S) (hsg : SccsGood SC0) {b0 : Bell} (hsc : getF mugF b0.toNoun SC0 = some (C (A 0) S))
    {s : St Noun NeedOrd} {b CACHE : Noun} (TOP SCC ML : Noun) (hb : b ∈ r.scc)
    (hQ : QK env (Compiler.RKD SC0 MO0 inl Pf) P S x CACHE)
    (hm : SweepStat env SC0 CODE JETS CALLS JH inl P r xs order kids mode top s b) :
    SweepLeftT r xs order kids inl env (fun _ => False) P S x mode top TOP s SCC CODE (C JETS CALLS) JH b ML CACHE := by
  obtain ⟨⟨code, calls, single, CALL, G⟩, nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, hcls, hcc, hcalls, hlaze⟩ := hm
  have hbS : b ∈ tapList S := hrs ▸ hb
  obtain ⟨bl, rfl⟩ := ((hsg _ _ hsc).2.2 b hbS).2
  have hRx := hQ.2.2.1
  have hI := hcoh_of_entries G _ hRx
  obtain ⟨⟨⟨⟨NR1, MO1, INL1, SU1, hc2, -, -⟩, -⟩, -⟩, -⟩ := hRx
  have hc2' : CACHE = cacheN NR1 MO1 SC0 INL1 SU1 := hc2
  subst hc2'
  obtain ⟨CA1, hn, hik, -⟩ := inlKeep_closed G hI ⟨S, ((hsg _ _ hsc).2.2 _ hbS).1⟩ hinl
  have hcal : ∀ (c : Bell) (rd : Prop), (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ (rd → ∃ nb, env.need c = some nb))) →
      SweepCallee r.scc (memDCtx SCC (C CODE (C JETS CALLS)) JH ML TOP bl.toNoun) env (fun _ => False) P S x CA1 c
        rd := by
    rintro c rd (hmem | ⟨hp, hnd⟩)
    · exact Or.inl hmem
    · refine Or.inr ⟨hp, fun hr => ?_⟩
      obtain ⟨nb, hnb⟩ := hnd hr
      exact ⟨nb, hnb, fun CA2 st' NR MO SC RS hM _ _ => hM.2.2.1.elim⟩
  have hkey : ∀ (c : Bell) (k : Option Noun), (∃ nb, Comp.memoNeed k (env.need c) = some nb) → konstCell k = false →
      ∃ nb, env.need c = some nb := by
    rintro c k ⟨nb, hnb⟩ hk
    rcases k with _ | (y | ⟨y, z⟩)
    · exact ⟨nb, hnb⟩
    · exact ⟨nb, hnb⟩
    · simp [konstCell] at hk
  exact ⟨cape, DATA, FOL, nm, fuel, hbe, hinfo, CA1, hn, hik, hcls, hcc,
    shapeOKQT_and
      (fun p q c k sup h _ => ⟨hcal c _ (h.1.imp id fun hh => ⟨hh.1, hkey c k hh.2⟩), h.2.1, h.2.2⟩)
      (fun c k h _ hk => ⟨hcal c _ ((h hk).imp id fun hh => ⟨hh.1, fun _ => hh.2⟩)⟩) nm Option.none
      hcalls hcalls, hlaze⟩

/-- **THE LEAVES OF THE LOOP OF ONE SCC `S` AT A NESTED SAMPLE** (track K35): what the loop gate
takes at a rest `x` with the cache `[NR CR]` where the tower runs `+compile-scc-in` on `S`
(`LoopRest` at a kind `MO0`: a PARAMETER since track N11, so that the record serves the tower at
`nestKindOf F st N MONO`, `cCBelowD_rNest`, and the field `table` of the gate record, which is at the
kind `Noun`, `Glue.table_of_leaves`; the bells `(P, Pf)` in progress above the height
`h` of `S`), for a configuration `r xs order kids nout` and the noun `COLE` of `call.cole`.  The
side facts of the sample (`LoopSide`) are NOT fields: `loopHyp_nest` derives them from `LoopRest`,
`SccsGood` and the fields below (`loopSide_of`).  No field asks the conclusion of the tower:
`own` takes its induction hypothesis at the height of `S`. -/
structure NestLoopLeaves (F : FinData) (st : PSt) (env : Comp.CallEnv) {μ : Type} [NestKind μ] (SC0 : Noun) (MO0 : μ)
    (CODE JETS CALLS JH : Noun) (inl : Noun → Option Nomm) (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (S : Noun) (P Pf : Noun → Prop)
    (x : GenRest) (NR CR : Noun) (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
    (nout : Noun → NeedOrd) (COLE : Noun) : Prop where
  /-- CHOICE of the configuration: the members are the `+tap:in` of the SCC noun. -/
  sccEq : r.scc = tapList S
  /-- CHOICE: `kids` are the lists of the pill's `kids` on the sample. -/
  kidsEq : kids = kidsL (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR))
  /-- CHOICE: `order` is the DFS postorder of `kids`. -/
  ordEq : order = dfsOrder kids r.scc
  /-- CHOICE: the nomms of the shape model are those of the code noun. -/
  codEq : xs.cod = nommOf CODE
  /-- MODEL FACT: the configuration's environment is the table's `env` (the needs and `sure` of
  the callees outside the SCC are what the table says). -/
  envEq : r.env = env
  /-- STATE FACT: `COLE` is `call.cole` of the sample (`cole17` at a state of `I17`). -/
  cole : slot? 190 (C JETS CALLS) = some COLE
  /-- STATE FACT: `call.cole` is a map (`cole17`). -/
  coleMap : IsMap mugF COLE
  /-- MODEL FACT: the rings of `env` are the reading of `call.cole`. -/
  ring : env.ring = ringOf COLE
  /-- STATE FACT: every value of `call.cole` is a ring noun (`rinOk_cole17`). -/
  rinOk : ∀ b, RinOk (ringOf COLE b)
  /-- STATE FACT: no ring has a `jets-hot` entry (`JH = ~` at a state of `I17`: `PGood9.hot`). -/
  hot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u JH = some (A 0)
  /-- MODEL FACT (of the call graph and the heights): every direct callee and `%mean` bell of
  the nomm `+inlined` returns for a member is a member, or a bell of the domain `D` of height below
  `h`.  Executed: an outside callee is compiled before the caller's loop ends and never again
  (`tools/hoon/regwrites.txt`). -/
  low : ∀ b ∈ r.scc, ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c) Option.none
    (r.info b).nm
  /-- THE LOOP'S OWN LEAVES (`LoopOwn`, a docstring per field there: `ranked` and `fdata` model
  facts, `sweepMay` and `sweepMust` pill links at their STATIC part, `doneCall` the pill link of the
  `%done` run), at the tower's rest predicate with the bells in progress, the start state
  `St.empty`, UNDER the induction hypothesis of the tower at the height of the SCC (what `doneCall`
  needs for the nested compiles of a `%done` run), AND UNDER THE THEOREM OF THE `%done` RUN (track
  K36, `memDoneCallS2_nest`: `MemDoneCallS2` holds at every call of a member with `MemDoneStat`).
  So the pill link `doneCall` is asked only at a member whose nomm is in no class of
  `Compiler.OneStat` (a `%6`-free soft chain apart, a nomm with a soft call); inside the classes
  the leaf asks `MemDoneStat`: state facts, the static facts of the nomm on the model's
  environment, and the model facts `hrunL`, `MemFinS2`.  AND UNDER THE THEOREM OF THE SWEEPS
  (`sweepLeftT_nest`: the static part of `sweepMay` / `sweepMust` holds at every member with
  `SweepStat`), so the gate `+inlined` of a sweep is asked nowhere: the two sweep fields ask
  `SweepStat` (state facts, the choice of the configuration, the model-side facts of the callees
  and `lazeReal`). -/
  own : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h →
    (∀ (s : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
      LoopR r.scc (fun _ => []) nout (QK env (Compiler.RKD SC0 MO0 inl Pf) P S x) s.ml s.sure ML CACHE →
      MemDoneStat st env SC0 CODE JETS CALLS JH inl ht D h S r xs order kids s b →
      MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout env
        (Compiler.RKD SC0 MO0 inl Pf) P S x s keep (A 1) (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR)) (A 0) csiBody
        S CODE (C JETS CALLS) JH (C NR CR) b ML CACHE) →
    (∀ (mode : Mode) (top : Noun → NeedOrd) (TOP : Noun) (s : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
      QK env (Compiler.RKD SC0 MO0 inl Pf) P S x CACHE →
      SweepStat env SC0 CODE JETS CALLS JH inl P r xs order kids mode top s b →
      SweepLeftT r xs order kids inl env (fun _ => False) P S x mode top TOP s S CODE (C JETS CALLS) JH b ML CACHE) →
    LoopOwn F st S CODE JETS CALLS JH NR CR r xs order kids nout env inl (fun _ => False)
      (Compiler.RKD SC0 MO0 inl Pf) P x (St.empty : St Noun NeedOrd)
  /-- MODEL FACT, NOT DERIVED, rests on an invariant the author was asked about (the entries of
  `nary.cache` / `sure.cache` are final once the `+compile-scc-in` that made them has returned):
  the table's `env` holds, at the members, the need and the `sure` the model's loop ends with.
  Executed on the registered corpus: no entry is written twice or changed after its loop returned,
  and every read of an outside callee is the final entry (`tools/hoon/regwrites.txt`). -/
  henv : ∀ (rk : Ranked (cfgRealSS2 r xs (snP st.long) order kids)) (s : St Noun NeedOrd),
    compileSccIn (cfgRealSS2 r xs (snP st.long) order kids) false (rk.fuel St.empty) St.empty = some s →
    ∀ b' : Bell, b'.toNoun ∈ (cfgRealSS2 r xs (snP st.long) order kids).scc →
      env.need b' = s.ml b'.toNoun ∧ ∀ v, s.sure b'.toNoun = some v → env.sure b' = v

/-- **`LoopHyp` AT A NESTED SAMPLE, bells in progress, from `NestLoopLeaves`** and the induction
hypothesis of the tower at the height `h` of the SCC: the side facts by `loopSide_of` (at the
bells in progress `P`, from `LoopRest` and `SccsGood`), the loop's own leaves by
`loopOwn_of_below`. -/
theorem loopHyp_nest {F : FinData} {st : PSt} {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun} {P Pf : Noun → Prop}
    {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {nout : Noun → NeedOrd} {COLE : Noun}
    (L : NestLoopLeaves F st env SC0 MO0 CODE JETS CALLS JH inl ht D h S P Pf x NR CR r xs order kids nout COLE)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h) (hab : Above ht h P Pf)
    (hSh : ∀ k ∈ tapList S, ht k = h) (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v) {b : Bell}
    (hsc : getF mugF b.toNoun SC0 = some (C (A 0) S))
    (hnd : (∀ n, S ≠ C n (C (A 0) (A 0))) ∨ ∃ n, S = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hLR : LoopRest env (Compiler.RKD SC0 MO0 inl Pf) P S x NR CR) :
    LoopHyp F st S CODE JETS CALLS JH NR CR r xs order kids nout env inl
      (Compiler.RKD SC0 MO0 inl Pf) P x (St.empty : St Noun NeedOrd) COLE := by
  have hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k := fun k hk => ((hsg _ _ hsc).2.2 k hk).2
  have hPS : ∀ k ∈ tapList S, ¬ P k := fun k hk hp => Nat.lt_irrefl _ (hSh k hk ▸ hab.2 k (hab.1 k hp))
  have hown := loopOwn_of_below hIH hab hSh hbell L.sccEq L.low (L.own hIH
    (fun s keep b' ML CACHE hb' hR hm =>
      memDoneCallS2_nest L.sccEq L.envEq L.cole L.coleMap L.ring L.rinOk hIH hab hSh hsg hsc keep _ _ _ _ _ hb' hR hm)
    (fun mode top TOP s b' ML CACHE hb' hQ hm => sweepLeftT_nest L.sccEq hsg hsc TOP S ML hb' hQ hm))
  have hring := L.ring
  have e := L.envEq
  subst e
  exact
    { toLoopSide := loopSide_of hPS (hsg _ _ hsc).1 hbell hcj.1 hcj.2 L.sccEq L.kidsEq L.ordEq L.codEq hLR.2.2.1
        hLR.1 hLR.2.1 hsg (hsg _ _ hsc).2.1 hsc (hLR.2.2.2 _ (hsg _ _ hsc).2.1) L.cole L.coleMap hring L.rinOk L.hot
      toLoopOwn := hown
      loop := hnd }

/-- **THE TABLE'S LOOP RECORD AT A NESTED SAMPLE FROM THE LOOP'S LEAVES** (track K35, K32's
`hgate` and K33's 3.1): `Compiler.SccLoopOut` at the rest where the tower runs the loop of `S`,
from `NestLoopLeaves` and the induction hypothesis at the height of `S`: `loopHyp_nest`, then
`sccLoopOut_of_soft2T`. -/
theorem sccLoopOut_nest {F : FinData} {st : PSt} {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun} {P Pf : Noun → Prop}
    {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {nout : Noun → NeedOrd} {COLE : Noun}
    (L : NestLoopLeaves F st env SC0 MO0 CODE JETS CALLS JH inl ht D h S P Pf x NR CR r xs order kids nout COLE)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h) (hab : Above ht h P Pf)
    (hSh : ∀ k ∈ tapList S, ht k = h) (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v) {b : Bell}
    (hsc : getF mugF b.toNoun SC0 = some (C (A 0) S))
    (hnd : (∀ n, S ≠ C n (C (A 0) (A 0))) ∨ ∃ n, S = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hLR : LoopRest env (Compiler.RKD SC0 MO0 inl Pf) P S x NR CR) :
    Compiler.SccLoopOut env (Compiler.RKD SC0 MO0 inl Pf) P S CODE JETS CALLS JH x NR CR := by
  have H := loopHyp_nest L hIH hab hSh hsg hcj hsc hnd hLR
  obtain ⟨rk⟩ := H.ranked
  exact sccLoopOut_of_soft2T rk H.toLoopSide H.loop H.sweepMay
    (fun s keep b ML CACHE hb hd => H.doneCall s keep b ML CACHE hb hd.1 hd.2) H.sweepMust (L.henv rk)

/-- **THE LOOP GATE'S RETURN AT A SAMPLE WITH NO BELL IN PROGRESS, FROM THE LOOP'S LEAVES, AT ANY
KIND** (track I25): from `NestLoopLeaves` at `P = Pf = ∅` (`above_empty`) and the induction
hypothesis at the height of the SCC, the gate RETURNS `[M CA']`, the returned cache has the tower's
rest predicate `RKD SC0 MO0 inl ∅` (`RK` by `rk_uni`, the kind by `NestKind.uni`, given that the
kind admits a map of `FinW`s: `huok`, no hypothesis at the kinds `Noun` and `nestKindOf F st N MONO`)
and agrees with `env` (the leaf `henv`), `M` holds every member and its pairs are pairs of the new
`nary.cache`.  `loopHyp_nest`, then `loopGate_ret`.  This is the loop case of the gate of
`+compile-unary` (`Glue.gateRestAt_of_leaves`: the leaf `scc` of `GateLeaves` until then, which
asked the loop's hypotheses a second time, at `RNest`), read off the SAME leaves as the loop half of
the field `table` (`sccLoopOut_nest`). -/
theorem sccRet_nest {F : FinData} {st : PSt} {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun}
    {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {nout : Noun → NeedOrd} {COLE : Noun}
    (L : NestLoopLeaves F st env SC0 MO0 CODE JETS CALLS JH inl ht D h S (fun _ => False) (fun _ => False) x NR CR
      r xs order kids nout COLE)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hSh : ∀ k ∈ tapList S, ht k = h) (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v) {b : Bell}
    (hsc : getF mugF b.toNoun SC0 = some (C (A 0) S))
    (hnd : (∀ n, S ≠ C n (C (A 0) (A 0))) ∨ ∃ n, S = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hLR : LoopRest env (Compiler.RKD SC0 MO0 inl (fun _ => False)) (fun _ => False) S x NR CR)
    (huok : ∀ M, IsMap mugF M → (∀ k v, Get M k v → FinW F st k v) → NestKind.uOk MO0 M) :
    ∃ M CA', nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M CA') ∧
      Compiler.RKD SC0 MO0 inl (fun _ => False) ⟨CA', x.soft, x.sofs⟩ ∧ AgreeE env ⟨CA', x.soft, x.sofs⟩ ∧
      (∀ k ∈ tapList S, KIn M k) ∧ IsMap mugF M ∧ ∀ k v, Get M k v → ∃ NU, slot? 2 CA' = some NU ∧ Get NU k v := by
  have H := loopHyp_nest L hIH (above_empty ht h) hSh hsg hcj hsc hnd hLR
  obtain ⟨M, NR', REST, NARYU, hgate, hR, hus, hNU, hM, hfin, hrk, hag, hall⟩ :=
    loopGate_ret H (fun rk s hs b' hb' => L.henv rk s hs b' hb') (fun k hk => ((hsg _ _ hsc).2.2 k hk).1)
  exact ⟨M, C NARYU REST, hgate, ⟨Compiler.rKP_empty.2 hrk, NestKind.uni hR.2 (huok M hM hfin) hNU hus⟩, hag, hall, hM,
    fun k v hg => ⟨NARYU, by simp [nock_exec], (hus k v).2 (Or.inl hg)⟩⟩

/-- **The pairs of the map a nested loop returns are `FinW`s**, from the same leaves (the kind's
leaf of a loop callee): `loopGate_out` at `loopHyp_nest`. -/
theorem finW_nest {F : FinData} {st : PSt} {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun} {P Pf : Noun → Prop}
    {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {nout : Noun → NeedOrd} {COLE : Noun}
    (L : NestLoopLeaves F st env SC0 MO0 CODE JETS CALLS JH inl ht D h S P Pf x NR CR r xs order kids nout COLE)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h) (hab : Above ht h P Pf)
    (hSh : ∀ k ∈ tapList S, ht k = h) (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v) {b : Bell}
    (hsc : getF mugF b.toNoun SC0 = some (C (A 0) S))
    (hnd : (∀ n, S ≠ C n (C (A 0) (A 0))) ∨ ∃ n, S = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hLR : LoopRest env (Compiler.RKD SC0 MO0 inl Pf) P S x NR CR) {M T : Noun}
    (hn : nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T)) :
    ∀ k v, Get M k v → FinW F st k v := by
  obtain ⟨M', NR', REST, NARYU, s, -, -, hgate, hM, -⟩ := loopGate_out (loopHyp_nest L hIH hab hSh hsg hcj hsc hnd hLR) L.henv
  have e : (some (C M T) : Option Noun) = some (C M' (C NARYU REST)) := hn.symm.trans hgate
  simp only [Option.some.injEq, Noun.cell.injEq] at e
  obtain ⟨rfl, -⟩ := e
  exact hM

/-- **WHAT THE TOWER AT THE KIND OF `RNest` TAKES OF ONE CALLEE, AS LEAVES** (track K35):
* a one-bell callee: K's record `OneCalleeA` or `OneCalleeS` (its `OneRunS` is asked under the
  induction hypothesis at the height of the bell) AND the kind's leaf of the one pair it puts
  (`KindLeafAt`: the entry is a pair of `N` or a `FinW`, that is, `F` admits the one-bell compile;
  not derived: nothing ties `F` to `OneCalleeS`'s finisher yet);
* a callee whose SCC `S` goes through the loop: at every rest where the tower runs the loop, with
  bells in progress above the callee, a configuration with `NestLoopLeaves`.
Nothing here is the tower's conclusion: the fields that need it take `CCBelowD` at the height of
the callee. -/
def NestCalleeLeaves (F : FinData) (st : PSt) (env : Comp.CallEnv) (SC0 N MONO CODE JETS CALLS JH : Noun)
    (inl : Noun → Option Nomm) (ht : Noun → Nat) (D : Bell → Prop) (b : Bell) : Prop :=
  ((OneCalleeA env SC0 CODE CALLS inl b ∨ OneCalleeS env SC0 (nestKindOf F st N MONO) CODE JETS CALLS JH inl ht D b) ∧
      KindLeafAt (nestKindOf F st N MONO) env SC0 CODE JETS CALLS JH inl (Above ht (ht b.toNoun)) b) ∨
    ∃ S, getF mugF b.toNoun SC0 = some (C (A 0) S) ∧
      ((∀ n, S ≠ C n (C (A 0) (A 0))) ∨ ∃ n, S = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n) ∧
      ∀ (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun), Above ht (ht b.toNoun) P Pf →
        LoopRest env (Compiler.RKD SC0 (nestKindOf F st N MONO) inl Pf) P S x NR CR →
        ∃ r xs order kids nout COLE, NestLoopLeaves F st env SC0 (nestKindOf F st N MONO) CODE JETS CALLS JH inl ht D
          (ht b.toNoun) S P Pf x NR CR r xs order kids nout COLE

/-- **`CCBelowD` AT THE KIND OF `RNest` FROM THE LEAVES OF THE LOOPS AND OF THE ONE-BELL COMPILES,
NOTHING CIRCULAR** (track K35; until then it took K32's `hgate`, the pairs of the map a nested
compile returns, as a hypothesis, over a family of kinds): the induction on height
`cCBelowD_of_tableDS` at the one kind `nestKindOf F st N MONO`.  The table's loop half
(`SccLoopGate` under `CCBelowD .. (ht b)`) is `sccLoopOut_nest`, the kind's leaf of a loop callee is
`finW_nest`; both take the induction hypothesis at the height of the callee, which is what the
step of the induction holds.  The family of kinds of track K32 is not needed any more: the loop
gate runs at the tower's own rest predicate `RKD .. Pf` of the OUTER kind (`LoopHyp` is over `R`),
not at `RNest` of the nested sample's `nary.cache`. -/
theorem cCBelowD_rNest {F : FinData} {st : PSt} {N MONO SC0 CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {env : Comp.CallEnv} {ht : Noun → Nat} {D : Bell → Prop} (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v) (hht : HtScc SC0 ht)
    (hL : ∀ b, D b → NestCalleeLeaves F st env SC0 N MONO CODE JETS CALLS JH inl ht D b) (h : Nat) :
    CCBelowD env SC0 (nestKindOf F st N MONO) CODE JETS CALLS JH inl ht D h :=
  cCBelowD_of_tableDS (K := (· = nestKindOf F st N MONO)) hsg hcj hht
    (fun m hm b hD => by
      subst hm
      rcases hL b hD with ⟨hone, -⟩ | ⟨S, hsc, hnd, hl⟩
      · exact Or.inl hone
      · refine Or.inr ⟨S, hsc, hnd, fun P Pf hab hIH x NR CR hLR => ?_⟩
        obtain ⟨r, xs, order, kids, nout, COLE, L⟩ := hl P Pf x NR CR hab hLR
        exact sccLoopOut_nest L hIH hab (hht _ _ hsc) hsg hcj hsc hnd hLR)
    (fun m hm b hD hIH => by
      subst hm
      rcases hL b hD with ⟨-, hk⟩ | ⟨S, hsc, hnd, hl⟩
      · exact hk
      · refine kindLeafAt_rNest fun S' P Pf hab x NR CR hsc' hLR M T hn k v hg => ?_
        have e := hsc.symm.trans hsc'
        simp only [Option.some.injEq, Noun.cell.injEq, true_and] at e
        subst e
        obtain ⟨r, xs, order, kids, nout, COLE, L⟩ := hl P Pf x NR CR hab hLR
        exact Or.inr (Or.inr (finW_nest L (hIH _ rfl) hab (hht _ _ hsc) hsg hcj hsc hnd hLR hn k v hg)))
    h _ rfl

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.MemDoneStat
#check @Formalization.SkaModel.Glue.memDoneCallS2_nest
#print axioms Formalization.SkaModel.Glue.memDoneCallS2_nest
#check @Formalization.SkaModel.Glue.SweepStat
#check @Formalization.SkaModel.Glue.sweepLeftT_nest
#print axioms Formalization.SkaModel.Glue.sweepLeftT_nest
#check @Formalization.SkaModel.Glue.NestLoopLeaves
#check @Formalization.SkaModel.Glue.loopHyp_nest
#check @Formalization.SkaModel.Glue.sccLoopOut_nest
#check @Formalization.SkaModel.Glue.finW_nest
#check @Formalization.SkaModel.Glue.sccRet_nest
#print axioms Formalization.SkaModel.Glue.sccRet_nest
#check @Formalization.SkaModel.Glue.NestCalleeLeaves
#check @Formalization.SkaModel.Glue.cCBelowD_rNest
#print axioms Formalization.SkaModel.Glue.sccLoopOut_nest
#print axioms Formalization.SkaModel.Glue.cCBelowD_rNest

-- Track K55: the leaf `doneCall` at the states of the final pass, the sweep's need where it is read.
#check @Formalization.Compiler.MemGateAt
#check @Formalization.Compiler.MemGate.at
#check @Formalization.Compiler.fin_fold
#check @Formalization.Compiler.fin_scc_gate
#check @Formalization.Compiler.trap_loop
#check @Formalization.Compiler.csf_fix_loop
#check @Formalization.Compiler.csi_gate_loop
#check @Formalization.Compiler.csi_gate_loop_d
#check @Formalization.Compiler.csi_gate_ranked
#check @Formalization.Compiler.csi_gate_ranked_dec
#check @Formalization.Compiler.csi_gate_ranked_soft2T
#check @Formalization.Compiler.memDoneEnt_realS2
#check @Formalization.Compiler.memGate_done_KS2
#check @Formalization.Compiler.doneInvS2
#check @Formalization.Compiler.SweepCallee
#check @Formalization.Compiler.needStep_sweep
#check @Formalization.Compiler.sweepLeftT_of_below
#check @Formalization.SkaModel.Glue.loopGate_out
#check @Formalization.SkaModel.Glue.sccLoopOut_of_soft2T
#check @Formalization.SkaModel.Glue.sweepLeftT_nest
#check @Formalization.SkaModel.Glue.sccLoopOut_nest
#print axioms Formalization.Compiler.csi_gate_ranked_soft2T
#print axioms Formalization.Compiler.doneInvS2
#print axioms Formalization.SkaModel.Glue.loopGate_out
#print axioms Formalization.SkaModel.Glue.sccLoopOut_of_soft2T
#print axioms Formalization.SkaModel.Glue.sweepLeftT_nest
#print axioms Formalization.SkaModel.Glue.sccLoopOut_nest
