import lemmas.Glue.SccFinalOf
import lemmas.Compiler.CompSccOfSweepNest
import lemmas.Compiler.CompSccOfSoftMem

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
* **`cCBelowD_rNest`** (track K32): `CCBelowD` at the kinds `nestKindOf F st N MONO` from the table at
  those kinds and that fact of the gate per callee, where the fact of `b` takes `CCBelowD` at the
  height of `b` (the induction hypothesis: the circle is cut at `ht b`).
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
    {inl : Noun → Option Nomm} {env : Comp.CallEnv} {b : Bell}
    (H : ∀ (S : Noun) (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun), getF mugF b.toNoun SC0 = some (C (A 0) S) →
      LoopRest env (Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl Pf) P S x NR CR → ∀ M T,
      nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
      ∀ k v, Get M k v → Get NARY k v ∨ Get NR k v ∨ FinW F st k v) :
    KindLeafAt (nestKindOf F st NARY MONO) env SC0 CODE JETS CALLS JH inl b :=
  kindLeafAt_pairs fun S P Pf x NR CR hsc hLR M T hn k v hg => by
    rcases H S P Pf x NR CR hsc hLR M T hn k v hg with h | h | h
    · exact Or.inl h
    · obtain ⟨NR1, REST, hc, hw⟩ := hLR.2.1.2
      rw [hLR.2.2.1] at hc
      simp only [Noun.cell.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact hw k v h
    · exact Or.inr h

/-- **`CCBelowD` at the kinds of `RNest`, by the induction on height, with the kind's leaf in the
form the loop gate concludes** (track K32; `cCBelowD_of_tableDS` at the family of the kinds
`nestKindOf F st N MONO`, `N` in `KN`): from the table at every kind of the family (`hT`) and, per
callee `b`, what the gate `+compile-scc-in` returns on the SCC of `b` at a nested sample (`hgate`:
every pair of the returned map is a pair of `N`, of the nested sample's `nary.cache`, or a `FinW`),
GIVEN the induction hypothesis at the height of `b` at every kind of the family.  That premise is
where the circle "the leaf needs the loop gate, the loop gate's sweeps and `%done` runs need
`CCBelowD`" is cut: the sweeps and the `%done` runs of the SCC of `b` compile callees of height
below `ht b` only (`sweepMissStep_rNest` takes `CCBelowD` at the height of the SCC).  The family is
needed because the loop gate is stated at `RNest` of the nested sample's own `nary.cache`
(`LoopHyp`), which is another kind than the outer one; `KN := (· = NARY)` is one kind. -/
theorem cCBelowD_rNest {F : FinData} {st : PSt} {MONO SC0 CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {env : Comp.CallEnv} {ht : Noun → Nat} {D : Bell → Prop} {KN : Noun → Prop} (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v) (hht : HtScc SC0 ht)
    (hT : ∀ N, KN N → ∀ b, D b → CalleeHDS env SC0 (nestKindOf F st N MONO) CODE JETS CALLS JH inl ht D b)
    (hgate : ∀ N, KN N → ∀ b, D b →
      (∀ N', KN N' → CCBelowD env SC0 (nestKindOf F st N' MONO) CODE JETS CALLS JH inl ht D (ht b.toNoun)) →
      ∀ (S : Noun) (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun), getF mugF b.toNoun SC0 = some (C (A 0) S) →
      LoopRest env (Compiler.RKD SC0 (nestKindOf F st N MONO) inl Pf) P S x NR CR → ∀ M T,
      nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
      ∀ k v, Get M k v → Get N k v ∨ Get NR k v ∨ FinW F st k v)
    (h : Nat) (N : Noun) (hN : KN N) :
    CCBelowD env SC0 (nestKindOf F st N MONO) CODE JETS CALLS JH inl ht D h :=
  cCBelowD_of_tableDS (K := fun m => ∃ N, KN N ∧ m = nestKindOf F st N MONO) hsg hcj hht
    (fun m hm => by obtain ⟨N', hN', rfl⟩ := hm; exact hT N' hN')
    (fun m hm b hD hIH => by
      obtain ⟨N', hN', rfl⟩ := hm
      exact kindLeafAt_rNest (hgate N' hN' b hD fun N'' hN'' => hIH _ ⟨N'', hN'', rfl⟩))
    h _ ⟨N, hN, rfl⟩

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
the one loop link that is through rings, hints and soft calls feeds the record under `hG`.  What
it does not give: the leaves themselves at `RKD .. Pf` (`sweepMissStep_of_below` at `(P, Pf)` is
the sweeps' callee, `LoopOwn` is still stated at `RNest`), `LoopSide` at a nested sample, `henv`. -/
theorem sccLoopOut_of_soft2T {r : RealCfg} {xs : ShapeX} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} (rk : Ranked (cfgRealSS2 r xs snd order kids)) {nout : Noun → NeedOrd}
    {env : Comp.CallEnv} {SC0 : Noun} {inl : Noun → Option Nomm} {R : GenRest → Prop} [RestOK SC0 inl R]
    {P : Noun → Prop} {x : GenRest} {SCC CODE JETS CALLS JH NARY CR COLE : Noun}
    (hs : LoopSide snd SCC CODE JETS CALLS JH NARY CR r xs order kids env R P x St.empty COLE)
    (hnd : (∀ n, SCC ≠ C n (C (A 0) (A 0))) ∨ ∃ n, SCC = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hleftMay : ∀ (st : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
      LoopRS r.scc (fun _ => []) nout (QK env R P SCC x) st.ml st.sure ML CACHE →
      SweepLeftT r xs order kids inl env R P SCC x Mode.may (fun _ => NeedOrd.none) (A 0) st SCC CODE (C JETS CALLS) JH
        b ML CACHE)
    (hcallDone : ∀ (st : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
      LoopR r.scc (fun _ => []) nout (QK env R P SCC x) st.ml st.sure ML CACHE →
      MemDoneCallS2 { r with laze := lazeReal xs } snd order kids (fun _ => []) nout env R P SCC x st keep
        (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (A 0) csiBody SCC CODE (C JETS CALLS) JH (C NARY CR)
        b ML CACHE)
    (hleftMust : ∀ TOP, TopN (maySweep (cfgRealSS2 r xs snd order kids) (St.empty : St Noun NeedOrd)).ml TOP →
      ∀ (st : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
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
      hleftMay hcallDone St.empty hleftMust hs.cell hs.ml0 hs.sure0 hs.q0
  exact ⟨(cfgRealSS2 r xs snd order kids).scc, s, hs.cfg.scc, hsome, hout, Compiler.compileSccIn_sure_some _ _ _ s hsm,
    henv s hsm, M, NR, REST, NARYU, hLR.1.1, hLR.1.2.1, hLR.1.2.2.2, hNR, hNU, hus, hgate, m, hm⟩

/-- `sccLoopOut_of_soft2T` at the tower's rest predicate of the kind `nestKindOf`, any bells in
progress `Pf`: the instance the table's field asks (`SccLoopGate` is `SccLoopOut` at
`RKD SC0 MO0 inl Pf`). -/
example {F : FinData} {st : PSt} {N MONO SC0 : Noun} {inl : Noun → Option Nomm} {Pf : Noun → Prop} :
    RestOK SC0 inl (Compiler.RKD SC0 (nestKindOf F st N MONO) inl Pf) := inferInstance

end Glue
end SkaModel
end Formalization
