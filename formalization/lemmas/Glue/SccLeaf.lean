import lemmas.Glue.RefSoft
import lemmas.Compiler.PokeLinkDire
import lemmas.Compiler.PokeLinkTop7

/-!
# The leaf `scc` of `CompLeaves16` from named leaves (track I5, 2026-12-01)

`CompLeaves16.scc` (`Glue/Assemble16.lean`), at the reference `refS D` and the reached states
`I17` of `gap17`: what the pill's `+compile-scc` returns and writes into `nary.cache` is the
reference's, up to `SameO`, and it keeps `CacheOKR`.

## Two findings on the statement

* **F1, the final pass pessimizes** (`tools/hoon/pessfinal.py`, `pessfinal.txt`; the SCC `r4-9`
  of one gate calling itself, and `r5-57` of two gates).  On `%done`, `member` puts `(finish ~)`
  only when `need-pessimized = need-new`; otherwise it puts `(finish `need-pessimized)`, the
  `+coerce-soft` branch, and the entry of `nary.cache` has the need `need-pessimized`.  At `r4-9`
  the last `%must` compile finds a finer shape than the entry, the kept join keeps the entry, the
  loop ends, and the final pass pessimizes.  The references `refR D` / `softR D` are `(finish ~)`
  (`finishLFCR` / `finishLFCS2`, need `need-new`), and no model has `+coerce-soft`.  So with `D`
  the compiler's data (`D.ord` the shape of `+collapse-shape` in the final pass) the field `scc`
  is FALSE there (`SameO` keeps the need), and so is `callee` (the callers read
  `need-pessimized`).  Smallest honest restatement: the reference's n-ary form takes the
  pessimized need of the final pass (one more piece of `D`) and ends in `+coerce-soft` when
  there is one.  DONE (track I6): `D.pes`, `softR D` ends at it (`Comp.finPes`, the model
  `coerceSoftM` of `+coerce-soft`, checked on the compiler in `Ska/SccLoopPessCheck.lean`), and
  `refS D` is `softR D` at a pessimized n-ary form (`Glue/RefSoft.lean`).  The theorem below is
  stated over ANY written reference `W` (`sccAt_of`), and at `softR D` with the final pass's
  finish, pessimized or not, as one more piece of the final pass's data (`SccFinal`).
* **F2, the hit**: when every member of the SCC is already in `nary.cache`, `+compile-scc-in`
  returns those entries.  The field's first conjunct asks them to be the reference's with NO
  `CacheOKR` premise, and with no premise that `b` misses.  That is `CacheOKR` at a reached state:
  true only by the induction of the assembly, not provable of the leaf alone.  The one use
  (`compileStep_specOnR`, `Glue/PokeOnR.lean`) has both `hok : CacheOKR .. st.cache` and the miss
  of `b`.  Honest restatement: `hok` in front of both conjuncts (`SccAt`).  DONE (track I6): the
  fields `CompStateOnR.scc` (`Glue/PokeOnR.lean`) and `CompLeaves16.scc` are `SccAt` now, and the
  leaf `hReach` (`CacheOKR` at the reached states, circular with the assembly) is gone.

* **F3, the n-ary reference had no hint case** (track I7, `tools/hoon/sccreal.py --pess-fast`):
  `finishLFCR` runs `runLCMR env false` and `finishLFCS2` runs `runLCS2`, and both were `none`
  at a hint, so `refR`, `softR` and `refS` were `none` at an SCC member whose `+inlined` nomm
  holds a hint, and the compiler compiles such members (a `~/` gate that calls a sibling arm has
  the arm's `%fast` hint in its nomm: `fast-r4-9`, 10 hints; `!:` code has a `%spot` at every
  node).  REPAIRED (track I8) but for one case: `runLCS2` has the hint cases of `+run` (the text
  of `runLCHR` at `mono` `|`, `tools/gen/runlch.py`), so `finishLFCS2`, `softR` and `refS` answer
  there, with the compiler's straight block for block (`Ska/SccLoopPessCheck.lean`,
  `Ska/SccLoopHintCheck.lean`: `%fast`, `%spot`, `%mean`, `%12`).  `refR` is unchanged (`none`
  at a hint).  STILL FALSE: `SccFinal.nary` below at a member whose nomm holds a DEFERRED `%mean`
  (the nomm `%mean` with no constant; `%hmp` / `%hme`, `+soft-new` of kind `%mean`): no run
  models it, `finishLFCS2` is `none`, the compiler writes an entry (case `hm3` of `sccreal.py
  --hint`).

## The theorem and its leaves

`sccAt_of`: `SccAt Ar ref I` from `SccWrites Ar W I` and `WritesLe Ar W ref I`, for any `W`.
`sccAt17_of`: the field `CompLeaves16.scc` at `refS D` (`SccAt Ar (refS D) I17`), from

1. `SccFinal Ar F I17` (I, K, A, P: the pill's loop): the returned map is inside the new
   `nary.cache`, `mono.cache` is kept, and every NEW entry of `nary.cache` is `finishLFCS2` of
   the final pass's data `F st b env nm ord pes` (the environment, the nomm of `+inlined`, the
   shape of `+collapse-shape`, the pessimized need `member` finishes with or none) under the
   table's `+sound` and the bake of `less.b`.  Since track I6 it covers the pessimized finish
   (F1); open items (a), (c), (e), (g) of the brief are inside it, (b) is
   `rinOk_cole17` below.  Its fields `mono`, `ret` and the "old or new" of `nary` are checked on
   the compiler (`tools/hoon/sccwrites.hoon`), the straight of `(finish ~)` against `finishLFCS2`
   by the `#guard`s of `Ska/SccLoopSoftTryCheck.lean` (no ring there);
2. `DFix D F I17` (ONE condition on `D`, item (d)): the soft model at `D.env`, `D.inl`, `D.ord`,
   `D.bake`, `D.pes` of a bell IS the soft model at the final pass's data, at every reached state that
   compiles it (the straights, not the environments as functions).  It says the straight does
   not depend on the cache the compile starts from (`tools/hoon/sccwrites.hoon`: 7 SCCs, three
   starting caches each, one straight);
3. `SoftAgree Ar D I17` (R, item (f)): where the ring model `refR D` answers at a reached state,
   the soft model's straight is the same up to `SameO`;

`compileSccP_csi`: the route's `+compile-scc` IS `+compile-scc-in` on the same sample (the nock
run the loop gates `csi_hit`, `csi_gate_ranked_soft2F` speak of).
`rinOk_cole17` (item (b)): at an `I17` state every ring the environment reads of `call.cole` is a
ring noun, the hypothesis `hring` of `csi_gate_ranked_soft2F`.
`cole17`, `cole_ringOf`, `cole_envOf17` (track I7): the entry of a bell in `call.cole` is the
environment's ring, the hypothesis `hcole` of `csi_gate_ranked_soft2F` (the pessimized finish
reads the ring of the bell itself: `+coerce-soft`, linked in `Compiler/CompCoerceSoft.lean`).

What `SccFinal` still needs after track I7 (the pill link of `+coerce-soft` is done, and
`mem_done_stepS2` exports the entry it writes): F3; the exported entries through the final fold
(`fin_fold` of `CompSccLoopFin.lean`, generic in the relation: a list-indexed invariant "every
member done so far has its exported entry"), `UniSpec`, the hit by `csi_hit`, the decode; `RK`
with the content of the nested writes; and the gate's own hypotheses (`Ranked`, `SweepLeft`, the
run link of `MemDoneCallS2`, "the model answers").
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

variable {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}

/-! ## The field, restated (F2), over any written reference -/

/-- **The field `scc`** (of `CompLeaves16` and `CompStateOnR`, at `PSt`), `CacheOKR` of the start
in front of both conjuncts (finding F2).  Asked at a key `b` of the code table WITH NO
`nary.cache` entry (N10, 2026-12-04; so are `SccWrites` and `SccFinal` below): the pairs at which
a `[%dire b |]` poke runs `+compile-scc`.  At a key with an entry the poke returns the entry, and
at a bell that is no key the gate crashes (`Glue.compileScc_noKey`), so the one consumer
(`compileStep_specOnR`) has both. -/
def SccAt (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    CacheOKR Ar ref st.long st.jets st.hot st.cache →
    (∀ b' s, Treap.get m b' = some s → ∃ s', ref st.long st.jets st.hot b' false = some s' ∧ SameO Ar s s') ∧
      CacheOKR Ar ref st.long st.jets st.hot c'

/-- **What `+compile-scc` writes, exactly**, against a reference `W` of the written n-ary forms:
`mono.cache` is kept, the returned map is inside the new `nary.cache`, and every entry of the new
`nary.cache` is an old one or `W`'s. -/
structure SccWrites (Ar : ArmsP) (W : Ref FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop) : Prop where
  mono : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    ∀ b' s, Treap.get c'.mono b' = some s → Treap.get st.cache.mono b' = some s
  ret : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    ∀ b' s, Treap.get m b' = some s → Treap.get c'.nary b' = some s
  nary : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    ∀ b' s, Treap.get c'.nary b' = some s →
      Treap.get st.cache.nary b' = some s ∨ W st.long st.jets st.hot b' false = some s

/-- **The written n-ary forms are the reference's, up to `SameO`**, at the states in `I` (where
the compile writes them: G6, 2026-12-01; until then at every table, jets noun and `jets-hot`). -/
def WritesLe (Ar : ArmsP) (W ref : Ref FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop) : Prop :=
  ∀ (st : PSt) b s, I st → W st.long st.jets st.hot b false = some s →
    ∃ s', ref st.long st.jets st.hot b false = some s' ∧ SameO Ar s s'

/-- **The restated field from what the compile writes**, for any written reference `W`. -/
theorem sccAt_of {W ref : Ref FinMap (TreapMap mugF) Noun Noun} {I : PSt → Prop} (hWr : SccWrites Ar W I)
    (hW : WritesLe Ar W ref I) : SccAt Ar ref I := by
  intro st b e q m c' hi he hn hq hs hok
  have hk : CacheOKR Ar ref st.long st.jets st.hot c' :=
    ⟨fun b' s h => hok.1 b' s (hWr.mono st b e q m c' hi he hn hq hs b' s h), fun b' s h => by
      rcases hWr.nary st b e q m c' hi he hn hq hs b' s h with h1 | h1
      · exact hok.2 b' s h1
      · exact hW st b' s hi h1⟩
  exact ⟨fun b' s h => hk.2 b' s (hWr.ret st b e q m c' hi he hn hq hs b' s h), hk⟩

/-! ## At the soft model: the final pass's data, and `D` its fixed point -/

/-- **The data of the final pass**: `F st b env nm ord` says that the `%done` compile of the
member `b`, in a `+compile-scc` that starts at the state `st` (the SCC of the call, or the SCC of
a callee its runs compile), runs in the environment `env` on the nomm `nm` of `+inlined`, that
`+collapse-shape` gives the shape `ord`, and that `member` finishes it with `(finish pes)`: `~`,
or the pessimized need (the kept join of the compile's need with the entry's, when it is not
the compile's). -/
abbrev FinData := PSt → Bell → Comp.CallEnv → Nomm → NeedOrd → Option NeedOrd → Prop

/-- **Leaf (I, K, A, P): the pill's `+compile-scc` on the soft model.**  As `SccWrites`, with
every new entry of `nary.cache` the soft model's straight (`finishLFCS2` at the final pass's
finish: `(finish ~)`, or `+coerce-soft` at the pessimized need, finding F1) at the final pass's
data, under the table's `+sound` and the bake of `less.b`.  The three fields are asked at a key
`b` of the code table with no `nary.cache` entry (N10, 2026-12-04; until then at EVERY bell `b`:
at a key with an entry, where the poke never calls `+compile-scc`, and at a bell that is no key,
X6 section 4). -/
structure SccFinal (Ar : ArmsP) (F : FinData) (I : PSt → Prop) : Prop where
  mono : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    ∀ b' s, Treap.get c'.mono b' = some s → Treap.get st.cache.mono b' = some s
  ret : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    ∀ b' s, Treap.get m b' = some s → Treap.get c'.nary b' = some s
  nary : ∀ (st : PSt) b (e : VarEntry FinMap) q m c', I st → FinMap.get st.long.code b = some e →
    Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
    Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some (m, c') →
    ∀ b' s, Treap.get c'.nary b' = some s → Treap.get st.cache.nary b' = some s ∨
      ∃ env nm ord pes cape data, F st b' env nm ord pes ∧ b'.less = Sock.mk cape data ∧
        (realOf st.long.code b').isSome ∧
        Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b', np)) = some s

/-- **`D` is the loop's fixed point** (the ONE condition on `D`): at every reached state, the
pieces of `D` at a bell give the straight of the final pass that compiles it.  It does NOT ask
`D.env` to be the run's environment as a function (the run's environment reads the cache it
starts from at bells the compile never calls, so that would be unsatisfiable): only that the
soft model at `D`'s pieces is the soft model at the run's data.  So the straight is a function
of `long-ska`, the jets and `jets-hot`, not of the cache the compile starts from (checked on the
compiler: `tools/hoon/sccwrites.hoon`, `%same`, `%stale`, `%fresh`). -/
def DFix (D : CompData FinMap (TreapMap mugF) Noun Noun) (F : FinData) (I : PSt → Prop) : Prop :=
  ∀ (st : PSt) b env nm ord pes cape data, I st → F st b env nm ord pes → b.less = Sock.mk cape data →
    ((D.inl st.long st.jets st.hot b).bind fun nm' =>
      Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) (D.env st.long st.jets st.hot b false) (snP st.long)
        TreapMap.tap nm' (D.ord st.long st.jets st.hot b) cape (D.bake st.long st.jets st.hot b)
        ((D.pes st.long st.jets st.hot b).map fun np => (b, np)))
      = Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b, np))

/-- **What the compile writes is `softR D`**, when `D` is the fixed point of the final pass's data. -/
theorem sccWrites_softR {F : FinData} {I : PSt → Prop} (hF : SccFinal Ar F I) (hD : DFix D F I) :
    SccWrites Ar (softR D) I where
  mono := hF.mono
  ret := hF.ret
  nary := by
    intro st b e q m c' hi he hn hq hs b' s h
    rcases hF.nary st b e q m c' hi he hn hq hs b' s h with h1 | ⟨env, nm, ord, pes, cape, data, hf, hl, hr, hfin⟩
    · exact Or.inl h1
    · right
      have e := hD st b' env nm ord pes cape data hi hf hl
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
      simp only [softR, Bool.false_eq_true, if_false, hl, hx, Option.bind_some]
      exact e.trans hfin

/-- **Leaf (R): where the ring model answers and the final pass does not pessimize, the soft
model's straight is the same up to `SameO`** (`RingEraseF` of `finishLFCS2` against `finishLFCR`,
with `OptRing`; at a pessimized form the two have different needs, and `refS` is the soft
model).  Asked at the states in `I` (G6: where the compile writes the forms). -/
def SoftAgree (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop) : Prop :=
  ∀ (st : PSt) b x s, I st → D.pes st.long st.jets st.hot b = none → refR D st.long st.jets st.hot b false = some x →
    softR D st.long st.jets st.hot b false = some s → SameO Ar s x

/-- `softR D` is `refS D` up to `SameO`. -/
theorem writesLe_softR {I : PSt → Prop} (hE : SoftAgree Ar D I) : WritesLe Ar (softR D) (refS D) I := by
  intro st b s hi hs
  cases hp : D.pes st.long st.jets st.hot b with
  | some np => exact ⟨s, (refS_pes (by rw [hp]; exact Option.some_ne_none np)).trans hs, sameO_refl Ar s⟩
  | none =>
    cases e : refR D st.long st.jets st.hot b false with
    | some x => exact ⟨x, refS_of_refR (Or.inr hp) e, hE st b x s hi hp e hs⟩
    | none =>
      refine ⟨s, ?_, sameO_refl Ar s⟩
      unfold refS
      rw [if_neg (fun hc => hc.2 hp), e]
      exact hs

/-- **The leaf `CompLeaves16.scc` at `refS D`** (at `I := I17` it is the term for the field `scc`
of `CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar)`, which is `SccAt Ar (refS D) I17` unfolded),
from the pill's loop on the soft model (`SccFinal`), `D` its fixed point (`DFix`) and the ring
erasure of the soft model (`SoftAgree`). -/
theorem sccAt17_of {F : FinData} {I : PSt → Prop} (hF : SccFinal Ar F I) (hD : DFix D F I)
    (hE : SoftAgree Ar D I) : SccAt Ar (refS D) I :=
  sccAt_of (sccWrites_softR hF hD) (writesLe_softR hE)

/-! ## The pill side: the route's `+compile-scc` is `+compile-scc-in`; the rings (item (b)) -/

/-- **`compileSccP` returns what `+compile-scc-in` returns on the same sample**: the nock run
of `csi_hit` and of the loop gate `csi_gate_ranked_soft2F`. -/
theorem compileSccP_csi {fl : Flags} {sc : FinMap Bell Unit} {L : LongB FinMap} {j h : Noun}
    {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    {r : FinMap Bell (Straight (TreapMap mugF)) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hs : compileSccP fl sc L j h c = some r) :
    nock (C csiBody (C (csiSam (FinMap.setNoun sc) (C (codeNoun fl L.code) (C j (callsNoun L))) h (cacheNoun c))
      compK)) csiBody = some (C (r.1.toNoun Straight.toNoun) (cacheNoun r.2)) := by
  unfold compileSccP at hs
  split at hs
  · rename_i hx
    obtain rfl := Option.some.inj hs
    exact (cscG_iff _ _ _ _ _ _).1 (Classical.choose_spec hx)
  · cases hs

/-- A map of ring nouns gives ring nouns to `ringOf`. -/
theorem rinOk_ringOf {cm : Noun} (hm : IsMap mugF cm) (h : ∀ k v, Get cm k v → ∃ n : Ring, v = n.toNoun)
    (b : Bell) : RinOk (ringOf cm b) := by
  unfold ringOf
  split
  · rename_i r hg
    obtain ⟨n, rfl⟩ := h _ _ (getF_get_map hm hg)
    exact Comp.ringNoun_toNoun n
  · trivial

/-- **`call.cole` at a `PGood6` state** is a map whose values are ring nouns.  Track I23: from
`PGood6` alone (until then from `I17`, of which only `PGood6` was read), so it holds at the state of
a `%full` poke after `+ska-poke` too, where the gate record is asked (`UnaryRun`, second kind). -/
theorem cole17 {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood6 Cls st) {COLE : Noun}
    (hc : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) :
    IsMap mugF COLE ∧ ∀ k v, Get COLE k v → ∃ n : Ring, v = n.toNoun := by
  obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, -, hca⟩ := gateCole_of_good hg
  obtain ⟨cm, h1, h2, h3⟩ := hg.good5.good4.good3.good2.good.jets.1
  rw [hca] at hc
  obtain rfl := Option.some.inj hc
  rw [hj] at h1
  have e : slot? 126 (C r1 (C r2 (C r3 (C r4 (C pd (C ca bk)))))) = some ca := by simp [nock_exec]
  rw [e] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨h2, h3⟩

/-- **Item (b): the rings of `call.cole` at a reached state are ring nouns** (P's `PGood9`), so
an environment that reads `ringOf COLE` (`envOf CODE COLE ..`, `EnvFrom`) meets `hring` of
`csi_gate_ranked_soft2F`. -/
theorem rinOk_cole17 {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hi : PGood6 Cls st) {COLE : Noun}
    (hc : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (b : Bell) : RinOk (ringOf COLE b) :=
  rinOk_ringOf (cole17 hi hc).1 (cole17 hi hc).2 b

/-- The entry of a bell in a map is the unit of `ringOf`. -/
theorem cole_ringOf {cm : Noun} (hm : IsMap mugF cm) (b : Bell) :
    getF mugF b.toNoun cm = some (unitNoun id (ringOf cm b)) := by
  rcases getF_cases (k := b.toNoun) hm with h | ⟨u, h⟩
  · simp [ringOf, h, unitNoun]
  · simp [ringOf, h, unitNoun]

/-- **The entry of a bell in `call.cole` at a reached state is the environment's ring**: the
hypothesis `hcole` of `csi_gate_ranked_soft2F` (track I7: the pessimized finish reads the ring of
the bell itself there, `+coerce-soft`) for an environment `envOf CODE COLE ..`. -/
theorem cole_envOf17 {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hi : PGood6 Cls st) {COLE CODE : Noun}
    (hc : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (need : Bell → Option NeedOrd)
    (sure : Bell → NeedOrd) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (b : Bell) :
    getF mugF b.toNoun COLE = some (unitNoun id ((envOf CODE COLE need sure sof).ring b)) :=
  cole_ringOf (cole17 hi hc).1 b

/-- The same for the environment of the samples. -/
theorem rinOk_envOf17 {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hi : PGood6 Cls st) {COLE CODE : Noun}
    (hc : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (need : Bell → Option NeedOrd)
    (sure : Bell → NeedOrd) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (b : Bell) :
    RinOk ((envOf CODE COLE need sure sof).ring b) :=
  rinOk_cole17 hi hc b

end Glue
end SkaModel
end Formalization
