import proofs.Sound.Compile.FinGhostTab
import proofs.Sound.Compile.FinSccCong
import proofs.Total.SccParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The needs a `%dire` answers with only grow: the statements

The clauses `ans` and `mono` are not in `GhostAt`; **`NeedKeeps`** is the second half of `PokeSteps` verbatim, as one
theorem under `InvM`.  This file has the STATEMENTS only (each a `def .. : Prop` or a structure; nothing here is
proved):

* `NeedKeeps`: what is handed.
* `SccCongA`: a theorem, `Drv.sccCongA` (`proofs/Sound/Compile/FinSccCong.lean`).  It takes the agreement of
  the two caches only at the members and at the bells whose need the compile asks (`askBells`: `needB`), not at
  every called bell (`Drv.sccBells`: `callB`).  The plan of the driver follows the asks, so the bell of a `%mean` with
  a constant of `+mean-konst` is compiled in one run and not in another (it is in the cache only when something else
  asks it); the compile does not read the cache there (`runLCS2` at `Nomm.mean`: `env.need b` only without a
  constant).
* `GrowS`: what a `%dire` and a `%full` poke keep of `long-ska` and of the jets state at an old bell.
* `RunAt`: a run of the driver at a state: the table read off `long-ska` and the jets state with some `sccs.cache`
  and some SCC handed, a list of SCCs of bells with code, the statics, the run from a start cache.
* `TabStable` (TAB-STABLE): two tables read off two states with `GrowS` read alike at the old bells, and give an old
  bell the same SCC with the same two orders.
* `RunAgree` (CACHE-AGREE): two runs under tables that read alike at the SCCs of the first list, from two start
  caches of which the second holds the first and, beside it, only what the first run makes: an SCC of both lists
  has the same straights and the same sure needs behind both runs.
* `NeedRun`, `PokeRun` (the glue to `pokeSF`): the need a `%dire` by arguments answers with is the need of a
  cached straight or of the straight of a run at the state; a `%dire` or `%full` poke keeps the cache and adds to
  it only entries of a run at the state it leaves, from the cache it started with.
* `SureDom`: a clause of the invariant (the field `dom` of `InvXW`, `StartWhole.lean`): a bell with a sure need in
  `sure.cache` has a straight in `nary.cache`.  (SCC-CONG) asks the two caches to agree on the sure needs of the
  members before the compile; with `SureDom` and `Whole` both have none.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.Compiler (TreapMap)

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-! ## What is handed -/

/-- **(NEED-KEEPS): the needs a `%dire` answers with only grow over a `%dire` and a `%full` poke**, under `InvM`.  The
second half of `PokeSteps`.  ONE library: the section's (`libT`), in every clause of `InvM`; the top takes it at the
pill's library by `(libS := lib)`.  (So also `NeedRun`, `PokeRun`.) -/
structure NeedKeeps
    (pk : CSt M TM (JX M Regs) H (CRX M) → Ovum → Option (Prod TM × CSt M TM (JX M Regs) H (CRX M))) (gul : Noun := A 0) : Prop where
  dire : ∀ st b m p st', QRet.InvM (gul := gul) libT st → pk st (Ovum.dire b m) = some (p, st') →
    SkaModel.needOf pk st ≤ SkaModel.needOf pk st'
  full : ∀ st s f p st', QRet.InvM (gul := gul) libT st → pk st (Ovum.full s f) = some (p, st') →
    SkaModel.needOf pk st ≤ SkaModel.needOf pk st'

/-- `Total.NeedKeeps` is `QRet.NeedKeeps` (`proofs/Sound/Compile/FinGhostTab.lean`), field by field: the two texts are one. -/
theorem NeedKeeps.toFin
    {pk : CSt M TM (JX M Regs) H (CRX M) → Ovum → Option (Prod TM × CSt M TM (JX M Regs) H (CRX M))}
    (h : NeedKeeps (gul := gul) pk) : QRet.NeedKeeps (gul := gul) pk :=
  ⟨h.dire, h.full⟩

/-! ## The congruence of `+compile-scc-in` -/

/-- **The bells whose need the compile of an SCC asks**: its members and the asks (`needB`) of their inlined nomms.
`Drv.sccBells` with `needB` in the place of `callB`. -/
def askBells (T : Drv.Tab) (scc : List Bell) : List Bell :=
  scc ++ scc.flatMap fun b => ((T.inl b).map (needB (Drv.konS T))).getD []

/-- **(SCC-CONG-A)**: the compile of an SCC gives the same result from two tables that are alike at `Drv.sccBells` and two
caches that are alike at `askBells` (the need of the straight, the sure need) and whose `rets.cache` is alike at
`Drv.retBells` (the members and the callees of the direct calls of their inlined nomms: the bells of
`Drv.RetsCover`).  It is proved by `sccCongA` (`proofs/Sound/Compile/FinSccCong.lean`).  Without the clause on
`rets.cache` it is false: two caches with the same straights and sure needs, `c.rets b` a pair and `c'.rets b = ~`
at a member `b`, give two different straights of `b` (the code of a returning leaf hands the product back in parts
under the pair and whole under `~`). -/
def SccCongA : Prop :=
  ∀ (T T' : Drv.Tab) (fuel fuel' : Nat) (scc order : List Bell) (c c' : Drv.Cache) (log log' : List Drv.Ev)
    (r r' : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev),
    Drv.TabAgree (Drv.sccBells T scc) T T' → Drv.CacheAgree (askBells T scc) (Drv.retBells T scc) c c' →
    (∀ b ∈ order, b ∈ scc) →
    scc.all (fun b => (Drv.get c.nary b).isSome) = false →
    Drv.compileScc T fuel scc order c log = some r → Drv.compileScc T' fuel' scc order c' log' = some r' →
    r'.1 = r.1 ∧ ∀ b ∈ scc, Drv.get r'.2.1.sure b = Drv.get r.2.1.sure b

/-! ## The states -/

/-! `SureDom` ((SURE-DOM): a bell with a sure need in the cache has a straight in it) is defined in `SccParts.lean`;
it is the clause `dom` of `InvXW` (`StartWhole.lean`). -/

/-- **What the pokes `%dire` and `%full` keep at an old bell**: its entry of the code table (the flags are in it), its
ring, and its entry of `held.long-ska` (`+ska-poke` writes `held.lon` at the bells of `new-code` only, and
`new-code` has no bell that the code table had). -/
structure GrowS (L : LongB M) (j : JX M Regs) (L' : LongB M) (j' : JX M Regs) : Prop where
  code : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e
  cole : ∀ b e, Treap.get L.code b = some e → Treap.get j'.cole b = Treap.get j.cole b
  held : ∀ b e, Treap.get L.code b = some e →
    Treap.gut j'.held b (Cape.no, Cape.no) = Treap.gut j.held b (Cape.no, Cape.no)

/-- **A run of the driver at `long-ska` and the jets state `L`, `j`**, from the cache `c0`, over the list `l`, leaving
the cache `c`: the table that computes `+inlined` (`tabX0`; under `InlInv` it is the table of the instance,
`tabX_eq`), with some `sccs.cache` and some SCC handed that give every bell its class; the list holds SCCs of bells
with code, each with the two orders the table gives it; the statics of the list that the folds over the list take.

THE CACHE THE DRIVER RUNS AT is `c0` with the table of shapes `rt` in the place of its `rets`: `rt` is what
`+rets-scc` at the SCCs of all bells of the code table gives from `c0.rets` (`drvRets`, the `retsX` of the arms of
the instance).  `c0` itself is the cache read off the state (`cacheOf st.cache`): its `rets.cache` has no entry for
a bell that only the model of the driver compiles, and the compile of a caller reads the shape of such a bell. -/
def RunAt (L : LongB M) (j : JX M Regs) (c0 : Drv.Cache) (l : List (List Bell × List Bell)) (c : Drv.Cache) :
    Prop :=
  ∃ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (fuel : Nat) (log : List Drv.Ev) (rt : RTbl),
    SccT L.code (sccX sccFuelX L sccs scc) ∧
    (∀ so ∈ l, ∃ b, (Treap.get L.code b).isSome = true ∧ so = ordX sccFuelX L j sccs scc b) ∧
    drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (tapKeys L.code) c0.rets = some rt ∧
    Drv.ListStat (tabX0 sccFuelX L j sccs scc) l ⟨c0.nary, c0.sure, rt⟩ ∧
    (∀ so ∈ l, Drv.SccCov (tabX0 sccFuelX L j sccs scc) so) ∧ Drv.ListPart l ∧
    (∀ so ∈ l, Drv.Whole ⟨c0.nary, c0.sure, rt⟩ so.1) ∧ Drv.CacheOK ⟨c0.nary, c0.sure, rt⟩ ∧
    Drv.compileAll (tabX0 sccFuelX L j sccs scc) fuel l ⟨c0.nary, c0.sure, rt⟩ [] = some (c, log)

/-- **The shapes that a run at `L`, `j` from a cache with the table `r` reads are shapes of `P`**: every entry of
the driver's table of shapes (the `rt` of `RunAt`), at every `sccs.cache` and SCC handed that give every bell its
class, is the entry of `P`. -/
def DrvRetsLe (L : LongB M) (j : JX M Regs) (r : RTbl) (P : Bell → Option Rets) : Prop :=
  ∀ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (rt : RTbl), SccT L.code (sccX sccFuelX L sccs scc) →
    drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (tapKeys L.code) r = some rt →
    ∀ a v, Drv.get rt a = some v → P a = some v

/-! ## The three lemmas under `NeedKeeps` -/

/-- **(TAB-STABLE)**: over `GrowS`, with the scan invariants at both states, the two tables give an old bell the
same SCC with the same two orders, and read alike at every list of old bells. -/
def TabStable (M : Type → Type → Type) [Treap M] : Prop :=
  ∀ (lib : Lib) (L L' : LongB M) (j j' : JX M Regs) (sccs sccs' : M Bell (M Bell Unit)) (scc scc' : M Bell Unit),
    InvB lib L → CallsCover L.code → CallsIn L.code →
    InvB lib L' → CallsCover L'.code → CallsIn L'.code →
    GrowS L j L' j' →
    SccT L.code (sccX sccFuelX L sccs scc) → SccT L'.code (sccX sccFuelX L' sccs' scc') →
    (∀ b, (Treap.get L.code b).isSome = true →
      ordX sccFuelX L' j' sccs' scc' b = ordX sccFuelX L j sccs scc b) ∧
    ∀ bs : List Bell, (∀ b ∈ bs, (Treap.get L.code b).isSome = true) →
      Drv.TabAgree bs (tabX0 sccFuelX L j sccs scc) (tabX0 sccFuelX L' j' sccs' scc')

/-- **(CACHE-AGREE), the agreement of two runs.**  Two runs of the driver with the statics of their lists; the
tables read alike at the bells of every SCC of the first list; an SCC of the second list that shares a bell with
one of the first is that SCC with the same two orders; the second start cache holds the first, with the same sure
needs, and what it holds more at a bell of the first list is what the first run leaves there; the two start caches
have the same entry of `rets.cache` at the bells whose shape the compile of an SCC of BOTH lists reads
(`Drv.retBells`; nothing is asked at an SCC that only one run has).  Then an SCC of
both lists has the same straights and the same sure needs behind the two runs. -/
def RunAgree : Prop :=
  ∀ (T T' : Drv.Tab) (fuel fuel' : Nat) (l l' : List (List Bell × List Bell)) (c0 c c0' c' : Drv.Cache)
    (log log' : List Drv.Ev),
    (∀ a, T.hot a = Option.none) → TabOK T → Drv.ListStat T l c0 → (∀ so ∈ l, Drv.SccCov T so) → Drv.ListPart l →
    (∀ so ∈ l, Drv.Whole c0 so.1) → Drv.CacheOK c0 → SureDom c0 →
    (∀ a, T'.hot a = Option.none) → TabOK T' → Drv.ListStat T' l' c0' → (∀ so ∈ l', Drv.SccCov T' so) →
    Drv.ListPart l' → (∀ so ∈ l', Drv.Whole c0' so.1) → Drv.CacheOK c0' → SureDom c0' →
    Drv.compileAll T fuel l c0 [] = some (c, log) → Drv.compileAll T' fuel' l' c0' [] = some (c', log') →
    (∀ so ∈ l, Drv.TabAgree (Drv.sccBells T so.1) T T') →
    (∀ so ∈ l, ∀ so' ∈ l', (∃ a, a ∈ so.1 ∧ a ∈ so'.1) → so' = so) →
    (∀ b s, Drv.get c0.nary b = some s →
      Drv.get c0'.nary b = some s ∧ Drv.get c0'.sure b = Drv.get c0.sure b) →
    (∀ so ∈ l, ∀ b ∈ so.1, ∀ s, Drv.get c0'.nary b = some s →
      Drv.get c.nary b = some s ∧ Drv.get c0'.sure b = Drv.get c.sure b) →
    (∀ so ∈ l, so ∈ l' → ∀ b ∈ Drv.retBells T so.1, Drv.get c0'.rets b = Drv.get c0.rets b) →
    ∀ so ∈ l, so ∈ l' → ∀ b ∈ so.1,
      Drv.get c'.nary b = Drv.get c.nary b ∧ Drv.get c'.sure b = Drv.get c.sure b

/-- **The glue, one: the need a `%dire` by arguments answers with.**  It is the need of the cached straight, or
(no straight cached) the need of the straight that a run at the state, from the cache of the state, leaves at the
bell, the bell in an SCC of the list. -/
def NeedRun
    (pk : CSt M TM (JX M Regs) H (CRX M) → Ovum → Option (Prod TM × CSt M TM (JX M Regs) H (CRX M))) (gul : Noun := A 0) : Prop :=
  ∀ st a nd, QRet.InvM (gul := gul) libT st → SkaModel.needOf pk st a false = some nd →
    (∃ s, Treap.get st.cache.nary a = some s ∧ s.need = nd) ∨
    (Treap.get st.cache.nary a = none ∧ ∃ l c s, RunAt st.long st.jets (cacheOf st.cache) l c ∧
      (∃ so ∈ l, a ∈ so.1) ∧ Drv.get c.nary a = some s ∧ s.need = nd)

/-- **The glue, two: what a `%dire` or a `%full` poke does to the cache.**  `GrowS` from the state before to the
state behind; the cache keeps its straights and their sure needs; and either it is the cache as it was, or there
is a run at the state behind, from the cache before, and every straight of the cache behind is one of the cache
before or (at a bell of an SCC of the list) the one the run leaves, with the sure need the run leaves. -/
def PokeRun
    (pk : CSt M TM (JX M Regs) H (CRX M) → Ovum → Option (Prod TM × CSt M TM (JX M Regs) H (CRX M))) (gul : Noun := A 0) : Prop :=
  ∀ st o p st', QRet.InvM (gul := gul) libT st → ((∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f) →
    pk st o = some (p, st') →
    GrowS st.long st.jets st'.long st'.jets ∧
    (∀ b s, Drv.get (cacheOf st.cache).nary b = some s →
      Drv.get (cacheOf st'.cache).nary b = some s ∧ Drv.get (cacheOf st'.cache).sure b = Drv.get (cacheOf st.cache).sure b) ∧
    (cacheOf st'.cache = cacheOf st.cache ∨
      ∃ l c, RunAt st'.long st'.jets (cacheOf st.cache) l c ∧
        ∀ b s, Drv.get (cacheOf st'.cache).nary b = some s →
          Drv.get (cacheOf st.cache).nary b = some s ∨
          ((∃ so ∈ l, b ∈ so.1) ∧ Drv.get c.nary b = some s ∧
            Drv.get (cacheOf st'.cache).sure b = Drv.get c.sure b))

end Formalization.SkaModel.Total
