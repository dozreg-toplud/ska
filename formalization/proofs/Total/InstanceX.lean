import proofs.Total.Instance
import proofs.Total.ScanLoop
import proofs.Total.Demand
import proofs.Total.InstanceTypes
import proofs.Total.RetsDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The instance that is the Hoon's function: the definitions

`armsX` is an instance of the poke model in which NOTHING IS CHOSEN CLASSICALLY BUT FUEL.  Every definition of this file is
computable; the fuels are parameters (`fuel`, `bf` of the scan, `fS` of `+scc-of`, `fU` of the sweeps of the driver).

* The state is concrete: the rest of `long-ska` is `JX` (`ScanLoop.lean`: registrations, `call.cole`),
  the rest of the cache is `CRX`: `sure.cache` and `inl.cache`.
* **`sccArmF`**: `+scc-of` (Hoon 3571 to 3594): a hit of `sccs.cache`, else `scoMiss` (the noun model of the miss,
  `proofs/Sound/Analysis/TarjanSccOf.lean`) on the nouns of `calls.long-ska` and `sccs.cache`, at a fuel that is a parameter.
  The nouns it gives are read back against the bells of the state (`decSetC`, `decJugC`); `SccOfSpec.lean` shows
  that the set is the class of the bell and what `sccs.cache` gains.
* **`unaryArmX`**: `+compile-unary` (Hoon 4063).  It TAKES THE SCC IT IS HANDED: the members of the SCC of `func`
  are `~(tap in scc)` of its argument (`tapKeys scc`).  The SCC of another bell (a callee compiled on demand, Hoon
  5407; a candidate of `+inlined`, Hoon 3667) is what `+scc-of` gives on `sccs.cache` (`sccRead`).  The flags are
  READ FROM THE ENTRIES OF THE CODE TABLE (where the SCC loop of the scan wrote them), `call.cole` from `JX.cole`,
  `nary.cache` and `sure.cache` from the cache, and written back, of the plan only what was asked (`unaryRunX`).
  The depth of `+inlined` and of the plan is the number of bells of the code table (a bound of the rank `rkOf`).
* **`armsX`**: the scan `scanArmX` (`skaPokeB`, then `+tarjan`, the SCC loop and `+ska-cole-update`), `+scc-of` = `sccArmF`,
  `+compile-unary` = `unaryArmX`; the other arms are those of `A0`.

WHAT THE INSTANCE STILL DOES NOT FOLLOW IN THE HOON:

1. The compile on demand (`+callee-compiled`, Hoon 5403) is not run in place: the SCCs of the list `planU` are
   compiled callees first, and the cache keeps of them those that a compile ASKED the need of (`demandRun`,
   `Demand.lean`; a pure call whose product is not used is dropped before the ask, Hoon 4656).  The
   cache is the Hoon's: that the Nock of the pill returns the noun of this cache is proved where the arm is linked
   (`proofs/Link/Mono/Cut.lean` for `+compile-unary`, `proofs/Link/Compile` for `+compile-scc-in`).
2. `inl.cache` IS in the state (`CRX.inl`): read first by `tabX`, written by `inlWrite`.  Where
   the Hoon's `+inlined` reads its cache at a callee, the model computes the callee's nomm again (`InlInv`: one
   nomm).  The KEYS it writes are the Hoon's (`inlEnter`: nothing at a bell that has an entry, Hoon 3639).
3. `+scc-of` for a bell other than `func` is not threaded through the state, and need not be: after `+scc-of` of
   `func` every bell `func` reaches is a key, so every such call is a hit that hands the cache back as it was, at
   any fuel (`sccArmF_hit`, `SccOfSpec.lean`).  No difference from the Hoon is left here.
4. `jets-hot` is read as empty (`scanTab`: no hot jet; `coleUpdate` and `jetX` with no ring hot).  `+ska-cole-update`
   (Hoon 2196) is in the scan (`scanX`, `ColeMatch.lean`): `call.cole` is written for the new bells of the poke.
   `back.cole` and `pend.jets` are not in the state (a `%full` poke writes them, Hoon 2175 and `+cole-put`, and does
   not read them).
5. The registrations are the parameter `R` of the scan model, with `+register-fast` a field of `Env`; the tail of
   `+ska-poke` reads them through `X : RegsX R` (`core`, `arms`, `(flop new)`, and `new` emptied).  The gate `jetted`
   is the parameter `jet`: the Hoon's is `jetX X` (`ScanLoop.lean`); the theorems hold of every `jet`.
6. `+optimize`, the jetted root, `%jets`, `%fast` are the arms of `A0`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- A set noun as a set of bells, read against the candidates `cands`: the members of the set that are nouns of
candidates.  (`+validate-bell`, `Bell.ofNoun?`, is partial: it is not used to read the nouns back.) -/
def decSetC (cands : List Bell) (S : Noun) : M Bell Unit :=
  Treap.silt (cands.filter fun c => decide (c.toNoun ∈ preorder S))

/-- The value of a key in a map noun, by a walk of its nodes. -/
def jugGet (SC k : Noun) : Option Noun :=
  (preorder SC).findSome? fun n => match n with
    | Noun.cell k' v => if k' = k then some v else none
    | Noun.atom _ => none

/-- A pair put into a map, when there is a value. -/
def putOpt {β : Type} (acc : M Bell β) (c : Bell) : Option β → M Bell β
  | some v => Treap.put acc c v
  | none => acc

/-- `sccs.cache` with the pairs that the miss of `+scc-of` added: the old map, and for every candidate that was
not a key the set that the map noun `SC` has for it. -/
def decJugC (cands : List Bell) (sccs : M Bell (M Bell Unit)) (SC : Noun) : M Bell (M Bell Unit) :=
  cands.foldl (fun acc c => if Treap.has sccs c then acc else
    putOpt acc c ((jugGet SC c.toNoun).map (decSetC cands))) sccs

/-- **`+scc-of`** (Hoon 3572 to 3595) at the fuel `n` of the trap that builds `sub`.  A hit of `sccs` is handed
back; a miss is `scoMiss` on the nouns of `calls.long-ska` and `sccs.cache`, read back against the bell asked and
the bells of the code table. -/
def sccArmF (n : Nat) (b : Bell) (L : LongB M) (sccs : M Bell (M Bell Unit)) :
    Option (M Bell Unit × M Bell (M Bell Unit)) :=
  match Treap.get sccs b with
  | some s => some (s, sccs)
  | none =>
    (scoMiss b.toNoun (callsN L.code) (sccsN sccs) n).bind fun r =>
      match r with
      | Noun.cell S SC' => some (decSetC (b :: tapKeys L.code) S, decJugC (b :: tapKeys L.code) sccs SC')
      | Noun.atom _ => none

/-- The fuel of `+scc-of`, as a function of what it is called with. -/
abbrev SccFuel (M : Type → Type → Type) := Bell → LongB M → M Bell (M Bell Unit) → Nat

/-- The members of the SCC of a bell, in the order of `~(tap in scc)`, as `+scc-of` gives it on `sccs.cache`
(the bell alone if the model of `+scc-of` does not return). -/
def sccRead (fS : SccFuel M) (L : LongB M) (sccs : M Bell (M Bell Unit)) (b : Bell) : List Bell :=
  match sccArmF (fS b L sccs) b L sccs with
  | some q => tapKeys q.1
  | none => [b]

/-- The SCC of a bell while `func` is compiled with the SCC `scc` it was handed: `~(tap in scc)` for a member of
`scc`, else what `+scc-of` gives. -/
def sccX (fS : SccFuel M) (L : LongB M) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (b : Bell) : List Bell :=
  if b ∈ tapKeys scc then tapKeys scc else sccRead fS L sccs b

/-- The flag `pure` of a bell, read from its entry of the code table (`pure:(~(got by code.long-ska) b)`). -/
def flagX (L : LongB M) (b : Bell) : Option Bool := (flagsOf L.code b).map (·.1)

/-- **A bell with code has its flag**: the flags are in the entry. -/
theorem flagX_some {L : LongB M} {b : Bell} {m : Nomm} (h : realOf L.code b = some m) : ∃ pu, flagX L b = some pu := by
  unfold realOf at h
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e.flags.1, by simp [flagX, flagsOf, he]⟩

/-- The table of the driver before `+inlined`: the code, `calls` and flags of `long-ska`, the rings of the
jets state, no hot jet. -/
def tab0X (L : LongB M) (j : JX M R) : Drv.Tab := scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))

/-- The SCC of a bell with the DFS postorder of its members (`order`, Hoon 4328). -/
def ordX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) :
    Bell → List Bell × List Bell :=
  sccOrd (tab0X L j) (sccX fS L sccs scc)

/-- The table of the driver with the model of `+inlined` at the depth "number of bells of the code table", computed
at every bell (what `+inlined` gives from an empty `inl.cache`). -/
def tabX0 (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) : Drv.Tab :=
  withInl (tab0X L j) (ordX fS L j sccs scc) (fun _ => (Treap.tap L.code).length)

/-- **The table of the driver, read off the state**: `+inlined` of a bell is its entry of `inl.cache` when it has
one (Hoon 3639), else the model of the arm.  (Under `InlInv`, `InlCache.lean`, the two are one: `tabX_eq`.) -/
def tabX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) : Drv.Tab :=
  { tabX0 fS L j sccs scc with
    inl := fun b => (Treap.get inl b).or ((tabX0 fS L j sccs scc).inl b) }

/-- The callees that the walk of `+inlined` goes into (`inlined-loop(b c)`, Hoon 3670): the direct calls that pass
`inlTry`. -/
def inlKids (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Nomm → List Bell
  | Nomm.cons p q => inlKids T S p ++ inlKids T S q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q info => inlKids T S p ++ inlKids T S q ++
      (match info with
       | some (c, k, _) => if inlTry T S q c k then [c] else []
       | Option.none => [])
  | Nomm.n3 p => inlKids T S p
  | Nomm.n4 p => inlKids T S p
  | Nomm.n5 p q => inlKids T S p ++ inlKids T S q
  | Nomm.n6 p q r => inlKids T S p ++ inlKids T S q ++ inlKids T S r
  | Nomm.n7 p q => inlKids T S p ++ inlKids T S q
  | Nomm.n10 _ v q => inlKids T S v ++ inlKids T S q
  | Nomm.n11s _ q _ => inlKids T S q
  | Nomm.n11d _ h q _ => inlKids T S h ++ inlKids T S q
  | Nomm.n12 p q => inlKids T S p ++ inlKids T S q
  | Nomm.mean p _ q _ _ => inlKids T S p ++ inlKids T S q

/-- The entry of `inl.cache` of one bell: the nomm the table gives it. -/
def inlPut (T : Drv.Tab) (acc : M Bell Nomm) (x : Bell) : M Bell Nomm :=
  match T.inl x with
  | some v => Treap.put acc x v
  | Option.none => acc

/-- **`+inlined` entered at `b`, on `inl.cache`** (Hoon 3639 to 3670), `n` deep.  At a bell that has an entry nothing
is written (3419: `?^ n=(~(get by inl.cache) b) [u.n cache]`).  Else the callees that the walk goes into are entered,
in the order of the walk, each on the cache the one before left (3450: `inlined-loop(b c, cache cache)`), and the
entry of `b` is written last (3645).  The model follows the Hoon here: before, it wrote an entry at every bell of the
walk, also under a bell that had an entry, which the Hoon does not. -/
def inlEnter (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Nat → M Bell Nomm → Bell → M Bell Nomm
  | 0, acc, _ => acc
  | n + 1, acc, b =>
    if Treap.has acc b then acc
    else inlPut T (((T.code b).map fun nm => (inlKids T S nm).foldl (inlEnter T S n) acc).getD acc) b

/-- **`inl.cache` after the compiles of the bells `bs`** (`member` calls `+inlined` first thing, Hoon 4158): the
arm entered at each of them, one after the other, with the nomm `T` gives a bell as its entry. -/
def inlWrite (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (bs : List Bell) (inl : M Bell Nomm) :
    M Bell Nomm :=
  bs.foldl (inlEnter T S n) inl

/-- **The table of shapes the driver compiles with**, on the tables read off the state: `+rets-scc` at the SCC of
every bell of the code table, from `rets.cache` of the state (`drvRets`, `RetsDrv.lean`).  The Hoon runs
`+rets-scc` in front of the sweeps of each SCC it compiles; the model driver also compiles SCCs that the Hoon does
not, so it is handed the entries of all of them at once. -/
def retsX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (rets : M Bell Rets) : Option RTbl :=
  drvRets (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) (tapKeys L.code)
    (Treap.tap rets)

/-- **The cache `unaryArmX` and `sccArmX` hand to the driver**: `nary.cache` and `sure.cache` of the state as
association lists, and the table of shapes `retsX` (`rets.cache` of the state where `retsX` does not return; the
arms do not run the driver then). -/
def cacheX (fS : SccFuel M) (L : LongB M) (j : JX M R) (scc : M Bell Unit) (c : PokeM.Cache M TM (CRX M)) :
    Drv.Cache :=
  ⟨Treap.tap c.nary, Treap.tap c.rest.sure,
    (retsX fS L j c.sccs scc c.rest.inl c.rest.rets).getD (Treap.tap c.rest.rets)⟩

@[simp] theorem cacheX_nary (fS : SccFuel M) (L : LongB M) (j : JX M R) (scc : M Bell Unit)
    (c : PokeM.Cache M TM (CRX M)) : (cacheX fS L j scc c).nary = Treap.tap c.nary := rfl

@[simp] theorem cacheX_sure (fS : SccFuel M) (L : LongB M) (j : JX M R) (scc : M Bell Unit)
    (c : PokeM.Cache M TM (CRX M)) : (cacheX fS L j scc c).sure = Treap.tap c.rest.sure := rfl

theorem cacheX_rets {fS : SccFuel M} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} {rt : RTbl} (h : retsX fS L j c.sccs scc c.rest.inl c.rest.rets = some rt) :
    (cacheX fS L j scc c).rets = rt := by
  unfold cacheX
  rw [h]
  rfl

/-- **`rets.cache` behind the compiles of the bells `new`**: `+rets-scc` at their SCCs, from `rets.cache` of the
state.  (`+compile-scc-in` runs `+rets-scc` at an SCC exactly when it compiles it, Hoon 4120.) -/
def retsBack (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (new : List Bell) (rets : M Bell Rets) : Option RTbl :=
  retsTab (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1)
    (allSccs (ordX fS L j sccs scc) new) (Treap.tap rets)

/-- The bells that `+rets-scc` wrote: the keys of the table it leaves that `rets.cache` did not have.  `+rets-scc`
calls `+inlined` at each of them (Hoon 3999). -/
def newKeys (rs : RTbl) (rets : M Bell Rets) : List Bell :=
  (rs.map Prod.fst).filter fun b => !(Treap.has rets b)

/-- **The driver at the fuel `n` of its sweeps**: `+compile-unary` of `func`, with of the plan only the SCCs that a
compile asked the need of (`demandRun`, `Demand.lean`: the compile on demand of `+callee-compiled`, Hoon 5403). -/
def unaryRunX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (func : Bell) (c : Drv.Cache) (n : Nat) : Option (Straight TM × Drv.Cache × List Drv.Ev) :=
  demandRun (tabX fS L j sccs scc inl) n
    (planU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func)
    (asksU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) func ++
      asksOf (tabX fS L j sccs scc inl) (ordX fS L j sccs scc func))
    (tapKeys scc) (ordX fS L j sccs scc func).2 func c

/-- The fuel of the sweeps of the driver, as a function of what `+compile-unary` is called with. -/
abbrev UnaFuel (M : Type → Type → Type) (R : Type) :=
  Bell → M Bell Unit → LongB M → JX M R → PokeM.Cache M TM (CRX M) → Nat

/-- The write-back of a table of the driver into a map of the state. -/
def writeBack {α : Type} (l : Drv.Tbl α) (m : M Bell α) : M Bell α := l.foldr (fun p acc => Treap.put acc p.1 p.2) m

/-- The bells that the run compiled: those with a straight in the table the driver leaves and none in
`nary.cache` before. -/
def newBells (l : Drv.Tbl (Straight TM)) (nary : M Bell (Straight TM)) : List Bell :=
  (l.map Prod.fst).filter fun b => !(Treap.has nary b)

/-- **`+compile-unary`** (Hoon 4064) in the poke model: the straight by subject, the straights of the SCC it was
handed, the cache with what was compiled: `nary.cache`, `sure.cache`, `rets.cache` with the entries `+rets-scc`
wrote at the SCCs compiled (`retsBack`), and `inl.cache` with the bells `+inlined` was entered at: from the members
compiled and from the bells `+rets-scc` wrote.  The driver runs on the table of shapes `retsX`. -/
def unaryArmX (fS : SccFuel M) (fU : UnaFuel M R) :
    Bell → M Bell Unit → LongB M → JX M R → H → PokeM.Cache M TM (CRX M) →
      Option ((Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)) :=
  fun func scc L j _ c =>
    (retsX fS L j c.sccs scc c.rest.inl c.rest.rets).bind fun _ =>
    (unaryRunX fS L j c.sccs scc c.rest.inl func (cacheX fS L j scc c) (fU func scc L j c)).bind fun u =>
    (retsBack fS L j c.sccs scc c.rest.inl (newBells u.2.1.nary c.nary) c.rest.rets).map fun rs =>
      ((u.1, (tapKeys scc).foldl (fun acc b => match Drv.get u.2.1.nary b with
          | some s => Treap.put acc b s
          | none => acc) Treap.empty),
        { c with
          nary := writeBack u.2.1.nary c.nary
          rest :=
            { sure := writeBack u.2.1.sure c.rest.sure
              inl := inlWrite (tabX fS L j c.sccs scc c.rest.inl) (ordX fS L j c.sccs scc)
                ((Treap.tap L.code).length + 1) (newBells u.2.1.nary c.nary ++ newKeys rs c.rest.rets) c.rest.inl
              rets := writeBack rs c.rest.rets } })

/-- **`unaryArmX` taken apart**: the table of shapes, the run of the driver on it, `rets.cache` behind it. -/
theorem unaryArmX_some {fS : SccFuel M} {fU : UnaFuel M R} {func : Bell} {scc : M Bell Unit} {L : LongB M}
    {j : JX M R} {h : H} {c : PokeM.Cache M TM (CRX M)}
    {v : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)} :
    unaryArmX fS fU func scc L j h c = some v ↔
      ∃ rt u rs, retsX fS L j c.sccs scc c.rest.inl c.rest.rets = some rt ∧
        unaryRunX fS L j c.sccs scc c.rest.inl func (cacheX fS L j scc c) (fU func scc L j c) = some u ∧
        retsBack fS L j c.sccs scc c.rest.inl (newBells u.2.1.nary c.nary) c.rest.rets = some rs ∧
        v = ((u.1, (tapKeys scc).foldl (fun acc b => match Drv.get u.2.1.nary b with
              | some s => Treap.put acc b s
              | none => acc) Treap.empty),
            { c with
              nary := writeBack u.2.1.nary c.nary
              rest :=
                { sure := writeBack u.2.1.sure c.rest.sure
                  inl := inlWrite (tabX fS L j c.sccs scc c.rest.inl) (ordX fS L j c.sccs scc)
                    ((Treap.tap L.code).length + 1) (newBells u.2.1.nary c.nary ++ newKeys rs c.rest.rets)
                    c.rest.inl
                  rets := writeBack rs c.rest.rets } }) := by
  unfold unaryArmX
  constructor
  · intro hv
    obtain ⟨rt, hrt, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨rs, hrs, hv⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨rt, u, rs, hrt, hu, hrs, hv.symm⟩
  · rintro ⟨rt, u, rs, hrt, hu, hrs, rfl⟩
    simp only [hrt, Option.bind_some, hu, hrs, Option.map_some]

/-- **The arms of the poke model, with nothing chosen but the fuels**: the scan with its `+tarjan` and SCC loop
(`scanArmX`), `+scc-of` (`sccArmF`), `+compile-unary` (`unaryArmX`); the other arms are those of `A0`. -/
noncomputable def armsX (A0 : Arms M TM (JX M R) H (CRX M)) (env : Env R)
    (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (bf : BEnv M → Nat) (X : RegsX R)
    (fS : SccFuel M) (fU : UnaFuel M R) : Arms M TM (JX M R) H (CRX M) :=
  { A0 with
    skaPoke := scanArmX env jet fold frozen fuel bf X
    sccOf := fun b L sccs => sccArmF (fS b L sccs) b L sccs
    compileUnary := unaryArmX fS fU }

end Formalization.SkaModel.Total
