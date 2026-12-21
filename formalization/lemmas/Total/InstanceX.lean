import lemmas.Total.Instance
import lemmas.Total.ScanLoop
import lemmas.Total.Demand

/-!
# The instance that is the Hoon's function (track TOT, run sixteen, task 1): the definitions

`armsOf` (`Instance.lean`, run fifteen) is a true instance of the poke model, and it is not the Hoon's poke: its
SCCs are a classical function of the table (`sccF`), its flags a function of the table (`flagOf`), its ranks and
fuels chosen classically, and the readers of the state (`coleOf`, `sureOf`, `setSure`) parameters.

`armsX` is a second instance in which NOTHING IS CHOSEN CLASSICALLY BUT FUEL.  Every definition of this file is
computable; the fuels are parameters (`fuel`, `bf` of the scan, `fS` of `+scc-of`, `fU` of the sweeps of the driver).

* The state is concrete: the rest of `long-ska` is `JX` (`ScanLoop.lean`: registrations, `call.cole`, the flags of
  the code table), the rest of the cache is `sure.cache`, a map from a bell to a need.
* **`sccArmF`**: `+scc-of` (Hoon 3265 to 3288): a hit of `sccs.cache`, else `scoMiss` (the noun model of the miss,
  `lemmas/Ska/TarjanSccOf.lean`) on the nouns of `calls.long-ska` and `sccs.cache`, at a fuel that is a parameter.
  The nouns it gives are read back against the bells of the state (`decSetC`, `decJugC`); `SccOfSpec.lean` shows
  that the set is the class of the bell and what `sccs.cache` gains.
* **`unaryArmX`**: `+compile-unary` (Hoon 3416).  It TAKES THE SCC IT IS HANDED: the members of the SCC of `func`
  are `~(tap in scc)` of its argument (`tapKeys scc`).  The SCC of another bell (a callee compiled on demand, Hoon
  4594; a candidate of `+inlined`, Hoon 3361) is what `+scc-of` gives on `sccs.cache` (`sccRead`).  The flags are
  READ FROM THE STATE (`JX.flags`, where the SCC loop of the scan wrote them), `call.cole` from `JX.cole`,
  `nary.cache` and `sure.cache` from the cache, and written back, of the plan only what was asked (`unaryRunX`).
  The depth of `+inlined` and of the plan is the number of bells of the code table (a bound of the rank `rkOf`).
* **`armsX`**: the scan `scanArmX` (`skaPokeB`, then `+tarjan` and the SCC loop), `+scc-of` = `sccArmF`,
  `+compile-unary` = `unaryArmX`; the other arms are those of `A0`.

WHAT THE INSTANCE STILL DOES NOT FOLLOW IN THE HOON:

1. The compile on demand (`+callee-compiled`, Hoon 4590) is not run in place: the SCCs of the list `planU` are
   compiled callees first, and the cache keeps of them those that a compile ASKED the need of (`demandRun`,
   `Demand.lean`, run seventeen; a pure call whose product is not used is dropped before the ask, Hoon 3985).  The
   cache is the Hoon's (executed, both orders of the tie programs); that the two are one function is not proved.
2. `inl.cache` is not in the state: `+inlined` is computed again where the Hoon reads its cache.
3. `+scc-of` for a bell other than `func` does not write `sccs.cache` (the Hoon threads it; on a hit they agree).
4. `jets-hot` is read as empty (`scanTab`: no hot jet), and `+ska-cole-update` (Hoon 1935) is not modelled: `cole`
   is not written by the scan.
5. `+optimize`, the jetted root, `%jets`, `%fast` are the arms of `A0`.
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

/-- **`+scc-of`** (Hoon 3265 to 3288) at the fuel `n` of the trap that builds `sub`.  A hit of `sccs` is handed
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

/-- The flag `pure` of a bell, read from the state. -/
def flagX (j : JX M R) (b : Bell) : Option Bool := (Treap.get j.flags b).map (·.1)

/-- The table of the driver before `+inlined`: the code and `calls` of `long-ska`, the flags and the rings of the
state, no hot jet. -/
def tab0X (L : LongB M) (j : JX M R) : Drv.Tab := scanTab L (flagX j) (fun b => Treap.get j.cole b)

/-- The SCC of a bell with the DFS postorder of its members (`order`, Hoon 3676). -/
def ordX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) :
    Bell → List Bell × List Bell :=
  sccOrd (tab0X L j) (sccX fS L sccs scc)

/-- **The table of the driver, read off the state**, with the model of `+inlined` at the depth "number of bells of
the code table". -/
def tabX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) : Drv.Tab :=
  withInl (tab0X L j) (ordX fS L j sccs scc) (fun _ => (Treap.tap L.code).length)

/-- The driver of run sixteen at the fuel `n` of its sweeps: the whole plan, then `+compile-unary` of `func`.  Its
cache holds every SCC of the plan (finding 17.2); `unaryRunX` is the run of the instance. -/
def unaryRunP (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (func : Bell) (c : Drv.Cache) (n : Nat) : Option (Straight TM × Drv.Cache × List Drv.Ev) :=
  (Drv.compileAll (tabX fS L j sccs scc) n
    (planU (tabX fS L j sccs scc) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c []).bind fun r =>
    Drv.compileUnary (tabX fS L j sccs scc) n (tapKeys scc) (ordX fS L j sccs scc func).2 func r.1 r.2

/-- **The driver at the fuel `n` of its sweeps**: `+compile-unary` of `func`, with of the plan only the SCCs that a
compile asked the need of (`demandRun`, `Demand.lean`: the compile on demand of `+callee-compiled`, Hoon 4590). -/
def unaryRunX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (func : Bell) (c : Drv.Cache) (n : Nat) : Option (Straight TM × Drv.Cache × List Drv.Ev) :=
  demandRun (tabX fS L j sccs scc) n
    (planU (tabX fS L j sccs scc) (ordX fS L j sccs scc) (Treap.tap L.code).length func)
    (asksU (tabX fS L j sccs scc) (ordX fS L j sccs scc) func ++
      asksOf (tabX fS L j sccs scc) (ordX fS L j sccs scc func))
    (tapKeys scc) (ordX fS L j sccs scc func).2 func c

/-- The fuel of the sweeps of the driver, as a function of what `+compile-unary` is called with. -/
abbrev UnaFuel (M : Type → Type → Type) (R : Type) :=
  Bell → M Bell Unit → LongB M → JX M R → PokeM.Cache M TM (M Bell NeedOrd) → Nat

/-- The write-back of a table of the driver into a map of the state. -/
def writeBack {α : Type} (l : Drv.Tbl α) (m : M Bell α) : M Bell α := l.foldr (fun p acc => Treap.put acc p.1 p.2) m

/-- **`+compile-unary`** (Hoon 3416) in the poke model: the straight by subject, the straights of the SCC it was
handed, the cache with what was compiled. -/
def unaryArmX (fS : SccFuel M) (fU : UnaFuel M R) :
    Bell → M Bell Unit → LongB M → JX M R → H → PokeM.Cache M TM (M Bell NeedOrd) →
      Option ((Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (M Bell NeedOrd)) :=
  fun func scc L j _ c =>
    (unaryRunX fS L j c.sccs scc func ⟨Treap.tap c.nary, Treap.tap c.rest⟩ (fU func scc L j c)).map fun u =>
      ((u.1, (tapKeys scc).foldl (fun acc b => match Drv.get u.2.1.nary b with
          | some s => Treap.put acc b s
          | none => acc) Treap.empty),
        { c with nary := writeBack u.2.1.nary c.nary, rest := writeBack u.2.1.sure c.rest })

/-- **The arms of the poke model, with nothing chosen but the fuels**: the scan with its `+tarjan` and SCC loop
(`scanArmX`), `+scc-of` (`sccArmF`), `+compile-unary` (`unaryArmX`); the other arms are those of `A0`. -/
def armsX (A0 : Arms M TM (JX M R) H (M Bell NeedOrd)) (env : Env R)
    (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (bf : BEnv M → Nat) (newOf : R → Noun)
    (fS : SccFuel M) (fU : UnaFuel M R) : Arms M TM (JX M R) H (M Bell NeedOrd) :=
  { A0 with
    skaPoke := scanArmX env jet fold frozen fuel bf newOf
    sccOf := fun b L sccs => sccArmF (fS b L sccs) b L sccs
    compileUnary := unaryArmX fS fU }

end Formalization.SkaModel.Total
