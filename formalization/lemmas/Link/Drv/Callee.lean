import lemmas.Link.ModelEq.Drv
import lemmas.Link.State.Molds
import lemmas.Link.Lib.All
import lemmas.Total.PokeGlue
import lemmas.Total.DrvFinal
import lemmas.Total.ScanLoopRet

/-!
# The arms `+callee-sure`, `+callee-compiled` of the door `comp` (track DRV, run one, 2026-12-23)

Both arms read `cache.gen`.  Their model functions (`calleeSure`, `calleeCompiled` of
`lemmas/Link/ModelEq/Drv.lean`) take the cache of the driver's model, `Drv.Cache`: two association lists.  The pill
holds the cache as the noun of `comp-cache`, whose maps are treaps; the state bridge of track ST encodes it from
the cache of the poke model, `PokeM.Cache FinMap TM (CRX FinMap)` (`Frame.cacheNoun`).  A link needs the model in
the type that has the noun.  So:

* **`calleeSureX`, `calleeCompiledX`**: the TWINS on the cache of the poke model, each with ONE refinement theorem
  to the existing model at `Total.cacheOf c` (the association lists that the poke model hands to the driver),
  no side condition: `calleeSureX_eq`, `calleeCompiledX_eq`.
* **The encoder facts** a generated script names: where the parts of `comp-cache` and of `gen` stand
  (`cacheNoun_sure`, `cacheNoun_nary`, `slot_sub`), the links of `+gut:by` and `+get:by` at a key that is a bell
  (`gutByB_l2`, `getByB_l2`: track LIB's `gutByT_l2`, `getByT_l2` with the encoders written out, in the form a
  run meets them), and the product of `+callee-sure` as the run leaves it (`calleeSureX_noun`).

The Hoon (4569, 4589):

```hoon
++  callee-sure
  |=  b-callee=bell
  ^-  need-ordered
  (~(gut by sure.cache.gen) b-callee [%none ~])
++  callee-compiled
  |=  b-callee=bell
  ^-  [need-ordered _gen]
  ?^  s=(~(get by nary.cache.gen) b-callee)  [need.u.s gen]
  ..
```

`calleeCompiledX` is the arm ON A HIT (as `calleeCompiled`): `none` is a miss, where the Hoon compiles the SCC of
the callee; the link is stated where the twin returns, and the product is `[need gen]` with `gen` as it was.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck

/-- The cache of the poke model at the instance of the state bridge. -/
abbrev CacheX := PokeM.Cache FinMap TM (CRX FinMap)

/-! ## The twins -/

/-- **`+callee-sure`** (Hoon 4569) on the cache of the poke model. -/
noncomputable def calleeSureX (c : CacheX) (b : Bell) : NeedOrd := (Treap.get c.rest.sure b).getD NeedOrd.none

/-- **`+callee-compiled`** (Hoon 4589) on a hit of `nary.cache.gen`, on the cache of the poke model. -/
noncomputable def calleeCompiledX (c : CacheX) (b : Bell) : Option NeedOrd := (Treap.get c.nary b).map (·.need)

/-- **`+callee-compiled`** (Hoon 4589 to 4597) with the map `m` that `+compile-scc-in` returns at a miss: on a hit
the need of the stored straight, on a miss the need of the callee's straight in `m` (4597 reads `m`, not the
cache). -/
noncomputable def calleeCompiledM (c : CacheX) (m : FinMap Bell (Straight TM)) (b : Bell) : Option NeedOrd :=
  match Treap.get c.nary b with
  | some s => some s.need
  | none => (Treap.get m b).map (·.need)

/-- **`+scc-of`** (Hoon 3264) ON A HIT of `sccs` (3268): the stored set, `sccs` as it was.  `none` is a miss
(where the Hoon runs `+tarjan`); the compile on demand calls `+scc-of` only at bells that the scan of the root
reached, where it is a hit (`sccOf_demand`, `lemmas/Total/DemBridge.lean`). -/
noncomputable def sccOfHitX (sccs : FinMap Bell (FinMap Bell Unit)) (b : Bell) : Option (FinMap Bell Unit) :=
  Treap.get sccs b

/-- **The `∃` text of a callee of the final-cache form whose end cache is `cT`**, as a definition: the `simp at *`
of a generated script does not open it, and `l2_kont` unfolds it (as it does `ArmGrow`). -/
def KontAt (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (c cT : CacheX) (run : CacheX → Prop) :
    Prop :=
  ∃ (c' : CacheX) (asks : List Bell), R c asks c' ∧ P c' ∧ c' = cT ∧ run c'

/-- **The twin is the model**: `+callee-sure` on the lists that the poke model hands to the driver. -/
theorem calleeSureX_eq (c : CacheX) (b : Bell) : calleeSureX c b = calleeSure (cacheOf c) b := by
  unfold calleeSureX calleeSure cacheOf
  rw [get_tap]

/-- **The twin is the model**: `+callee-compiled` on the lists that the poke model hands to the driver. -/
theorem calleeCompiledX_eq (c : CacheX) (b : Bell) : calleeCompiledX c b = calleeCompiled (cacheOf c) b := by
  unfold calleeCompiledX calleeCompiled cacheOf
  rw [get_tap]

/-! ## The encoder facts -/

/-- A part of a part: from `slot? a x = some y` and `slot? b y = some z`, the read of `x` at the joined axis (the
paths by evaluation). -/
theorem slot_sub {x y z : Noun} {a b m : Nat} {p q : List Bool} (hy : slot? a x = some y)
    (hp : axisPath a = some p) (hq : axisPath b = some q) (hm : axisPath m = some (p ++ q))
    (hz : slot? b y = some z) : slot? m x = some z :=
  (slot_part hy hp hq hm).symm.trans hz

/-- `nary.cache`: the head of `comp-cache`. -/
theorem cacheNoun_nary (c : CacheX) : slot? 2 (Frame.cacheNoun c) = some (FinMap.toNoun Straight.toNoun c.nary) := by
  simp [Frame.cacheNoun, nock_exec]

/-- `sure.cache`: the last part of `comp-cache`. -/
theorem cacheNoun_sure (c : CacheX) : slot? 31 (Frame.cacheNoun c) = some (FinMap.toNoun NeedOrd.toNoun c.rest.sure) := by
  simp [Frame.cacheNoun, nock_exec]

/-- **`+gut:by`** on a map of the driver whose keys are bells, with any noun as the default. -/
theorem gutByB_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) (k : Bell) (d gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gut.battery (C (C k.toNoun d) (C by.battery (C (FinMap.toNoun f m) layer2))))
      by.gut.battery = some (Tone.zero (((Treap.get m k).map f).getD d)) :=
  gutByT_l2 lib f m k d gul tr

/-- **`+get:by`** on a map of the driver whose keys are bells. -/
theorem getByB_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) (k : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C k.toNoun (C by.battery (C (FinMap.toNoun f m) layer2))))
      by.get.battery = some (Tone.zero (unitNoun f (Treap.get m k))) :=
  getByT_l2 lib f m k gul tr

/-- **`+got:by`** on a map of the driver whose keys are bells, at a key that is there. -/
theorem gotByB_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) (k : Bell) (v : ν) (gul : Noun)
    (tr : Trace) (h : Treap.get m k = some v) :
    minkR lib gul tr (C by.got.battery (C k.toNoun (C by.battery (C (FinMap.toNoun f m) layer2))))
      by.got.battery = some (Tone.zero (f v)) :=
  gotByT_l2 lib f m k v gul tr h

/-- The product of `+callee-sure` as the run leaves it: `+gut:by` at the default `[%none ~]`. -/
theorem calleeSureX_noun (c : CacheX) (b : Bell) :
    (calleeSureX c b).toNoun = ((Treap.get c.rest.sure b).map NeedOrd.toNoun).getD (C (A 1701736302) (A 0)) := by
  unfold calleeSureX
  cases Treap.get c.rest.sure b <;> rfl

/-! ## `+callee-need` (Hoon 4574) on the typed tables, at a cache without a miss -/

/-- **`+callee-need` with no hot jet** (the top issues no `%jets` poke: `jets-hot` is `~`, so the `biff` of Hoon
4578 is `~`): a member of the SCC reads `map-local`, then `top`, then `[%none ~]`; another bell is
`+callee-compiled` (here: on a hit). -/
noncomputable def calleeNeedX (scc : FinMap Bell Unit) (ml : FinMap Bell (Straight TM)) (top : FinMap Bell NeedOrd)
    (c : CacheX) (b : Bell) : Option NeedOrd :=
  if Treap.has scc b = true then some (((Treap.get ml b).map (·.need)).getD ((Treap.get top b).getD NeedOrd.none))
  else calleeCompiledX c b

/-- **The twin is `Drv.needOf`** on the lists of the driver's model, for a table with no hot jet. -/
theorem calleeNeedX_eq (T : Drv.Tab) (hh : ∀ b, T.hot b = Option.none) (scc : FinMap Bell Unit)
    (ml : FinMap Bell (Straight TM)) (top : FinMap Bell NeedOrd) (c : CacheX) (b : Bell) :
    calleeNeedX scc ml top c b =
      Drv.needOf T (tapKeys scc) ((Treap.tap ml).map fun e => (e.1, e.2.need)) (Treap.tap top) (cacheOf c) b := by
  have hm : b ∈ tapKeys scc ↔ Treap.has scc b = true := by rw [mem_tapKeys, ← Treap.has_iff]
  unfold calleeNeedX Drv.needOf
  rw [hh b]
  by_cases h : Treap.has scc b = true
  · simp only [if_pos h, if_pos (hm.mpr h), get_map, get_tap]
  · simp only [if_neg h, if_neg (fun h' => h (hm.mp h')), calleeCompiledX_eq]
    rfl

end Link
end Formalization

#print axioms Formalization.Link.calleeSureX_eq
#print axioms Formalization.Link.calleeCompiledX_eq
#print axioms Formalization.Link.gutByB_l2
#print axioms Formalization.Link.getByB_l2
#print axioms Formalization.Link.calleeSureX_noun
#print axioms Formalization.Link.calleeNeedX_eq
