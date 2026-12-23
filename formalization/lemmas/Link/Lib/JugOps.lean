import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Hoon.Ju
import lemmas.Ska.OptTopo

/-!
# Library links: the jug and jar arms (track LIB, run two)

A jug is a map of sets, a jar a map of lists: the nouns are `toNoun f m` with `f` the encoder of the value
(`Treap.setNoun` for a jug of the driver, `listNoun g` for a jar).

* `+get:ju` and `+get:ja` are ONE formula of the pill (`ju.get.battery`), on a door whose battery is free:
  `getJu_l2` (the map of the compiler model), `getJuT_l2` (a map of the driver), for any value encoder: the
  value under the key, or `~`: `((get m k).map f).getD (A 0)`.  `getJu_list` and `getJu_set` turn that into the
  encoding of the model's value with its default (`listNoun g ((get m k).getD [])`, the model's `getJa`;
  `Treap.setNoun ((get m k).getD Treap.empty)`, the model's `getJu` of `lemmas/Link/State/Jug.lean`).
* `+add:ja`: `addJa_l2` (any item encoder), `addJaT_l2`; at a jar of blocks' names the model's own functions
  of `lemmas/Ska/OptTopo.lean`: `addJaO_l2` (`Opt.addJa`), `getJaO_l2` (`Opt.getJa`).
* `+put:ju`, `+has:ju`, `+gas:ju` on a jug of the driver: `putJuT_l2`, `hasJuT_l2`, `gasJuT_l2`.  The model's
  functions `getJu`, `putJu`, `gasJu` are track ST's, in a file this directory cannot import
  (`lemmas/Link/State/Jug.lean` imports `lemmas/Total`); the right sides here are `getJuB`, `putJuB`, `gasJuB`:
  definitions with the same binders, argument order and bodies, each equal to the model's by `rfl`.

`+del:ju` (`delJuT_l2`, `delJuB`) is linked on a jug of the driver only, in the idiom of the
model's `difJu` (`(Treap.tap s).isEmpty`): its one caller in the compiler (`+alias`) has a function for the jug
in the model, no noun, and gets a typed twin on the model side.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

theorem juIn_layer2 : JuIn mugF layer2 :=
  ⟨by.arm_at, in.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

theorem unUnit_unit {ν : Type} (f : ν → Noun) (o : Option ν) : unUnit (unitNoun f o) = (o.map f).getD (A 0) := by
  cases o <;> rfl

/-- `+get:ju` / `+get:ja` at the noun: any door battery `B`. -/
theorem juGet_n2 (lib : Lib) {ν : Type} (f : ν → Noun) {B kn a : Noun} {o : Option ν}
    (h : getF mugF kn a = some (unitNoun f o)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C kn (C B (C a layer2)))) ju.get.battery
      = some (Tone.zero ((o.map f).getD (A 0))) := by
  rw [← unUnit_unit]
  exact minkR_of_nock lib gul tr (ju_get_gate layer2 juIn_layer2 B kn a _ h)

/-- The value of a jar under a key, with the model's default. -/
theorem getJu_list {α : Type} (g : α → Noun) (o : Option (List α)) :
    (o.map (listNoun g)).getD (A 0) = listNoun g (o.getD []) := by
  cases o <;> rfl

/-! ## The bodies of the model's jug functions

The model's `getJu`, `putJu`, `gasJu` are in `lemmas/Link/State/Jug.lean`, which this directory cannot import.
The definitions below have their binders, their argument order and their bodies, so that each is equal to the
model's by `rfl` (`getJuB` to `getJu`, `putJuB` to `putJu`, `gasJuB` to `gasJu`).  `delJuB` has no twin there. -/

section Generic

variable {M : Type → Type → Type} [Treap M] {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν]

/-- `+get:ju`: the set under a key, `~` where there is none. -/
def getJuB (a : M κ (M ν Unit)) (k : κ) : M ν Unit := (Treap.get a k).getD Treap.empty

/-- `+put:ju`. -/
def putJuB (a : M κ (M ν Unit)) (k : κ) (v : ν) : M κ (M ν Unit) := Treap.put a k (Treap.put (getJuB a k) v ())

/-- `+gas:ju`. -/
def gasJuB (a : M κ (M ν Unit)) (l : List (κ × ν)) : M κ (M ν Unit) := l.foldl (fun a p => putJuB a p.1 p.2) a

/-- `+del:ju`: the member deleted from the set under the key, and the key deleted when no member is left. -/
def delJuB (a : M κ (M ν Unit)) (k : κ) (v : ν) : M κ (M ν Unit) :=
  let s := Treap.del (getJuB a k) v
  if (Treap.tap s).isEmpty then Treap.del a k else Treap.put a k s

end Generic

/-! ## The map of the compiler model -/

/-- **`+get:ju` / `+get:ja`** on the map of the compiler model. -/
theorem getJu_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (B gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C (A k) (C B (C (HoonMap.toNoun f m) layer2)))) ju.get.battery
      = some (Tone.zero (((HoonMap.get m k).map f).getD (A 0))) :=
  juGet_n2 lib f (getF_hoonMap f m k) gul tr

/-- **`+add:ja`** on a jar of the compiler model: the item in front of the list under the key. -/
theorem addJa_l2 (lib : Lib) {α : Type} (g : α → Noun) (m : TreapMap mugF (List α)) (k : Nat) (v : α)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ja.add.battery (C (C (A k) (g v)) (C ja.battery
      (C (HoonMap.toNoun (listNoun g) m) layer2)))) ja.add.battery
      = some (Tone.zero (HoonMap.toNoun (listNoun g) (HoonMap.put m k (v :: (HoonMap.get m k).getD [])))) := by
  have hj : jaAddF mugF (A k) (g v) (HoonMap.toNoun (listNoun g) m)
      = some (HoonMap.toNoun (listNoun g) (HoonMap.put m k (v :: (HoonMap.get m k).getD []))) := by
    unfold jaAddF juGetF
    rw [getF_hoonMap]
    have e : C (g v) (unUnit (unitNoun (listNoun g) (HoonMap.get m k)))
        = listNoun g (v :: (HoonMap.get m k).getD []) := by
      cases HoonMap.get m k <;> rfl
    simp only [Option.map_some, Option.bind_some, e]
    exact putF_hoonMap (listNoun g) m k _
  exact minkR_of_nock lib gul tr (ja_add_gate layer2 juIn_layer2 _ _ _ _ hj)

/-- **`+add:ja`** on a jar of blocks' names: the model's `Opt.addJa`. -/
theorem addJaO_l2 (lib : Lib) (m : TreapMap mugF (List Nat)) (k o : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ja.add.battery (C (C (A k) (A o)) (C ja.battery
      (C (HoonMap.toNoun (listNoun A) m) layer2)))) ja.add.battery
      = some (Tone.zero (HoonMap.toNoun (listNoun A) (Opt.addJa m k o))) :=
  addJa_l2 lib A m k o gul tr

/-- **`+get:ja`** on a jar of blocks' names: the model's `Opt.getJa`. -/
theorem getJaO_l2 (lib : Lib) (m : TreapMap mugF (List Nat)) (k : Nat) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C (A k) (C B (C (HoonMap.toNoun (listNoun A) m) layer2))))
      ju.get.battery = some (Tone.zero (listNoun A (Opt.getJa m k))) := by
  rw [getJu_l2, getJu_list]
  rfl

/-! ## A map of the driver -/

section driver

variable {κ : Type} [DecidableEq κ] [TKey κ]

/-- **`+get:ju` / `+get:ja`** on a map of the driver. -/
theorem getJuT_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap κ ν) (k : κ) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C (TKey.enc k) (C B (C (Treap.toNoun f m) layer2)))) ju.get.battery
      = some (Tone.zero (((Treap.get m k).map f).getD (A 0))) :=
  juGet_n2 lib f (FinMap.getF_toNoun f m k) gul tr

/-- **`+add:ja`** on a jar of the driver. -/
theorem addJaT_l2 (lib : Lib) {α : Type} (g : α → Noun) (m : FinMap κ (List α)) (k : κ) (v : α)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ja.add.battery (C (C (TKey.enc k) (g v)) (C ja.battery
      (C (Treap.toNoun (listNoun g) m) layer2)))) ja.add.battery
      = some (Tone.zero (Treap.toNoun (listNoun g) (Treap.put m k (v :: (Treap.get m k).getD [])))) := by
  have hj : jaAddF mugF (TKey.enc k) (g v) (FinMap.toNoun (listNoun g) m)
      = some (FinMap.toNoun (listNoun g) (FinMap.put m k (v :: (FinMap.get m k).getD []))) := by
    unfold jaAddF juGetF
    rw [FinMap.getF_toNoun]
    have e : C (g v) (unUnit (unitNoun (listNoun g) (FinMap.get m k)))
        = listNoun g (v :: (FinMap.get m k).getD []) := by
      cases FinMap.get m k <;> rfl
    simp only [Option.map_some, Option.bind_some, e]
    exact FinMap.putF_toNoun (listNoun g) m k _
  exact minkR_of_nock lib gul tr (ja_add_gate layer2 juIn_layer2 _ _ _ _ hj)

variable {ν : Type} [DecidableEq ν] [TKey ν]

/-- The noun of a jug of the driver: a map of sets. -/
noncomputable abbrev jugN (a : FinMap κ (FinMap ν Unit)) : Noun :=
  Treap.toNoun (fun s : FinMap ν Unit => Treap.setNoun s) a

omit [DecidableEq ν] in
/-- The set of a jug under a key, with the model's default. -/
theorem getJu_set (o : Option (FinMap ν Unit)) :
    (o.map fun s : FinMap ν Unit => Treap.setNoun s).getD (A 0)
      = Treap.setNoun (o.getD (Treap.empty : FinMap ν Unit)) := by
  cases o with
  | none => exact fs_empty.symm
  | some s => rfl

omit [DecidableEq ν] in
theorem juGetF_T (a : FinMap κ (FinMap ν Unit)) (k : κ) :
    juGetF mugF (TKey.enc k) (jugN a)
      = some (Treap.setNoun ((Treap.get a k).getD (Treap.empty : FinMap ν Unit))) := by
  unfold juGetF
  have hg : getF mugF (TKey.enc k) (jugN a)
      = some (unitNoun (fun s : FinMap ν Unit => Treap.setNoun s) (Treap.get a k)) :=
    FinMap.getF_toNoun _ a k
  rw [hg, Option.map_some, unUnit_unit, getJu_set]

theorem juPutF_T (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) :
    juPutF mugF (TKey.enc k) (TKey.enc v) (jugN a)
      = some (jugN (Treap.put a k (Treap.put ((Treap.get a k).getD Treap.empty) v ()))) := by
  unfold juPutF
  have hp : putInF mugF (TKey.enc v) (Treap.setNoun ((Treap.get a k).getD (Treap.empty : FinMap ν Unit)))
      = some (Treap.setNoun (Treap.put ((Treap.get a k).getD (Treap.empty : FinMap ν Unit)) v ())) :=
    FinMap.putInF_setNoun _ v
  rw [juGetF_T, Option.bind_some, hp, Option.bind_some]
  exact FinMap.putF_toNoun _ a k _

/-- **`+put:ju`** on a jug of the driver (the body of the model's `putJu`). -/
theorem putJuT_l2 (lib : Lib) (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C (TKey.enc k) (TKey.enc v)) (C ju.battery (C (jugN a) layer2))))
      ju.put.battery = some (Tone.zero (jugN (putJuB a k v))) :=
  minkR_of_nock lib gul tr (ju_put_gate layer2 juIn_layer2 _ _ _ _ (juPutF_T a k v))

/-- **`+has:ju`** on a jug of the driver. -/
theorem hasJuT_l2 (lib : Lib) (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.has.battery (C (C (TKey.enc k) (TKey.enc v)) (C ju.battery (C (jugN a) layer2))))
      ju.has.battery = some (Tone.zero (flag (Treap.has (getJuB a k) v))) := by
  show _ = some (Tone.zero (flag (Treap.has ((Treap.get a k).getD (Treap.empty : FinMap ν Unit)) v)))
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF
    (Treap.setNoun ((Treap.get a k).getD (Treap.empty : FinMap ν Unit))) (TKey.enc v) (fs_isSet _)
  have e : t = Treap.has ((Treap.get a k).getD (Treap.empty : FinMap ν Unit)) v := by
    rw [Bool.eq_iff_iff, hiff, fs_has]
    constructor
    · rintro ⟨k', h, e⟩
      rw [TKey.enc_inj _ _ e]
      exact h
    · intro h
      exact ⟨v, h, rfl⟩
  subst e
  have hj : juHasF mugF (TKey.enc k) (TKey.enc v) (jugN a)
      = some (Treap.has ((Treap.get a k).getD (Treap.empty : FinMap ν Unit)) v) := by
    unfold juHasF
    rw [juGetF_T, Option.bind_some, ht]
  have h := ju_has_gate layer2 juIn_layer2 _ _ _ _ hj
  have e : ∀ b : Bool, loob b = flag b := by intro b; cases b <;> rfl
  rw [e] at h
  exact minkR_of_nock lib gul tr h

theorem juDelF_T (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) :
    juDelF mugF (TKey.enc k) (TKey.enc v) (jugN a)
      = some (jugN (if (Treap.tap (Treap.del ((Treap.get a k).getD Treap.empty) v)).isEmpty
          then Treap.del a k else Treap.put a k (Treap.del ((Treap.get a k).getD Treap.empty) v))) := by
  unfold juDelF
  rw [juGetF_T, Option.bind_some, delInF_fs, Option.bind_some]
  by_cases h : (Treap.tap (Treap.del ((Treap.get a k).getD (Treap.empty : FinMap ν Unit)) v)).isEmpty = true
  · rw [if_pos ((fs_nil_iff _).2 h), if_pos h]
    exact FinMap.delF_toNoun _ a k
  · rw [if_neg (fun e => h ((fs_nil_iff _).1 e)), if_neg h]
    exact FinMap.putF_toNoun _ a k _

/-- **`+del:ju`** on a jug of the driver: the member deleted from the set under the key, and the key deleted
when no member is left. -/
theorem delJuT_l2 (lib : Lib) (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.del.battery (C (C (TKey.enc k) (TKey.enc v)) (C ju.battery (C (jugN a) layer2))))
      ju.del.battery = some (Tone.zero (jugN (delJuB a k v))) :=
  minkR_of_nock lib gul tr (ju_del_gate layer2 juIn_layer2 _ _ _ _ (juDelF_T a k v))

omit [DecidableEq ν] in
/-- The set under a key of a jug of the driver, as `getJuT_l2` returns it. -/
theorem getJuT_set (a : FinMap κ (FinMap ν Unit)) (k : κ) :
    ((Treap.get a k).map fun s : FinMap ν Unit => Treap.setNoun s).getD (A 0) = Treap.setNoun (getJuB a k) :=
  getJu_set _

/-- `+gas:ju` of encoded pairs onto the noun of a jug of the driver. -/
theorem juGasF_T : ∀ (L : List (κ × ν)) (a : FinMap κ (FinMap ν Unit)),
    juGasF mugF (jugN a) (L.map fun p => (TKey.enc p.1, TKey.enc p.2))
      = some (jugN (L.foldl
          (fun a p => Treap.put a p.1 (Treap.put ((Treap.get a p.1).getD Treap.empty) p.2 ())) a))
  | [], a => rfl
  | p :: rest, a => by
    simp only [List.map_cons, juGasF, juPutF_T, List.foldl_cons]
    exact juGasF_T rest _

theorem ju_gas_gate (l : List (Noun × Noun)) (a out : Noun) (h : juGasF mugF a l = some out) :
    nock (C ju.gas.battery (C (listN (l.map pairNoun)) (C ju.battery (C a layer2)))) ju.gas.battery
      = some out := by
  nock_open ju.gas.battery
  simp only [nock_exec, ju_gas_loop layer2 juIn_layer2 l a out h]

/-- **`+gas:ju`** on a jug of the driver: the pairs put in order (the body of the model's `gasJu`). -/
theorem gasJuT_l2 (lib : Lib) (a : FinMap κ (FinMap ν Unit)) (L : List (κ × ν)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.gas.battery (C (listNoun (fun p : κ × ν => C (TKey.enc p.1) (TKey.enc p.2)) L)
      (C ju.battery (C (jugN a) layer2)))) ju.gas.battery = some (Tone.zero (jugN (gasJuB a L))) := by
  have e : listNoun (fun p : κ × ν => C (TKey.enc p.1) (TKey.enc p.2)) L
      = listN ((L.map fun p => (TKey.enc p.1, TKey.enc p.2)).map pairNoun) := by
    rw [listNoun_listN, List.map_map]
    rfl
  rw [e]
  exact minkR_of_nock lib gul tr (ju_gas_gate _ _ _ (juGasF_T L a))

end driver

#print axioms getJu_l2
#print axioms addJa_l2
#print axioms addJaO_l2
#print axioms getJaO_l2
#print axioms getJuT_l2
#print axioms addJaT_l2
#print axioms putJuT_l2
#print axioms hasJuT_l2
#print axioms delJuT_l2
#print axioms gasJuT_l2

end Link
end Formalization
