import lemmas.Hoon.JabBy
import lemmas.Hoon.Canon
import lemmas.Compiler.TreapMap
import lemmas.Link.Lib.All

/-!
# `+jab:by` on the map of the compiler model (track L2M, run five)

```hoon
++  jab
  ~/  %jab
  |*  [key=_?>(?=(^ a) p.n.a) fun=$-(_?>(?=(^ a) q.n.a) _?>(?=(^ a) q.n.a))]
  ^+  a
  ?~  a  !!
  ?:  =(key p.n.a)  a(q.n (fun q.n.a))
  ?:  (gor key p.n.a)  a(l $(a l.a))
  a(r $(a r.a))
```

`lemmas/Hoon/JabBy.lean` has the gate for a `fun` that is total on every noun (`jab_gate`).  The lenses of `+alias`
(`|=(info-reg +<(has-imm `&))`) edit an axis of their sample and crash on an atom, so the link is stated for a gate
that need only work on the value at the key (`jab_gate_val`, the statement of `jab_gate_at` of
`lemmas/Compiler/CompSect.lean`, which is not on the path of the pill link).

* `jabBy_l2`: the gate on the noun of a `TreapMap mugF ν` at a key that is there: the noun of `HoonMap.put m k (g v)`.
* The arm `jab` is wet: where it is pulled its sample is bunted from the map (`?>(?=(^ a) p.n.a)`), which reads the
  root of the map's noun.  `wut_hoonMap`, `slot4_hoonMap`, `slot5_hoonMap` answer these three reads on a map that
  holds a key, without opening the map's noun.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon Compiler SkaModel

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `+jab:by` with a gate that need only work on the value `v` at the key. -/
theorem jab_gate_val {mug : Noun → Nat} (c : Noun) (hc : GorIn mug c) (B key fp fs fc : Noun)
    (g : Noun → Noun) (v : Noun) (hg : nock (C fp (C v fc)) fp = some (g v)) :
    ∀ (a out : Noun), getF mug key a = some (C (A 0) v) → jabF mug key g a = some out →
      nock (C by.jab.battery (C (C key (C fp (C fs fc))) (C B (C a c)))) by.jab.battery = some out := by
  intro a
  have hgor := gor_gate (mug := mug) c hc.2
  have hgo := hc.1
  fun_induction jabF mug key g a
  all_goals intro out hv h
  all_goals first
    | (simp at h; done)
    | skip
  all_goals simp [getF, *] at hv
  all_goals first
    | (cases h
       subst hv
       nock_open by.jab.battery
       simp [nock_exec, *]
       done)
    | (nock_open by.jab.battery
       simp_all [nock_exec])

variable {ν : Type}

/-- A key that `getF` finds is a pair of the map. -/
theorem get_of_getF {mug : Noun → Nat} {a k v : Noun} (h : IsMap mug a) (hg : getF mug k a = some (C (A 0) v)) :
    Get a k v := by
  by_cases e : ∃ w, Get a k w
  · obtain ⟨w, hw⟩ := e
    have h2 := getF_some h hw
    rw [hg] at h2
    cases h2
    exact hw
  · have h2 := getF_none h (fun w hw => e ⟨w, hw⟩)
    rw [hg] at h2
    cases h2

/-- `jabF` on the noun of a map at a key that is there is `putF` of the new value. -/
theorem jabF_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (g : ν → ν) (G : Noun → Noun)
    (h : HoonMap.get m k = some v) (hG : G (f v) = f (g v)) :
    jabF mugF (A k) G (HoonMap.toNoun f m) = some (HoonMap.toNoun f (HoonMap.put m k (g v))) := by
  have hm := isMap_hoonMap f m
  have hgf := getF_hoonMap f m k
  rw [h] at hgf
  have hget : Get (HoonMap.toNoun f m) (A k) (f v) := get_of_getF hm hgf
  obtain ⟨out, hj, ho, hc⟩ := jabF_spec (mug := mugF) (A k) G hm hget
  obtain ⟨out', hp, ho', hc'⟩ := putF_spec mugF (HoonMap.toNoun f m) (A k) (f (g v)) hm
  have e : out = out' := by
    apply isMap_ext ho ho'
    intro k' w
    rw [hc, hc', hG]
  rw [putF_hoonMap] at hp
  rw [hj, e, ← Option.some.inj hp]

/-- **`+jab:by`** on the map of the compiler model, at a key that is there, with a gate `[fp fs fc]` that maps the
noun of the value there to the noun of `g` of it. -/
theorem jabBy_l2 (lib : Lib) (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (g : ν → ν)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : nock (C fp (C (f v) fc)) fp = some (f (g v))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc))) (C by.battery (C (HoonMap.toNoun f m) layer2))))
      by.jab.battery = some (Tone.zero (HoonMap.toNoun f (HoonMap.put m k (g v)))) := by
  have hgf := getF_hoonMap f m k
  rw [h] at hgf
  exact minkR_of_nock lib gul tr
    (jab_gate_val layer2 gorIn_morIn_layer2.1 by.battery (A k) fp fs fc (fun _ => f (g v)) (f v) hg _ _ hgf
      (jabF_hoonMap f m k v g (fun _ => f (g v)) h rfl))

/-! ## The reads of the wet arm's bunt -/

/-- `p.n.a` of a map's noun (`A 0` for the empty map). -/
def mapPN (m : TreapMap mugF ν) : Noun :=
  match m.1 with
  | Compiler.Tr.node p _ _ _ => A p
  | Compiler.Tr.nil => A 0

/-- `q.n.a` of a map's noun (`A 0` for the empty map). -/
def mapQN (f : ν → Noun) (m : TreapMap mugF ν) : Noun :=
  match m.1 with
  | Compiler.Tr.node _ q _ _ => f q
  | Compiler.Tr.nil => A 0

/-- The noun of a map that holds a key is a node. -/
theorem hoonMap_node (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    ∃ l r, HoonMap.toNoun f m = C (C (mapPN m) (mapQN f m)) (C l r) := by
  have hg : m.1.get mugF k = some v := h
  have ht : HoonMap.toNoun f m = m.1.toNoun f := rfl
  unfold mapPN mapQN
  rw [ht]
  cases hm : m.1 with
  | nil => rw [hm] at hg; cases hg
  | node p q l r => exact ⟨l.toNoun f, r.toNoun f, rfl⟩

theorem wut_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    wut (HoonMap.toNoun f m) = A 0 := by
  obtain ⟨l, r, e⟩ := hoonMap_node f m k v h
  rw [e]; rfl

theorem slot4_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    slot? 4 (HoonMap.toNoun f m) = some (mapPN m) := by
  obtain ⟨l, r, e⟩ := hoonMap_node f m k v h
  rw [e]
  first | rfl | (simp only [slotLit]) | (simp [nock_exec]; done)

theorem slot5_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    slot? 5 (HoonMap.toNoun f m) = some (mapQN f m) := by
  obtain ⟨l, r, e⟩ := hoonMap_node f m k v h
  rw [e]
  first | rfl | (simp only [slotLit]) | (simp [nock_exec]; done)

/-- The reads of the wet arm's bunt as the run leaves them (`slotLit` has opened `HoonMap.toNoun` on its way). -/
theorem slot4_tr (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    slot? 4 (Compiler.Tr.toNoun f m.val) = some (mapPN m) := slot4_hoonMap f m k v h

theorem slot5_tr (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    slot? 5 (Compiler.Tr.toNoun f m.val) = some (mapQN f m) := slot5_hoonMap f m k v h

/-- **`+jab:by`** with the gate's link in the form of a run (as a script closes it). -/
theorem jabByR_l2 (lib : Lib) (f : ν → Noun) (g : ν → ν) (m : TreapMap mugF ν) (k : Nat) (v : ν)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : ν) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C (f i) fc)) fp = some (Tone.zero (f (g i)))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc))) (C by.battery (C (HoonMap.toNoun f m) layer2))))
      by.jab.battery = some (Tone.zero (HoonMap.toNoun f (HoonMap.put m k (g v)))) :=
  jabBy_l2 lib f m k v g fp fs fc gul tr h (nock_of_minkR (hg v (A 0) []))

/-- **`+jab:by`** with the gate's link stated at the value there alone (a lens that asserts something of its
sample, `?>  ?=(%hop -.fin.b)`: no statement at every value is true of it). -/
theorem jabByV_l2 (lib : Lib) (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v v' : ν)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C (f v) fc)) fp = some (Tone.zero (f v'))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc))) (C by.battery (C (HoonMap.toNoun f m) layer2))))
      by.jab.battery = some (Tone.zero (HoonMap.toNoun f (HoonMap.put m k v'))) :=
  jabBy_l2 lib f m k v (fun _ => v') fp fs fc gul tr h (nock_of_minkR (hg (A 0) []))

/-- **`+jab:by`** with a lens that may crash, as a model writes it (`F : ν → Option ν`, `none` the crash): the
model's hypothesis `F v = some v'` picks the value, the gate's link is asked where `F` returns. -/
theorem jabByP_l2 (lib : Lib) (f : ν → Noun) (F : ν → Option ν) (m : TreapMap mugF ν) (k : Nat) (v v' : ν)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v) (hf : F v = some v')
    (hg : ∀ (i i' : ν), F i = some i' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fp (C (f i) fc)) fp = some (Tone.zero (f i'))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc))) (C by.battery (C (HoonMap.toNoun f m) layer2))))
      by.jab.battery = some (Tone.zero (HoonMap.toNoun f (HoonMap.put m k v'))) :=
  jabByV_l2 lib f m k v v' fp fs fc gul tr h (hg v v' hf)

end Link
end Formalization

#print axioms Formalization.Link.jabByV_l2
#print axioms Formalization.Link.jabByP_l2
#print axioms Formalization.Link.jabBy_l2
#print axioms Formalization.Link.wut_hoonMap
#print axioms Formalization.Link.slot4_hoonMap
#print axioms Formalization.Link.slot5_hoonMap
#print axioms Formalization.Link.jabByR_l2
#print axioms Formalization.Link.slot4_tr
