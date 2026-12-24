import lemmas.Link.ModelEq.AliasBlockLink
import lemmas.Link.Lib.RunBy
import lemmas.Total.OptKeysT

/-!
# The gate of `+alias` (the bell `s5/alias/$`): the jug of `rev`, the first state of the walk (track L2M, run six)

```hoon
=.  rev.gen  (~(run by rev) (bake silt (list @uwoo)))
|^  ^-  [? (map @uwoo blob)]
```

* `runByMT_l2`: `+run:by` FROM the map of the compiler model TO a map of the driver (the keys are atoms on both
  sides): the proof of `runBy_l2` on the side of the argument, of `runByT_l2` on the side of the product.
* `bakeBat`, `bake_silt_gate`: the gate `(bake silt (list @uwoo))` (`|=(arg=a (f arg))` with `f` the gate of `+silt`
  at slot 60) on a list of atoms: the set of the list.
* `bakeOut`, `bakeGate_l2`: the outer gate of `+bake`, the mold a value with its own run as a hypothesis.
* `listMoldBat`, `listMold_bunt`: the mold `(list a)` on `~`.
* `get_revJugT`, `revRun_l2`: the product of the `+run:by` is the noun of the twin's `revJugT rev`, at the keys of
  the driver (`Total.optMapKeys`, the order of `+rep:by`).
* `aliasL`: THE MODEL OF THE GATE, the walk `aliasWalkL` from the twin's first state `aliasInitT rev`;
  `agenN_init`: the noun of that state is the bunt of `gen` with the jug at `rev`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- **`+run:by`** from the map of the compiler model to a map of the driver with atoms as keys: any map with the
values mapped. -/
theorem runByMT_l2 (lib : Lib) {ν μ : Type} (f : ν → Noun) (g : μ → Noun) (F : ν → μ)
    {m : TreapMap mugF ν} {u : FinMap Nat μ} {mn bp bs bc : Noun} (hm : mn = HoonMap.toNoun f m)
    (hu : ∀ k, Treap.get u k = (HoonMap.get m k).map F)
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.run.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.run.battery
      = some (Tone.zero (Treap.toNoun g u)) := by
  subst hm
  have gm := Tr.Get_toNoun_iff f m.1 (m.2 f)
  have hu' : ∀ k, u.1 k = (m.1.get mugF k).map F := hu
  have hf' : ∀ k v, m.1.get mugF k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))) := hf
  have hG : ∀ k v, m.1.get mugF k = some v → (nock (C bp (C (f v) bc)) bp).getD (A 0) = g (F v) := by
    intro k v hk
    rw [nock_of_minkR (hf' k v hk (A 0) [])]
    rfl
  obtain ⟨out, he, ho, hs⟩ := runBy_n2 lib bs (fun x => (nock (C bp (C x bc)) bp).getD (A 0))
    (isMap_hoonMap f m) (fun kn vn hk gul tr => by
      obtain ⟨k, v, rfl, hk', rfl⟩ := (gm _ _).1 hk
      show _ = some (Tone.zero ((nock (C bp (C (f v) bc)) bp).getD (A 0)))
      rw [hG k v hk']
      exact hf' k v hk' gul tr)
  have e : out = FinMap.toNoun g u := by
    apply isMap_ext ho (FinMap.isMap_toNoun g u)
    intro kn wn
    rw [hs kn wn, FinMap.get_toNoun g u]
    constructor
    · rintro ⟨vn, hv, rfl⟩
      obtain ⟨k, v, rfl, hk, rfl⟩ := (gm _ _).1 hv
      exact ⟨k, F v, by rw [hu', hk]; rfl, rfl, hG k v hk⟩
    · rintro ⟨k, w, hk, rfl, rfl⟩
      rw [hu'] at hk
      cases em : m.1.get mugF k with
      | none => rw [em] at hk; cases hk
      | some v =>
        rw [em] at hk
        cases hk
        exact ⟨f v, (gm _ _).2 ⟨k, v, rfl, em, rfl⟩, (hG k v em).symm⟩
  subst e
  exact minkR_of_nock lib gul tr he

/-- The battery of the gate that `+bake` builds, `|=(arg=a (f arg))`: `[8 [0 60] [9 2 [10 [6 [0 14]] [0 2]]]]`. -/
def bakeBat : Noun := C (A 8) (C (C (A 0) (A 60)) comp.hc5808a113229)

/-- The gate `(bake silt a)` on a list of atoms: the set of the list.  The gate of `+silt` stands at slot 60, in
the sample of the outer gate of `+bake`; its sample `fs`, the mold `a`, the outer battery `obat`, the rest of the
context `octx` and the gate's own bunt are any nouns. -/
theorem bake_silt_gate (lib : Lib) (l : List Nat) {obat fs a octx : Noun} (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C bakeBat (C (listNoun A l) (C obat (C (C (C silt.battery (C fs layer2)) a) octx)))) bakeBat
      = some (Tone.zero (Treap.setNoun (Treap.silt l : FinMap Nat Unit))) := by
  have h : nock (C silt.battery (C (listNoun A l) layer2)) silt.battery
      = some (Treap.setNoun (Treap.silt l : FinMap Nat Unit)) := nock_of_minkR (siltT_l2 lib l (A 0) [])
  apply minkR_of_nock
  simp [bakeBat, comp.hc5808a113229, comp.h3a8a0573cb23, comp.h9d5312e12a2d, comp.h0c47e6a1c2cd, nock_exec, h]

/-- The battery of the outer gate of `+bake` (`|*  [f=gate a=mold]`): it slams the mold `a` for the bunt of the inner
sample and builds the inner gate: `[8 [7 [0 13] [9 2 [0 1]]] [[1 bakeBat] [0 1]]]`. -/
def bakeOut : Noun :=
  C (A 8) (C (C (A 7) (C (C (A 0) (A 13)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 1) bakeBat) (C (A 0) (A 1))))

/-- **The outer gate of `+bake`** on `[f a]` with the mold `a = [mp ms mc]` a value whose own run (on the sample it
holds) is the hypothesis `hm`: the inner gate with the bunt `ab`. -/
theorem bakeGate_l2 (lib : Lib) {f mp ms mc c ab : Noun}
    (hm : ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C mp (C ms mc)) mp = some (Tone.zero ab))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C bakeOut (C (C f (C mp (C ms mc))) c)) bakeOut
      = some (Tone.zero (C bakeBat (C ab (C bakeOut (C (C f (C mp (C ms mc))) c))))) := by
  have h := nock_of_minkR (hm (A 0) [])
  apply minkR_of_nock
  simp [bakeOut, nock_exec, h]

/-- The battery of the gate of a mold `(list a)`: `[8 [6 [3 [0 6]] CELL [6 [5 [1 0] [0 6]] [1 0] [0 0]]] [8 [5 [0 14]
[0 2]] [0 6]]]`. -/
def listMoldBat : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C nhf238d0d84185 nh8805dadd8b8d))) comp.hbc3df32630ef)

/-- The mold `(list a)` on the sample `~` (its bunt): `~`, whatever its context. -/
theorem listMold_bunt (lib : Lib) {mc : Noun} (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C listMoldBat (C (A 0) mc)) listMoldBat = some (Tone.zero (A 0)) := by
  apply minkR_of_nock
  simp [listMoldBat, nh8805dadd8b8d, nh925913e0e4bc, nh6d0293708721, nh2f8564d9a255, nh5e9525cb11dc,
    nh03655db86a6e, nha0cd64e14da6, comp.hbc3df32630ef, comp.h990694f1997d, comp.h5e9525cb11dc,
    comp.h0c47e6a1c2cd, comp.h9d5312e12a2d, nock_exec, eqCode]

/-- The twin's jug of `rev` at a key: the set of the list there. -/
theorem get_revJugT (rev : TreapMap mugF (List Nat)) (k : Nat) :
    Treap.get (revJugT rev : FinMap Nat (FinMap Nat Unit)) k = (HoonMap.get rev k).map Treap.silt := by
  rw [revJugT_def, get_revJugFold, Treap.get_empty]
  cases hg : HoonMap.get rev k with
  | none => simp
  | some l =>
    have hk : k ∈ MapKeys.keys rev := (MapKeys.mem_keys rev k).2 (by rw [hg]; rfl)
    rw [if_pos ⟨hk, rfl⟩]

/-- **`(~(run by rev) (bake silt (list @uwoo)))`**: the noun of the twin's jug `revJugT rev`. -/
theorem revRun_l2 (lib : Lib) (rev : TreapMap mugF (List Nat)) {bs obat fs a octx : Noun} (gul : Noun) (tr : Trace) :
    minkR lib gul tr
        (C by.run.battery (C (C bakeBat (C bs (C obat (C (C (C silt.battery (C fs layer2)) a) octx))))
          (C by.battery (C (HoonMap.toNoun (listNoun A) rev) layer2)))) by.run.battery
      = some (Tone.zero (jugN (revJugT rev : FinMap Nat (FinMap Nat Unit)))) :=
  runByMT_l2 lib (listNoun A) (fun s : FinMap Nat Unit => Treap.setNoun s) Treap.silt rfl (get_revJugT rev)
    (fun _ v _ gul tr => bake_silt_gate lib v gul tr) gul tr

/-- **The model of the gate of `+alias`**: the walk from the twin's first state. -/
noncomputable def aliasL (nargs : Nat) (bl : TreapMap mugF Blob) (rev : TreapMap mugF (List Nat))
    (topo : List Nat) : Option (Bool × TreapMap mugF Blob) :=
  aliasWalkL nargs bl topo (aliasInitT rev)

/-- The bunt of `gen` with the jug at `rev.gen` is the noun of the first state (a simp rule of the gate's entry:
the walk's link asks for the state's noun as `agenN _`). -/
theorem agenN_init (rev : TreapMap mugF (List Nat)) :
    C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0)
      (C (jugN (revJugT rev : FinMap Nat (FinMap Nat Unit))) (A 1)))))))
      = agenN (aliasInitT rev) := by
  simp [agenN, aliasInitT, HoonMap.toNoun_empty, jugN_empty_imm, flagK_false]

end Link
end Formalization

#print axioms Formalization.Link.listMold_bunt
#print axioms Formalization.Link.bakeGate_l2
#print axioms Formalization.Link.revRun_l2
#print axioms Formalization.Link.agenN_init
