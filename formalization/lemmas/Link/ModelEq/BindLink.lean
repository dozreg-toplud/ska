import lemmas.Link.Lib.Higher

/-!
# `+bind` and the gate of `+lift` (track L2M, run six)

```hoon
++  bind                                                ::  argue
  |*  [a=(unit) b=gate]
  ?~  a  ~
  [~ u=(b u.a)]
++  lift                                                ::  lift mold (fmap)
  |*  a=gate                                            ::  flipped
  |*  b=(unit)                                          ::  curried
  (bind b a)                                            ::  bind
```

Both are wet, with one formula each in the pill.  Neither has a name in `lemmas/Pill/Arm`, so the two batteries are
named here from the pill's nouns (`bindBat`, `liftBat`, the inner gate of `+lift`), and `bind_arm_at` says that the
arm at axis 5983 of layer 2, which the gate of `+lift` pulls, builds the gate of `+bind`.

The links take THE GATE AS A VALUE WITH A LINK HYPOTHESIS, in the shape of `turnT_l2`: the gate is `[bp bs bc]`,
its own link is `hf`, over `minkR` with the scry gate and the trace quantified, asked only at the value of the unit.

* `bind_l2`: the gate of `+bind` on `[a b]`: `Option.map F`.
* `liftGate_l2`: the gate `(lift b)` (the inner gate of `+lift` with `b` at the head of its context, any noun `lo`
  for the battery of the outer gate) on a unit: `Option.map F`.  This is the gate that `+alias` hands to `+turn` at
  a `%hop` end (`(turn pole (lift rn))`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The battery of the gate of `+bind`: `[6 [5 [1 0] [0 12]] [1 0] [[1 0] [8 [0 13] [9 2 [10 [6 [0 57]] [0 2]]]]]]`. -/
def bindBat : Noun :=
  C (A 6) (C nh2ffc1890d566 (C nh2f8564d9a255 (C nh2f8564d9a255 (C (A 8) (C nh75bb38c550cd nh0a2180086881)))))

/-- The battery of the inner gate of `+lift`: `[8 [9 5983 [0 31]] [9 2 [10 [6 [0 14] [0 62]] [0 2]]]]`. -/
def liftBat : Noun := C (A 8) (C (C (A 9) (C (A 5983) (C (A 0) (A 31)))) nh6ee30b3ae641)

/-- The arm `+bind` in layer 2: it pushes the bunt of the sample and builds the gate. -/
theorem bind_arm_at :
    slot? 5983 layer2 = some (C (A 8) (C nh57cd94402687 (C (C (A 1) bindBat) nh6dc3efe67260))) := by kernel_rfl

/-- The gate of `+bind` over `nock`, on the nouns: the context `c` is not read. -/
theorem bind_gate (bp bs bc c : Noun) (o : Option Noun) (G : Noun → Noun)
    (hf : ∀ x, o = some x → nock (C bp (C x bc)) bp = some (G x)) :
    nock (C bindBat (C (C (unitNoun (fun n => n) o) (C bp (C bs bc))) c)) bindBat
      = some (unitNoun (fun n => n) (o.map G)) := by
  cases o with
  | none =>
    simp [bindBat, nh2ffc1890d566, nhbdf37b71908f, nh2f8564d9a255, nh7e3da6a580d3, nock_exec, unitNoun, eqCode]
  | some x =>
    have h := hf x rfl
    simp [bindBat, nh2ffc1890d566, nhbdf37b71908f, nh2f8564d9a255, nh7e3da6a580d3, nh75bb38c550cd,
      nh0a2180086881, nhb5006c511752, nh48b70cefcee2, nh9d5312e12a2d, nock_exec, unitNoun, eqCode, h]

/-- A unit in the model's encoders is a unit of nouns. -/
theorem unitNoun_map_id {α : Type} (f : α → Noun) (o : Option α) :
    unitNoun f o = unitNoun (fun n => n) (o.map f) := by
  cases o <;> rfl

/-- A unit whose noun is `~` is `none` (a test `?~ unit` of a script, read back on the model's side). -/
theorem unitNoun_zero {α : Type} {f : α → Noun} {o : Option α} (h : A 0 = unitNoun f o) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h

/-- **`+bind`** with a gate whose model is the total `F`: `Option.map F`. -/
theorem bind_l2 (lib : Lib) {α β : Type} (pa : α → Noun) (pb : β → Noun) (F : α → β) {o : Option α}
    {xo bp bs bc c : Noun} (ho : xo = unitNoun pa o)
    (hf : ∀ x, o = some x → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pa x) bc)) bp = some (Tone.zero (pb (F x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C bindBat (C (C xo (C bp (C bs bc))) c)) bindBat
      = some (Tone.zero (unitNoun pb (o.map F))) := by
  subst ho
  have h := bind_gate bp bs bc c (o.map pa) (fun y => (nock (C bp (C y bc)) bp).getD (A 0)) (by
    intro y hy
    cases o with
    | none => cases hy
    | some x =>
      cases hy
      rw [nock_of_minkR (hf x rfl (A 0) [])]
      rfl)
  rw [unitNoun_map_id pa o]
  have e : unitNoun pb (o.map F)
      = unitNoun (fun n => n) ((o.map pa).map fun y => (nock (C bp (C y bc)) bp).getD (A 0)) := by
    cases o with
    | none => rfl
    | some x =>
      simp only [Option.map_some, unitNoun]
      rw [nock_of_minkR (hf x rfl (A 0) [])]
      rfl
  rw [e]
  exact minkR_of_nock lib gul tr h

/-- The gate `(lift b)` over `nock`: it pulls `+bind` out of layer 2 and slams it on `[b a]`. -/
theorem lift_gate (lo bp bs bc : Noun) (o : Option Noun) (G : Noun → Noun)
    (hf : ∀ x, o = some x → nock (C bp (C x bc)) bp = some (G x)) :
    nock (C liftBat (C (unitNoun (fun n => n) o) (C lo (C (C bp (C bs bc)) layer2)))) liftBat
      = some (unitNoun (fun n => n) (o.map G)) := by
  have hb := bind_gate bp bs bc layer2 o G hf
  simp [liftBat, nh6ee30b3ae641, nh0c47e6a1c2cd, nh20692d1a7a77, nh9d5312e12a2d, nh57cd94402687,
    nh6dc3efe67260, nock_exec, bind_arm_at, hb]

/-- **The gate `(lift b)`** with a gate `b` whose model is the total `F`: `Option.map F`. -/
theorem liftGate_l2 (lib : Lib) {α β : Type} (pa : α → Noun) (pb : β → Noun) (F : α → β) {o : Option α}
    {xo lo bp bs bc : Noun} (ho : xo = unitNoun pa o)
    (hf : ∀ x, o = some x → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pa x) bc)) bp = some (Tone.zero (pb (F x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C liftBat (C xo (C lo (C (C bp (C bs bc)) layer2)))) liftBat
      = some (Tone.zero (unitNoun pb (o.map F))) := by
  subst ho
  have h := lift_gate lo bp bs bc (o.map pa) (fun y => (nock (C bp (C y bc)) bp).getD (A 0)) (by
    intro y hy
    cases o with
    | none => cases hy
    | some x =>
      cases hy
      rw [nock_of_minkR (hf x rfl (A 0) [])]
      rfl)
  rw [unitNoun_map_id pa o]
  have e : unitNoun pb (o.map F)
      = unitNoun (fun n => n) ((o.map pa).map fun y => (nock (C bp (C y bc)) bp).getD (A 0)) := by
    cases o with
    | none => rfl
    | some x =>
      simp only [Option.map_some, unitNoun]
      rw [nock_of_minkR (hf x rfl (A 0) [])]
      rfl
  rw [e]
  exact minkR_of_nock lib gul tr h

end Link
end Formalization

#print axioms Formalization.Link.bind_l2
#print axioms Formalization.Link.liftGate_l2
