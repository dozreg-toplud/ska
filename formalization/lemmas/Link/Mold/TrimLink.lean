import lemmas.Link.Mold.TrimKey
import lemmas.Link.Mold.TrimLib

/-!
# Facts for the links of the bells of `+trim-trace-hints` (track TRM, run one)

What the entries of `tools/linkgen/spec-trm.txt` name in `extra`, `pre` and `alts`: the folds that read what a
library link returns as the encoding of the twin's value (`lemmas/Link/ModelEq/TrimT.lean`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

section driver

variable {κ : Type} [DecidableEq κ] [TKey κ] {ν : Type}

/-- The noun of the empty map of the driver. -/
theorem fm_toNoun_empty (f : ν → Noun) : Treap.toNoun f (Treap.empty : FinMap κ ν) = A 0 := by
  refine isMap_ext (FinMap.isMap_toNoun f _) IsMap.nil (fun kn vn => ?_)
  constructor
  · intro h
    obtain ⟨k, v, h1, -, -⟩ := (FinMap.get_toNoun f _ _ _).1 h
    exact absurd (show (none : Option ν) = some v from h1) (by simp)
  · intro h
    exact absurd h Get_atom

end driver

/-- `(~(gut by out) p *(map key @ud))` as the link of `+gut:by` returns it is the twin's `preOneT`, opened. -/
theorem preOne_fold (out : KOut) (p : Nat) :
    ((HoonMap.get out p).map (Treap.toNoun (M := FinMap) A)).getD (A 0)
      = Treap.toNoun (M := FinMap) A ((HoonMap.get out p).getD Treap.empty) := by
  rw [← fm_toNoun_empty (κ := Opt.TKey) (ν := Nat) A]
  exact gut_enc _ _ _

/-! ## The library's links at the encoder of `key` written out (`tkeyNoun`, not `TKey.enc`) -/

theorem putInK_l2 (lib : Lib) (s : KSet) (k : Opt.TKey) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.put.battery (C (tkeyNoun k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.put.battery = some (Tone.zero (Treap.setNoun (Treap.ins s k))) := putInT_l2 lib s k gul tr

theorem hasInK_l2 (lib : Lib) (s : KSet) (k : Opt.TKey) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.has.battery (C (tkeyNoun k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.has.battery = some (Tone.zero (flag (Treap.has s k))) := hasInT_l2 lib s k gul tr

/-- `(~(gut by m) k 0)` is the count of the twin. -/
theorem gutByK_l2 (lib : Lib) (m : KCnt) (k : Opt.TKey) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gut.battery (C (C (tkeyNoun k) (A 0))
        (C by.battery (C (Treap.toNoun (M := FinMap) A m) layer2)))) by.gut.battery
      = some (Tone.zero (A (kcntAt m k))) := by
  have h := gutByT_l2 lib A m k (A 0) gul tr
  rw [gut_enc A _ 0] at h
  exact h

theorem putByK_l2 (lib : Lib) (m : KCnt) (k : Opt.TKey) (v : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (tkeyNoun k) (A v))
        (C by.battery (C (Treap.toNoun (M := FinMap) A m) layer2)))) by.put.battery
      = some (Tone.zero (Treap.toNoun (M := FinMap) A (Treap.put m k v))) := putByT_l2 lib A m k v gul tr

theorem delByK_l2 (lib : Lib) (m : KCnt) (k : Opt.TKey) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.del.battery (C (tkeyNoun k)
        (C by.battery (C (Treap.toNoun (M := FinMap) A m) layer2)))) by.del.battery
      = some (Tone.zero (Treap.toNoun (M := FinMap) A (Treap.del m k))) := delByT_l2 lib A m k gul tr

/-- `~(key by open)`: the keys of the twin. -/
theorem keysK_l2 (lib : Lib) (m : KCnt) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.battery (C (Treap.toNoun (M := FinMap) A m) layer2)) by.key.arm
      = some (Tone.zero (Treap.setNoun (keysT m))) := keysByT_l2 lib A m (keysT m) (has_keysT m) gul tr

/-- `(~(uni in unsafe) ~(key by open))`: the twin's `addT`. -/
theorem addK_l2 (lib : Lib) (uns : KSet) (m : KCnt) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.uni.battery (C (Treap.setNoun (keysT m)) (C in.battery (C (Treap.setNoun uns) layer2))))
      in.uni.battery = some (Tone.zero (Treap.setNoun (addT uns m))) :=
  uniInT_l2 lib uns (keysT m) (addT uns m) gul tr (has_uniT uns (keysT m))

/-- The call of `+uno:by` in the join of the open hints, at the formulas as the run has them (`hG`, `hO`: they are
the wet gate and the outer gate of `lemmas/Hoon/UnoBy.lean`), from the link of the gate of `max`. -/
theorem joinK_l2 (lib : Lib) (m acc : KCnt) {G O MB MS MC : Noun} (hG : G = unoMegGate) (hO : O = unoOuter)
    (hf : ∀ (kn : Noun) (va vb : Nat) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C MB (C (C kn (C (A va) (A vb))) MC)) MB = some (Tone.zero (A (max va vb))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C G (C (C MB (C MS MC)) (C O (C (Treap.toNoun (M := FinMap) A m)
        (C by.battery (C (Treap.toNoun (M := FinMap) A acc) layer2)))))) G
      = some (Tone.zero (Treap.toNoun (M := FinMap) A (unoT max acc m))) := by
  subst hG hO
  exact unoByT_l2 lib A max acc m (unoT max acc m) (get_unoT max acc m) hf gul tr

/-- The bunt of the mold `key`. -/
def keyBuntT : Opt.TKey := Opt.TKey.konst (A 0) (A 0)

/-- The trap over a body that makes `end`, with ONE case at an op (the scripts split the op once): the twin's
`framesT` (`framesC_eq`). -/
noncomputable def framesC (uns opened : KSet) : List Pole → List (Option Opt.TKey) → Option (List (Option Opt.TKey))
  | [], g => some g
  | op :: body, g => (frameStep (frameT uns opened op) g).bind fun g' => framesC uns opened body g'

theorem framesC_eq (uns opened : KSet) : ∀ (body : List Pole) (g : List (Option Opt.TKey)),
    framesC uns opened body g = framesT uns opened body g
  | [], g => by simp [framesC, framesT]
  | op :: body, g => by
    rw [framesC, framesT_cons]
    congr 1
    funext g'
    exact framesC_eq uns opened body g'

#print axioms preOne_fold
#print axioms framesC_eq
#print axioms joinK_l2
#print axioms gutByK_l2
#print axioms addK_l2

end Link
end Formalization
