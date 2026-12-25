import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Anno
import proofs.Total.RegFast
import proofs.Link.Support.StdLib
import proofs.Link.Hoon.Layer2
import proofs.Link.Hoon.Ju

/-!
# The jugs on nouns, and the normalizing trap of `+register-template`

`+has:ju` and `+put:ju` are the models `Hoon.juHasF`, `Hoon.juPutF` at `mugF`, which return on every noun that is a
treap; their links are the gates of `proofs/Link/Hoon/Ju.lean` moved to `minkR`.  `normTrap` is the normalizing
trap of `+register-template`.  The mold `regs` itself is in `RegsTyped.lean`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon

/-- The pill's second layer has what the jug arms read (as `Compiler.juIn_layer2`). -/
theorem juIn_pill_layer2 : JuIn mugF Pill.layer2 :=
  ⟨Pill.by.arm_at, Pill.in.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

/-- **`+has:ju`** on nouns, where the model returns. -/
theorem juHas_link (lib : Lib) (b c a gul : Noun) (tr : Trace) (t : Bool) (h : juHasF mugF b c a = some t) :
    minkR lib gul tr (C Pill.ju.has.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.has.battery
      = some (Tone.zero (flag t)) :=
  minkR_of_nock lib gul tr (by rw [ju_has_gate Pill.layer2 juIn_pill_layer2 b c a t h]; cases t <;> rfl)

/-- **`+put:ju`** on nouns, where the model returns. -/
theorem juPut_link (lib : Lib) (b c a out gul : Noun) (tr : Trace) (h : juPutF mugF b c a = some out) :
    minkR lib gul tr (C Pill.ju.put.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.put.battery
      = some (Tone.zero out) :=
  minkR_of_nock lib gul tr (ju_put_gate Pill.layer2 juIn_pill_layer2 b c a out h)

/-- The two as conditional simp lemmas: the value is written on the right, so nothing is left to guess. -/
theorem juHas_link_s (lib : Lib) (b c a gul : Noun) (tr : Trace) (h : (juHasF mugF b c a).isSome = true) :
    minkR lib gul tr (C Pill.ju.has.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.has.battery
      = some (Tone.zero (flag ((juHasF mugF b c a).getD false))) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  rw [juHas_link lib b c a gul tr t ht, ht]; rfl

theorem juPut_link_s (lib : Lib) (b c a gul : Noun) (tr : Trace) (h : (juPutF mugF b c a).isSome = true) :
    minkR lib gul tr (C Pill.ju.put.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.put.battery
      = some (Tone.zero ((juPutF mugF b c a).getD (A 0))) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  rw [juPut_link lib b c a t gul tr ht, ht]; rfl

/-! ## `+register-template` -/

/-- The normalizing trap of `+register-template` on the template: `Bake.normCD` with its calls in `match`es. -/
def normTrap : Sock → Option Sock
  | Sock.void => none
  | Sock.mk Cape.no _ => some (Sock.mk Cape.no (A 0))
  | Sock.mk Cape.yes d => some (Sock.mk Cape.yes d)
  | Sock.mk (Cape.cell _ _) (Noun.atom _) => none
  | Sock.mk (Cape.cell h t) (Noun.cell dh dt) =>
    match normTrap (Sock.mk h dh) with
    | some (Sock.mk c1 d1) =>
      match normTrap (Sock.mk t dt) with
      | some (Sock.mk c2 d2) =>
        some (if c1 = Cape.no ∧ c2 = Cape.no then Sock.mk Cape.no (A 0) else
          Sock.mk (if (c1 = Cape.yes ∨ c1 = Cape.no) ∧ c1 = c2 then c1 else Cape.cell c1 c2) (C d1 d2))
      | _ => none
    | _ => none
termination_by s => So.depth s
decreasing_by all_goals simp only [So.depth, So.capeDepth]; omega

theorem normTrap_mk : ∀ (c : Cape) (d : Noun),
    normTrap (Sock.mk c d) = (Bake.normCD c d).map fun p => Sock.mk p.1 p.2
  | Cape.no, _ => by simp [normTrap, Bake.normCD]
  | Cape.yes, _ => by simp [normTrap, Bake.normCD]
  | Cape.cell _ _, Noun.atom _ => by simp [normTrap, Bake.normCD]
  | Cape.cell h t, Noun.cell dh dt => by
    rw [normTrap, normTrap_mk h dh, normTrap_mk t dt, Bake.normCD]
    cases Bake.normCD h dh with
    | none => rfl
    | some l =>
      cases Bake.normCD t dt with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.bind_some]
        split <;> rfl

end Link
end Formalization
