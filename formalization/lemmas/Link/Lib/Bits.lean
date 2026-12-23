import lemmas.Link.Lib.Arith
import lemmas.Hoon.Units
import lemmas.Hoon.Bits
import lemmas.Hoon.Order
import lemmas.Hoon.Layer2

/-!
# Library links: `+biff`, `+div`, the bit arms and the two orders of `hoon.hoon` (track LIB)

From their November links (`lemmas/Hoon/Units.lean`, `Arith.lean`, `Bits.lean`, `Order.lean`, over `nock`),
moved to `minkR`.  `+div` is at the literal `layer1`, the bit arms and `+gor` / `+mor` at `layer2` (they read
arms of it: `bits_layer2`).  `+biff` takes a gate that returns a unit, in the shape of `murn_l2`; it reads
nothing of its context.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+biff`** with a gate whose model `g` returns a unit: `Option.bind`. -/
theorem biff_l2 (lib : Lib) {α β : Type} (pn : α → Noun) (pb : β → Noun) (g : α → Option β) (a : Option α)
    {xa bp bs bc c : Noun} (ha : xa = unitNoun pn a)
    (hf : ∀ x, a = some x → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (unitNoun pb (g x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C biff.battery (C (C xa (C bp (C bs bc))) c)) biff.battery
      = some (Tone.zero (unitNoun pb (a.bind g))) := by
  subst ha
  cases a with
  | none => exact minkR_of_nock lib gul tr (biff_gate_nil c _)
  | some x =>
    apply minkR_of_nock
    show nock (C biff.battery (C (C (C (A 0) (pn x)) (C bp (C bs bc))) c)) biff.battery = _
    rw [biff_gate_some]
    exact nock_of_minkR (hf x rfl (A 0) [])

/-- **`+div`** by a divisor that is not 0. -/
theorem div_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) (hb : 0 < b) :
    minkR lib gul tr (C div.battery (C (C (A a) (A b)) layer1)) div.battery = some (Tone.zero (A (a / b))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hdvr, _, _⟩ := arith_layer1
  exact minkR_of_nock lib gul tr (div_gate layer1 hdvr a b hb)

/-- The pill's core gives the bit arms all that they read. -/
theorem bits_layer2 : RshIn layer2 ∧ LshIn layer2 ∧ MetIn layer2 ∧ LogicNeeds layer2 := by
  obtain ⟨ha, _, hm, _, _, _, _, _, _, _, hdv, hmd⟩ := arith_layer1
  have hbex : BexIn layer2 := ⟨bex.arm_at, hm⟩
  have hrsh : RshIn layer2 := ⟨rsh.arm_at, hbex, hdv⟩
  have hlsh : LshIn layer2 := ⟨lsh.arm_at, hbex⟩
  have hend : EndIn layer2 := ⟨end.arm_at, hbex, hmd⟩
  exact ⟨hrsh, hlsh, ⟨met.arm_at, hrsh⟩, hrsh, hlsh, hend, ha⟩

/-- **`+bex`**. -/
theorem bex_l2 (lib : Lib) (a : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C bex.battery (C (A a) layer2)) bex.battery = some (Tone.zero (A (2 ^ a))) :=
  minkR_of_nock lib gul tr (bex_gate layer2 arith_layer1.2.2.1 a)

/-- **`+rsh`** with the bite `[bl st]`, or the bloq `bl` alone (`st = 1`). -/
theorem rsh_l2 (lib : Lib) (x : Noun) (bl st b : Nat) (gul : Noun) (tr : Trace) (hx : BiteIs x bl st) :
    minkR lib gul tr (C rsh.battery (C (C x (A b)) layer2)) rsh.battery
      = some (Tone.zero (A (b / 2 ^ (2 ^ bl * st)))) :=
  minkR_of_nock lib gul tr (rsh_gate layer2 bits_layer2.1 x bl st b hx)

/-- **`+met`**. -/
theorem met_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C met.battery (C (C (A a) (A b)) layer2)) met.battery = some (Tone.zero (A (metF a b))) :=
  minkR_of_nock lib gul tr (met_gate layer2 bits_layer2.1 a b)

/-- **`+dis`**. -/
theorem dis_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C dis.battery (C (C (A a) (A b)) layer2)) dis.battery = some (Tone.zero (A (a &&& b))) :=
  minkR_of_nock lib gul tr (dis_gate layer2 bits_layer2.2.2.2 a b)

/-- **`+con`**. -/
theorem con_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C con.battery (C (C (A a) (A b)) layer2)) con.battery = some (Tone.zero (A (a ||| b))) :=
  minkR_of_nock lib gul tr (con_gate layer2 bits_layer2.2.2.2 a b)

/-- **`+end`** with the bite `[bl st]`, or the bloq `bl` alone (`st = 1`). -/
theorem end_l2 (lib : Lib) (x : Noun) (bl st b : Nat) (gul : Noun) (tr : Trace) (hx : BiteIs x bl st) :
    minkR lib gul tr (C end.battery (C (C x (A b)) layer2)) end.battery
      = some (Tone.zero (A (b % 2 ^ (2 ^ bl * st)))) :=
  minkR_of_nock lib gul tr (end_gate layer2 bits_layer2.2.2.2.2.2.1 x bl st b hx)

/-- **`+cut`**: `c` blocks of size `2 ^ a` bits of `d`, from the block `b`. -/
theorem cut_l2 (lib : Lib) (a b c d : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C cut.battery (C (C (A a) (C (C (A b) (A c)) (A d))) layer2)) cut.battery
      = some (Tone.zero (A (d / 2 ^ (2 ^ a * b) % 2 ^ (2 ^ a * c)))) :=
  minkR_of_nock lib gul tr (cut_gate layer2 ⟨bits_layer2.2.2.2.2.2.1, bits_layer2.1⟩ a b c d)

/-- **`+cat`**. -/
theorem cat_l2 (lib : Lib) (a b c : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C cat.battery (C (C (A a) (C (A b) (A c))) layer2)) cat.battery
      = some (Tone.zero (A (c * 2 ^ (2 ^ a * metF a b) + b))) :=
  minkR_of_nock lib gul tr
    (cat_gate layer2 ⟨bits_layer2.2.1, bits_layer2.2.2.1, arith_layer1.1⟩ a b c)

/-- **`+gor`**: the order by `+mug`. -/
theorem gor_l2 (lib : Lib) (a b gul : Noun) (tr : Trace) :
    minkR lib gul tr (C gor.battery (C (C a b) layer2)) gor.battery = some (Tone.zero (flag (gorF mugF a b))) :=
  minkR_of_nock lib gul tr (gor_gate layer2 ⟨⟨Pill.mug.arm_at, mug_layer2⟩, dorIn_layer2⟩ a b)

/-- **`+mor`**: the order by the double `+mug`. -/
theorem mor_l2 (lib : Lib) (a b gul : Noun) (tr : Trace) :
    minkR lib gul tr (C mor.battery (C (C a b) layer2)) mor.battery = some (Tone.zero (flag (morF mugF a b))) :=
  minkR_of_nock lib gul tr (mor_gate layer2 ⟨⟨Pill.mug.arm_at, mug_layer2⟩, dorIn_layer2⟩ a b)

#print axioms biff_l2
#print axioms div_l2
#print axioms bex_l2
#print axioms rsh_l2
#print axioms met_l2
#print axioms dis_l2
#print axioms con_l2
#print axioms cat_l2
#print axioms end_l2
#print axioms cut_l2
#print axioms gor_l2
#print axioms mor_l2

end Link
end Formalization
