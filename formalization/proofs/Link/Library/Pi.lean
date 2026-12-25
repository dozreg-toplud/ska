import proofs.Link.Library.Sock
import proofs.Link.Analysis.Lib
import proofs.Link.Analysis.PiEdit

/-!
# Library links: the core `pi` of `sur/sock.hoon`, `+distribute`, `+double-int`

From their November links on the pill (`proofs/Link/Analysis/Lib.lean`, `PiEdit.lean`: `pi_slot_pill`, ..), moved to
`minkR`.  The context of a gate of `+pi` is the pill's own core of `+pi` (`C pi.battery Pill.lib`; `+cons:pi`
reads nothing: any context); that of `+distribute` and `+double-int` is the library core `Pill.lib`.  A
provenance tree is a noun in the model (`Pi.slot pin ax`), so the sample is the noun itself.  `+slot:pi` and
`+edit:pi` are linked at an axis that is not 0 (kind `rw`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+cons:pi`**. -/
theorem piCons_link (lib : Lib) (a b ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C pi.cons.battery (C (C a b) ctx)) pi.cons.battery = some (Tone.zero (Pi.cons a b)) :=
  minkR_of_nock lib gul tr (pi_cons_gate ctx a b)

/-- **`+hed:pi`**. -/
theorem piHed_link (lib : Lib) (n gul : Noun) (tr : Trace) :
    minkR lib gul tr (C pi.hed.battery (C n (C pi.battery Pill.lib))) pi.hed.battery
      = some (Tone.zero (Pi.hed n)) :=
  minkR_of_nock lib gul tr (pi_hed_pill n)

/-- **`+tel:pi`**. -/
theorem piTel_link (lib : Lib) (n gul : Noun) (tr : Trace) :
    minkR lib gul tr (C pi.tel.battery (C n (C pi.battery Pill.lib))) pi.tel.battery
      = some (Tone.zero (Pi.tel n)) :=
  minkR_of_nock lib gul tr (pi_tel_pill n)

/-- **`+slot:pi`** at an axis that is not 0. -/
theorem piSlot_link (lib : Lib) (pin : Noun) (ax : Nat) (gul : Noun) (tr : Trace) (h : 1 ≤ ax) :
    minkR lib gul tr (C pi.slot.battery (C (C pin (A ax)) (C pi.battery Pill.lib))) pi.slot.battery
      = some (Tone.zero (Pi.slot pin ax)) :=
  minkR_of_nock lib gul tr (pi_slot_pill pin ax h)

/-- **`+compose:pi`**. -/
theorem piCompose_link (lib : Lib) (a b gul : Noun) (tr : Trace) :
    minkR lib gul tr (C pi.compose.battery (C (C a b) (C pi.battery Pill.lib))) pi.compose.battery
      = some (Tone.zero (Pi.compose a b)) :=
  minkR_of_nock lib gul tr (pi_compose_pill a b)

/-- **`+edit:pi`** at an axis that is not 0. -/
theorem piEdit_link (lib : Lib) (rec : Noun) (ax : Nat) (don gul : Noun) (tr : Trace) (h : 1 ≤ ax) :
    minkR lib gul tr (C pi.edit.battery (C (C rec (C (A ax) don)) (C pi.battery Pill.lib))) pi.edit.battery
      = some (Tone.zero (Pi.edit rec ax don)) :=
  minkR_of_nock lib gul tr (pi_edit_pill rec ax h don)

/-- **`+prune:pi`**. -/
theorem piPrune_link (lib : Lib) (pin : Noun) (cap : Cape) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C pi.prune.battery (C (C pin cap.toNoun) (C pi.battery Pill.lib))) pi.prune.battery
      = some (Tone.zero (distribute cap pin).toNoun) :=
  minkR_of_nock lib gul tr (pi_prune_pill pin cap)

/-- **`+distribute`**. -/
theorem distribute_link (lib : Lib) (c : Cape) (s gul : Noun) (tr : Trace) :
    minkR lib gul tr (C distribute.battery (C (C c.toNoun s) Pill.lib)) distribute.battery
      = some (Tone.zero (distribute c s).toNoun) :=
  minkR_of_nock lib gul tr (distribute_pill c s)

/-- **`+double-int`**. -/
theorem doubleInt_link (lib : Lib) (a b : Anno) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C double_int.battery (C (C a.toNoun b.toNoun) Pill.lib)) double_int.battery
      = some (Tone.zero (doubleInt a b).toNoun) :=
  minkR_of_nock lib gul tr (double_int_pill a b)

end Link
end Formalization
