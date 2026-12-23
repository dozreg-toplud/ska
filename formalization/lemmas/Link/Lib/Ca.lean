import lemmas.Link.Lib.Sock
import lemmas.Compiler.Lib

/-!
# Library links: the rest of the core `ca` of `sur/sock.hoon` (track LIB)

The gates of `+ca` that read arms of their context, from their November links on the pill
(`lemmas/Compiler/Lib.lean`: `ca_app_pill`, ..), moved to `minkR`.  The context is the pill's own core of `+ca`,
`C ca.battery Pill.lib`.  `Ca.dif`, `Ca.pat`, `Ca.lot` are partial: linked where the model returns (kind `rw`).
`+yea:ca` returns the list of axes in the model's list encoder.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+app:ca`**. -/
theorem caApp_l2 (lib : Lib) (c : Cape) (s : Sock) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.app.battery (C (C c.toNoun s.toNoun) (C ca.battery Pill.lib))) ca.app.battery
      = some (Tone.zero (Ca.app c s).toNoun) :=
  minkR_of_nock lib gul tr (ca_app_pill c s)

/-- **`+int:ca`**. -/
theorem caInt_l2 (lib : Lib) (a b : Cape) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.int.battery (C (C a.toNoun b.toNoun) (C ca.battery Pill.lib))) ca.int.battery
      = some (Tone.zero (Ca.int a b).toNoun) :=
  minkR_of_nock lib gul tr (ca_int_pill a b)

/-- **`+uni:ca`**. -/
theorem caUni_l2 (lib : Lib) (a b : Cape) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.uni.battery (C (C a.toNoun b.toNoun) (C ca.battery Pill.lib))) ca.uni.battery
      = some (Tone.zero (Ca.uni a b).toNoun) :=
  minkR_of_nock lib gul tr (ca_uni_pill a b)

/-- **`+lack:ca`**. -/
theorem caLack_l2 (lib : Lib) (a b : Cape) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.lack.battery (C (C a.toNoun b.toNoun) (C ca.battery Pill.lib))) ca.lack.battery
      = some (Tone.zero (Ca.lack a b).toNoun) :=
  minkR_of_nock lib gul tr (ca_lack_pill a b)

/-- **`+dif:ca`**, where the model returns. -/
theorem caDif_l2 (lib : Lib) (a b r : Cape) (gul : Noun) (tr : Trace) (h : Ca.dif a b = some r) :
    minkR lib gul tr (C ca.dif.battery (C (C a.toNoun b.toNoun) (C ca.battery Pill.lib))) ca.dif.battery
      = some (Tone.zero r.toNoun) :=
  minkR_of_nock lib gul tr (by rw [ca_dif_pill, h]; rfl)

/-- **`+pat:ca`**, where the model returns. -/
theorem caPat_l2 (lib : Lib) (c r : Cape) (a : Nat) (gul : Noun) (tr : Trace) (h : Ca.pat c a = some r) :
    minkR lib gul tr (C ca.pat.battery (C (C c.toNoun (A a)) (C ca.battery Pill.lib))) ca.pat.battery
      = some (Tone.zero r.toNoun) :=
  minkR_of_nock lib gul tr (by rw [ca_pat_pill, h]; rfl)

/-- **`+lot:ca`**, where the model returns. -/
theorem caLot_l2 (lib : Lib) (c r : Cape) (axe : Nat) (gul : Noun) (tr : Trace) (h : Ca.lot c axe = some r) :
    minkR lib gul tr (C ca.lot.battery (C (C c.toNoun (A axe)) (C ca.battery Pill.lib))) ca.lot.battery
      = some (Tone.zero r.toNoun) :=
  minkR_of_nock lib gul tr (by rw [ca_lot_pill, h]; rfl)

/-- **`+yea:ca`**: the axes of the cape, as a list of atoms. -/
theorem caYea_l2 (lib : Lib) (c : Cape) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.yea.battery (C c.toNoun (C ca.battery Pill.lib))) ca.yea.battery
      = some (Tone.zero (listNoun A (Ca.yea c))) := by
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (ca_yea_pill c)

#print axioms caApp_l2
#print axioms caInt_l2
#print axioms caUni_l2
#print axioms caLack_l2
#print axioms caDif_l2
#print axioms caPat_l2
#print axioms caLot_l2
#print axioms caYea_l2

end Link
end Formalization
