import lemmas.Link.Lib.Arith
import lemmas.Compiler.So
import lemmas.Compiler.Ca

/-!
# Library links: the cores `so` and `ca` of `sur/sock.hoon` (track LIB)

The gates that have a November link (`lemmas/Compiler/So.lean`, `Ca.lean`, over `nock`) and read nothing of
their context, moved to `minkR`: the sample is the encoding of the model's `Sock` / `Cape`, the result the
model's function (`So.hed`, `So.tel`, `So.jibe`, `Ca.all`, `Ca.hed`, `Ca.tel`).  A loobean is in the model's
encoder `flag`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+all:ca`**: all of the cape is known. -/
theorem caAll_l2 (lib : Lib) (c : Cape) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.all.battery (C c.toNoun ctx)) ca.all.battery = some (Tone.zero (flag (Ca.all c))) :=
  minkR_of_nock lib gul tr (ca_all_gate ctx c)

/-- **`+hed:ca`**. -/
theorem caHed_l2 (lib : Lib) (c : Cape) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.hed.battery (C c.toNoun ctx)) ca.hed.battery = some (Tone.zero (Ca.hed c).toNoun) :=
  minkR_of_nock lib gul tr (ca_hed_gate ctx c)

/-- **`+tel:ca`**. -/
theorem caTel_l2 (lib : Lib) (c : Cape) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ca.tel.battery (C c.toNoun ctx)) ca.tel.battery = some (Tone.zero (Ca.tel c).toNoun) :=
  minkR_of_nock lib gul tr (ca_tel_gate ctx c)

/-- **`+hed:so`**. -/
theorem soHed_l2 (lib : Lib) (s : Sock) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.hed.battery (C s.toNoun ctx)) so.hed.battery = some (Tone.zero (So.hed s).toNoun) :=
  minkR_of_nock lib gul tr (so_hed_gate ctx s)

/-- **`+tel:so`**. -/
theorem soTel_l2 (lib : Lib) (s : Sock) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.tel.battery (C s.toNoun ctx)) so.tel.battery = some (Tone.zero (So.tel s).toNoun) :=
  minkR_of_nock lib gul tr (so_tel_gate ctx s)

/-- **`+jibe:so`**. -/
theorem soJibe_l2 (lib : Lib) (s1 s2 : Sock) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.jibe.battery (C (C s1.toNoun s2.toNoun) ctx)) so.jibe.battery
      = some (Tone.zero (flag (So.jibe s1 s2))) :=
  minkR_of_nock lib gul tr (so_jibe_gate ctx s1 s2)

#print axioms caAll_l2
#print axioms caHed_l2
#print axioms caTel_l2
#print axioms soHed_l2
#print axioms soTel_l2
#print axioms soJibe_l2

end Link
end Formalization
