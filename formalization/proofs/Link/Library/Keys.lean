import proofs.Link.Molds.Identity
import proofs.Link.Library.MapOps
import proofs.Link.Library.TSet
import proofs.Link.Library.JugOps
import proofs.Link.Hoon.TreapKey
import proofs.Sound.Analysis.Analysis

/-!
# The `T` links of `+by` and `+ju` per key type (to be removed when the link scripts match `TKey.enc`)
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

/-! ## The links of `+by` at the key types of the analysis

`gutByT_link`, `putByT_link`, `delByT_link` (`proofs/Link/Library/MapOps.lean`) name a key by `TKey.enc k`, which a rewrite does not
find in the encoder written out: the same links in the form a run meets. -/

section keys

variable {ν : Type}

theorem putRing_link (lib : Lib) (m : FinMap Bell Noun) (b : Bell) (r gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C b.toNoun r) (C by.battery (C (Treap.toNoun id m) layer2))))
      by.put.battery = some (Tone.zero (Treap.toNoun id (Treap.put m b r))) := putByT_link lib id m b r gul tr

theorem juPutRing_link (lib : Lib) (m : FinMap Noun (FinMap Bell Unit)) (r : Noun) (b : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C r b.toNoun) (C ju.battery (C (Treap.toNoun Treap.setNoun m) layer2))))
      ju.put.battery = some (Tone.zero (Treap.toNoun Treap.setNoun (putJuB m r b))) := putJuT_link lib m r b gul tr

/-- `+get:ju` at a noun key. -/
theorem getJuN_link (lib : Lib) (m : FinMap Noun (FinMap Noun Unit)) (k B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ju.get.battery (C k (C B (C (Treap.toNoun Treap.setNoun m) Pill.layer2)))) Pill.ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJuB m k))) :=
  (getJuT_link lib Treap.setNoun m k B gul tr).trans (by rw [show ((Treap.get m k).map Treap.setNoun).getD (A 0) = Treap.setNoun (getJuB m k) from getJuT_set m k])

end keys

end Link
end Formalization
