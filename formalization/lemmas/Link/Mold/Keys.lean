import lemmas.Link.Mold.Identity
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Link.Lib.JugOps
import lemmas.Compiler.TreapKey
import lemmas.Ska.Analysis

/-!
# The `T` links of `+by` and `+ju` per key type (helper k1; TO BE REMOVED when the generator matches `TKey.enc`)
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

/-! ## The links of `+by` at the key types of the analysis

`gutByT_l2`, `putByT_l2`, `delByT_l2` (`lemmas/Link/Lib/MapOps.lean`) name a key by `TKey.enc k`, which a rewrite does not
find in the encoder written out: the same links in the form a run meets. -/

section keys

variable {ν : Type}

theorem gutI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (d gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.gut.battery (C (C (identNoun k) d) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.gut.battery = some (Tone.zero (((Treap.get m k).map f).getD d)) := gutByT_l2 lib f m k d gul tr

theorem gutN_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (d gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.gut.battery (C (C k d) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.gut.battery = some (Tone.zero (((Treap.get m k).map f).getD d)) := gutByT_l2 lib f m k d gul tr

theorem putN_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C k (f v)) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) := putByT_l2 lib f m k v gul tr

/-- The inner put of `+put:mi`: the entry `[id d]` as the run builds it. -/
theorem putE_l2 (lib : Lib) (m : FinMap Sock (Ident × FDatum FinMap)) (k : Sock) (i : Ident) (d : FDatum FinMap) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C k.toNoun (C (identNoun i) d.toNoun)) (C Pill.by.battery (C (Treap.toNoun entryNoun m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun entryNoun (Treap.put m k (i, d)))) := putByT_l2 lib entryNoun m k (i, d) gul tr

theorem putRing_l2 (lib : Lib) (m : FinMap Bell Noun) (b : Bell) (r gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C b.toNoun r) (C by.battery (C (Treap.toNoun id m) layer2))))
      by.put.battery = some (Tone.zero (Treap.toNoun id (Treap.put m b r))) := putByT_l2 lib id m b r gul tr

theorem juPutRing_l2 (lib : Lib) (m : FinMap Noun (FinMap Bell Unit)) (r : Noun) (b : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C r b.toNoun) (C ju.battery (C (Treap.toNoun Treap.setNoun m) layer2))))
      ju.put.battery = some (Tone.zero (Treap.toNoun Treap.setNoun (putJuB m r b))) := putJuT_l2 lib m r b gul tr

/-- `+get:ju` at a noun key. -/
theorem getJuN_l2 (lib : Lib) (m : FinMap Noun (FinMap Noun Unit)) (k B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ju.get.battery (C k (C B (C (Treap.toNoun Treap.setNoun m) Pill.layer2)))) Pill.ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJuB m k))) :=
  (getJuT_l2 lib Treap.setNoun m k B gul tr).trans (by rw [show ((Treap.get m k).map Treap.setNoun).getD (A 0) = Treap.setNoun (getJuB m k) from getJuT_set m k])

end keys

end Link
end Formalization
