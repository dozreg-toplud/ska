import lemmas.Link.L2Base
import lemmas.Link.Mold.Identity
import lemmas.Ska.Analysis
import lemmas.Link.Lib.MapOps
import lemmas.Compiler.TreapKey

/-!
# The mold `callee-entry` (`+$  callee-entry  [seat=(unit spot) id=identity]`, Hoon line 671), helper k7

The model's type is the structure `Ana.CalleeEntry` (`lemmas/Ska/Analysis.lean`), with the encoder
`Ana.CalleeEntry.toNoun`; it is also the key encoder `TKey.enc` of the sets `callees` of a datum.  The structure is
not recursive: a script names the equation by constructor `calleeEntryNoun_mk`, never the definition, and
`calleeEntry_enc` turns the key encoder of the library links of `+in` (`tapInT_l2`) into it.

The arms that walk the callees (`+prune-callgraph`) also read the callgraph at an identity: `hasI_l2`, `gotI_l2`,
`putI_l2` are `hasByT_l2`, `gotByT_l2`, `putByT_l2` (`lemmas/Link/Lib/MapOps.lean`) with the key written as the run
meets it (`identNoun k`, not `TKey.enc k`), as `gutI_l2` of `lemmas/Link/Mold/Keys.lean`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

/-- THE ENCODER BY CONSTRUCTOR. -/
theorem calleeEntryNoun_mk (s : Option Noun) (i : Ident) :
    (CalleeEntry.mk s i).toNoun = C (unitNoun (fun x => x) s) (identNoun i) := rfl

/-- Every value of the mold is a cell. -/
theorem calleeEntryNoun_wut (e : CalleeEntry) : wut e.toNoun = A 0 := rfl

/-- The key encoder of a set of callee entries is the mold's encoder. -/
theorem calleeEntry_enc : (TKey.enc : CalleeEntry → Noun) = CalleeEntry.toNoun := rfl

section keys

variable {ν : Type}

theorem hasI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.has.battery (C (identNoun k) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.has.battery = some (Tone.zero (flag (Treap.has m k))) := hasByT_l2 lib f m k gul tr

theorem gotI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (v : ν) (gul : Noun) (tr : Trace)
    (h : Treap.get m k = some v) :
    minkR lib gul tr (C Pill.by.got.battery (C (identNoun k) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.got.battery = some (Tone.zero (f v)) := gotByT_l2 lib f m k v gul tr h

theorem putI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C (identNoun k) (f v)) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) := putByT_l2 lib f m k v gul tr

end keys

end Link
end Formalization

#print axioms Formalization.Link.calleeEntryNoun_mk
#print axioms Formalization.Link.calleeEntry_enc
#print axioms Formalization.Link.hasI_l2
#print axioms Formalization.Link.gotI_l2
#print axioms Formalization.Link.putI_l2
