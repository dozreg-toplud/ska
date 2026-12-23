import lemmas.Link.Mold.Graph
import lemmas.Link.Lib.JugOps
import lemmas.Compiler.HeSock
import lemmas.Compiler.Inlineable
import lemmas.Compiler.RecCall
import lemmas.Compiler.PokeLinkCole

/-!
# Arms of the analysis whose Nock is linked by hand already (helper k1)

`lemmas/Compiler/{HeSock, Inlineable}.lean` run the pill's Nock of the gate (`nock`) and give the model's value; here the
fact moves to `minkR` (`minkR_of_nock`), in the form of the generated layer two.  What the gate reads from its context is
given by what the BELL knows of it (`den_at`), never assumed.  And `+cole-put` on typed maps.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

/-- `+he-sock` (Hoon 786), the gate of the pill: `heSock`. -/
theorem heSock_l2 (lib : Lib) {ctx : Noun} (hl1 : slot? 16383 ctx = some layer1) (hcs : slot? 22495 ctx = some cape_size.arm)
    (hlib : slot? 7 ctx = some Pill.lib) (big smol : Sock) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C he_sock.battery (C (C big.toNoun smol.toNoun) ctx)) he_sock.battery
      = some (Tone.zero (flag (heSock big smol))) :=
  minkR_of_nock lib gul tr
    (he_sock_gate ctx ⟨⟨layer1, hl1, arith_layer1.1, arith_layer1.2.2.2.1⟩, hcs, hlib⟩ big smol)

/-- `+inlineable` (Hoon 961), in any context. -/
theorem inlineable_l2 (lib : Lib) (ctx fol : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.inlineable.battery (C fol ctx)) Pill.inlineable.battery
      = some (Tone.zero (flag (SkaModel.inlineable fol))) :=
  minkR_of_nock lib gul tr (inlineable_gate' ctx fol)

/-- `+recursive-call` (Hoon 862) in a context whose `he-threshold` (axis 510) is `thr`: where the model answers. -/
theorem recursiveCall_l2 (lib : Lib) {ctx : Noun} (thr : Nat) (ht : slot? 510 ctx = some (A thr))
    (hl1 : slot? 16383 ctx = some layer1) (hl2 : slot? 8191 ctx = some layer2) (hlib : slot? 7 ctx = some Pill.lib)
    (hcs : slot? 22495 ctx = some cape_size.arm) (hgg : slot? 4 ctx = some git_g.arm)
    (hhe : slot? 1374 ctx = some he_sock.arm) (hms : slot? 5502 ctx = some msg_sock.arm)
    (kid : Ident) (stk : List Ident) (g : Callgraph FinMap) (r : Option (Bool × Ident))
    (e : recursiveCall heSock thr kid stk (gCore g) = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C recursive_call.battery (C (C (identNoun kid)
        (C (listNoun identNoun stk) (Treap.toNoun FDatum.toNoun g))) ctx)) recursive_call.battery
      = some (Tone.zero (unitNoun rcNoun r)) := by
  obtain ⟨l2, h2, hby, hrest⟩ := gitGIn_ana
  obtain rfl : l2 = layer2 := Option.some.inj (h2.symm.trans ana_layer2)
  refine minkR_of_nock lib gul tr ((recursive_call_gate ctx ⟨⟨_, hl2, hby, hrest⟩, hgg,
    ⟨⟨layer1, hl1, arith_layer1.1, arith_layer1.2.2.2.1⟩, hcs, hlib⟩, hhe, hms,
    ⟨layer1, hl1, gte.arm_at, arith_layer1.2.2.2.1⟩, ⟨_, hl2, roll.arm_at⟩⟩ thr ht kid stk g).trans ?_)
  rw [e]; rfl

/-! ## `+cole-put` (Hoon 1390), a ring as its noun -/

theorem colePutM_call (b : Bell) (r : Noun) (c : FinMap Bell Noun) (k : FinMap Noun (FinMap Bell Unit)) :
    (colePutM b r ⟨c, k⟩).call = Treap.put c b r := rfl

theorem colePutM_back (b : Bell) (r : Noun) (c : FinMap Bell Noun) (k : FinMap Noun (FinMap Bell Unit)) :
    (colePutM b r ⟨c, k⟩).back = putJuB k r b := rfl

theorem putRing_l2 (lib : Lib) (m : FinMap Bell Noun) (b : Bell) (r gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C b.toNoun r) (C by.battery (C (Treap.toNoun id m) layer2))))
      by.put.battery = some (Tone.zero (Treap.toNoun id (Treap.put m b r))) := putByT_l2 lib id m b r gul tr

theorem juPutRing_l2 (lib : Lib) (m : FinMap Noun (FinMap Bell Unit)) (r : Noun) (b : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C r b.toNoun) (C ju.battery (C (Treap.toNoun Treap.setNoun m) layer2))))
      ju.put.battery = some (Tone.zero (Treap.toNoun Treap.setNoun (putJuB m r b))) := putJuT_l2 lib m r b gul tr

end Link
end Formalization

#print axioms Formalization.Link.heSock_l2
#print axioms Formalization.Link.inlineable_l2
