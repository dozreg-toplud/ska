import proofs.Link.Molds.Graph
import proofs.Link.Library.JugOps
import proofs.Link.Analysis.HeSock
import proofs.Link.Analysis.Inlineable
import proofs.Link.Analysis.RecCall
import proofs.Link.Analysis.PokeLinkCole

/-!
# Arms of the analysis whose Nock is linked by hand already

`proofs/Link/Analysis/{HeSock, Inlineable}.lean` run the pill's Nock of the gate (`nock`) and give the model's value; here the
fact moves to `minkR` (`minkR_of_nock`), in the form of the generated second facts.  What the gate reads from its context is
given by what the BELL knows of it (`fits_at`), never assumed.  And `+cole-put` on typed maps.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

/-- `+he-sock` (Hoon 841), the gate of the pill: `heSock`. -/
theorem heSock_link (lib : Lib) {ctx : Noun} (hl1 : slot? 16383 ctx = some layer1) (hcs : slot? 22491 ctx = some cape_size.arm)
    (hlib : slot? 7 ctx = some Pill.lib) (big smol : Sock) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C he_sock.battery (C (C big.toNoun smol.toNoun) ctx)) he_sock.battery
      = some (Tone.zero (flag (heSock big smol))) :=
  minkR_of_nock lib gul tr
    (he_sock_gate ctx ⟨⟨layer1, hl1, arith_layer1.1, arith_layer1.2.2.2.1⟩, hcs, hlib⟩ big smol)

/-- `+inlineable` (Hoon 1017), in any context. -/
theorem inlineable_link (lib : Lib) (ctx fol : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.inlineable.battery (C fol ctx)) Pill.inlineable.battery
      = some (Tone.zero (flag (SkaModel.inlineable fol))) :=
  minkR_of_nock lib gul tr (inlineable_gate' ctx fol)

/-- `+recursive-call`, where the model answers. -/
theorem recursiveCall_link (lib : Lib) (kid : Ident) (kin : List Ident) (g : Callgraph FinMap) (cap : Cape) (top : Option Ident)
    (kith : FinMap Ident (Kith FinMap)) (r : Option (Bool × Ident))
    (e : recursiveCall mugF heSock 32 kid kin (gCore g) cap top (kCore kith) = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C recursive_call.battery (C (rcSamp kid kin g cap top kith) ana)) recursive_call.battery
      = some (Tone.zero (unitNoun rcNoun r)) := by
  refine minkR_of_nock lib gul tr ((recursive_call_pill kid kin g cap top kith).trans ?_)
  rw [e]; rfl

/-! ## `+cole-put` (Hoon 1446), a ring as its noun -/

theorem colePutM_call (b : Bell) (r : Noun) (c : FinMap Bell Noun) (k : FinMap Noun (FinMap Bell Unit)) :
    (colePutM b r ⟨c, k⟩).call = Treap.put c b r := rfl

theorem colePutM_back (b : Bell) (r : Noun) (c : FinMap Bell Noun) (k : FinMap Noun (FinMap Bell Unit)) :
    (colePutM b r ⟨c, k⟩).back = putJuB k r b := rfl

end Link
end Formalization
