import lemmas.Link.Lib.So
import lemmas.Link.Mold.Sock

/-!
# `+huge`, `+jibe`, `+hed` of `so` at an opened sock (helper k7)

The links `soHuge_l2`, `soJibe_l2`, `soHed_l2` state their samples as `s.toNoun`.  A run over an opened template
sock (`+cole-match` cases the template: `%void` or a cape and a noun) meets the literal `A 1684631414` or
`C c.toNoun d` in that place, which `rw` does not match against `s.toNoun` (and `erw` runs out of heartbeats on
the large goals of the template loop).  The variants below state the opened forms.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- `+huge:so` with the second sock `%void`, where the model returns. -/
theorem soHugeV_l2 (lib : Lib) (s1 : Sock) (b : Bool) (ctx gul : Noun) (tr : Trace)
    (h : So.huge s1 Sock.void = some b) :
    minkR lib gul tr (C so.huge.battery (C (C s1.toNoun (A 1684631414)) ctx)) so.huge.battery
      = some (Tone.zero (flag b)) :=
  soHuge_l2 lib s1 Sock.void b ctx gul tr h

/-- `+huge:so` with the second sock opened, where the model returns. -/
theorem soHugeM_l2 (lib : Lib) (s1 : Sock) (c : Cape) (d : Noun) (b : Bool) (ctx gul : Noun) (tr : Trace)
    (h : So.huge s1 (Sock.mk c d) = some b) :
    minkR lib gul tr (C so.huge.battery (C (C s1.toNoun (C c.toNoun d)) ctx)) so.huge.battery
      = some (Tone.zero (flag b)) :=
  soHuge_l2 lib s1 (Sock.mk c d) b ctx gul tr h

/-- `+jibe:so` with the second sock `%void`. -/
theorem soJibeV_l2 (lib : Lib) (s1 : Sock) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.jibe.battery (C (C s1.toNoun (A 1684631414)) ctx)) so.jibe.battery
      = some (Tone.zero (flag (So.jibe s1 Sock.void))) :=
  soJibe_l2 lib s1 Sock.void ctx gul tr

/-- `+jibe:so` with the second sock opened. -/
theorem soJibeM_l2 (lib : Lib) (s1 : Sock) (c : Cape) (d : Noun) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.jibe.battery (C (C s1.toNoun (C c.toNoun d)) ctx)) so.jibe.battery
      = some (Tone.zero (flag (So.jibe s1 (Sock.mk c d)))) :=
  soJibe_l2 lib s1 (Sock.mk c d) ctx gul tr

/-- `+hed:so` at `%void`.  The product is left as `(So.hed Sock.void).toNoun`: the link of the fol loop reads
its sock from there (`tf`, fixed by the rewrite). -/
theorem soHedV_l2 (lib : Lib) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.hed.battery (C (A 1684631414) ctx)) so.hed.battery
      = some (Tone.zero (So.hed Sock.void).toNoun) :=
  soHed_l2 lib Sock.void ctx gul tr

/-- `+hed:so` at an opened sock. -/
theorem soHedM_l2 (lib : Lib) (c : Cape) (d : Noun) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.hed.battery (C (C c.toNoun d) ctx)) so.hed.battery
      = some (Tone.zero (So.hed (Sock.mk c d)).toNoun) :=
  soHed_l2 lib (Sock.mk c d) ctx gul tr

#print axioms soHugeV_l2
#print axioms soHugeM_l2
#print axioms soJibeV_l2
#print axioms soJibeM_l2
#print axioms soHedV_l2
#print axioms soHedM_l2

end Link
end Formalization
