import lemmas.RunS.RunVwFold
import lemmas.RunS.RunStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the walk of `+lerf` carries for the view (tracks W and VL, 2026-12-24)

`LSide l t s`: in the state `s` of the walk of `+lerf` (Hoon 4896) over the entries, toward the hop block `t`
with the registers of the one need `l` as sure registers of the side: `t` is a label of the state; nothing of
the state defines a register of `l` (no block; no need of a record of a soft call reads as one through the
proxies).  The text is that of track VL (its step at an entry at a block, `lerfGate_ent`, hands it back); the
gate at an entry at a soft label keeps it too (`RunFrontVLerf.lean`).  This file holds the definition only, so
that both import it.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-- **The side of the walk of `+lerf`**: see the text at the top of the file. -/
structure LSide (l : Need) (t : Nat) (s : GenSf TM) : Prop where
  tlt : t < s.g.bo
  gnd : ∀ r ∈ flattenNeed l, NoDB s.g r
  gnr : ∀ r ∈ flattenNeed l, ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
    unproxy s.g.cond z ≠ r

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.LSide
