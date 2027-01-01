import proofs.Model.Ska.Types

/-! Definitions only (step 0 of the round "shape on master", products in parts).

# Every `%rtl` stands right behind its call

The code emission writes a call whose callee returns its product in `n` registers as the call followed by
`[%rtl 1 r1]` .. `[%rtl n-1 ..]`, in one list (case `%2` of `+run`, `+soft-emit`), and no pass of `+optimize` puts
an op between them or drops one.  `+eval-blob` takes the `%rtl` ops with their call.  This file states the clause
and the clause about the end of a block; nothing is proved here.  That the emission gives it and that every pass keeps it is for the track of the two
instructions. -/

namespace Formalization
namespace SkaModel

open Nock

/-- A table of shapes: the shape each bell returns its product in, `~` (`Rets.one`) for a bell without an entry
(`(~(gut by rets.cache) a ~)`). -/
abbrev Shapes := Bell → Rets

/-- The walk of a body.  `n` is the number of `%rtl` ops that must come next and `i` the index of the first of
them.  A `%cal` or `%caf` is followed by as many `%rtl` as its callee has registers past the first, with the
indices `1`, `2`, .. in order.  No `%rtl` stands anywhere else: a memoized call and a call by the whole subject
take the product in one register. -/
def rtlGo (R : Shapes) : Nat → Nat → List Pole → Bool
  | _, 0, [] => true
  | _, _ + 1, [] => false
  | i, n + 1, Pole.rtl j _ :: l => j == i && rtlGo R (i + 1) n l
  | _, _ + 1, _ :: _ => false
  | _, 0, Pole.rtl _ _ :: _ => false
  | _, 0, Pole.cal a _ _ :: l => rtlGo R 1 ((R a).size - 1) l
  | _, 0, Pole.caf a _ _ _ :: l => rtlGo R 1 ((R a).size - 1) l
  | i, 0, _ :: l => rtlGo R i 0 l

/-- **The clause for a block**: in its body every `%rtl` stands right behind its call. -/
def RtlBehind (R : Shapes) (b : Blob) : Prop := rtlGo R 1 0 b.body = true

/-- **The clause for the blocks of a function.** -/
def RtlBehindAll {Map : Type → Type} [HoonMap Map] (R : Shapes) (bs : Map Blob) : Prop :=
  ∀ o b, HoonMap.get bs o = some b → RtlBehind R b

/-! # The end of a block fits the shape of its function

What a callee with a shape hands back is taken apart by that shape (`+eval-parts`), so every returning path of a
function must end in a product of the function's own shape.  The four facts below held on every compiled function
of an executed check of the Hoon (702 functions); the count of the registers of a `%dox` is added here, because
`+eval-box` crashes on fewer.  Definitions only: whether the laws need each of them is for the tracks to say. -/

/-- The terminator of a block of a function whose shape is `s` (its entry of `rets.cache`, `~` for a function of
the whole subject and for a hot bell): a `%dox` carries `s` and as many registers as `s` has, a `%don` stands
only where `s` is `~`, a tail call by registers goes to a callee of the same shape, and a tail call by the whole
subject stands only where `s` is `~`. -/
def retsFin (R : Shapes) (s : Rets) : Termin → Bool
  | Termin.dox v n => n == s && v.length == n.size
  | Termin.don _ => s == Rets.one
  | Termin.jmp a _ => R a == s
  | Termin.jmf a _ _ => R a == s
  | Termin.jsp _ _ => s == Rets.one
  | Termin.jsf _ _ _ => s == Rets.one
  | _ => true

/-- **The clause for a block**: its end fits the shape `s` of its function. -/
def RetsFit (R : Shapes) (s : Rets) (b : Blob) : Prop := retsFin R s b.fin = true

/-- **Well-formed code of a function of the shape `s`** as to products in parts: in every block the `%rtl` ops
stand right behind their calls, and the end of the block fits `s`. -/
def RetsWf {Map : Type → Type} [HoonMap Map] (R : Shapes) (s : Rets) (bs : Map Blob) : Prop :=
  ∀ o b, HoonMap.get bs o = some b → RtlBehind R b ∧ RetsFit R s b

end SkaModel
end Formalization
