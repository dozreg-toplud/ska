import lemmas.Link.L2Base
import lemmas.Run.Model.Ska.CompTop

/-!
# Encoders of molds that the model has no encoder for (track PIL)

A function of the mold, written here by hand until `l2gen.py` writes them: one equation per case of the mold.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `+$  lay  $@(?(%w %p %x) [h=lay t=lay])` (Hoon line 7807). -/
def layNoun : Lay → Noun
  | Lay.w => A 119
  | Lay.p => A 112
  | Lay.x => A 120
  | Lay.cell h t => C (layNoun h) (layNoun t)

/-! ## The decoders

A caller hands a callee a noun that it built (`[%this ~]`, the product of another call).  The fact about the callee
is therefore stated on nouns: where the noun is an encoding (`OrdIs x`), the callee computes the model on its
decoding (`ordDec x`).  One total decoder per mold, and the lemmas that compute it on what a nomm builds. -/

/-- The decoder of `need-ordered` (total: `%none` on a noun that is no encoding). -/
def ordDec : Noun → NeedOrd
  | Noun.cell (Noun.atom t) (Noun.cell h tl) =>
    if t = Tag.both then NeedOrd.both (ordDec h) (ordDec tl)
    else if t = Tag.lax then NeedOrd.lax (ordDec h) (ordDec tl) else NeedOrd.none
  | Noun.cell (Noun.atom t) (Noun.atom _) => if t = Tag.this then NeedOrd.this else NeedOrd.none
  | Noun.cell (Noun.cell a b) q => NeedOrd.pair (ordDec (Noun.cell a b)) (ordDec q)
  | Noun.atom _ => NeedOrd.none

@[simp] theorem ordDec_toNoun (a : NeedOrd) : ordDec a.toNoun = a := by
  induction a with
  | pair p q ihp ihq =>
    cases p <;> simp_all [NeedOrd.toNoun, ordDec, Tag.both, Tag.lax, Tag.this, Tag.none]
  | both h t ihh iht => simp [NeedOrd.toNoun, ordDec, Tag.both, ihh, iht]
  | lax h t ihh iht => simp [NeedOrd.toNoun, ordDec, Tag.both, Tag.lax, ihh, iht]
  | this => simp [NeedOrd.toNoun, ordDec, Tag.this]
  | none => simp [NeedOrd.toNoun, ordDec, Tag.this, Tag.none]

/-- A cell whose head is an encoding is a pair of needs (every encoding is a cell). -/
theorem ordDec_pair (p : NeedOrd) (y : Noun) : ordDec (C p.toNoun y) = NeedOrd.pair p (ordDec y) := by
  have h : ordDec (C p.toNoun y) = NeedOrd.pair (ordDec p.toNoun) (ordDec y) := by
    cases p <;> simp [NeedOrd.toNoun, ordDec]
  rw [h, ordDec_toNoun]

/-- The noun is an encoding of a `need-ordered`. -/
def OrdIs (x : Noun) : Prop := (ordDec x).toNoun = x

@[simp] theorem ordIs_toNoun (a : NeedOrd) : OrdIs a.toNoun := by simp [OrdIs]

/-- The decoder of `lay`. -/
def layDec : Noun → Lay
  | Noun.cell h t => Lay.cell (layDec h) (layDec t)
  | Noun.atom n => if n = 119 then Lay.w else if n = 112 then Lay.p else Lay.x

@[simp] theorem layDec_layNoun (a : Lay) : layDec (layNoun a) = a := by
  induction a <;> simp_all [layNoun, layDec]

/-- The noun is an encoding of a `lay`. -/
def LayIs (x : Noun) : Prop := layNoun (layDec x) = x

@[simp] theorem layIs_layNoun (a : Lay) : LayIs (layNoun a) := by simp [LayIs]

end Link
end Formalization
